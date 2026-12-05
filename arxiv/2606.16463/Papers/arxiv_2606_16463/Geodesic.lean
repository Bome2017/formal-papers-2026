module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.WeightedStiefelExp
public import Papers.arxiv_2606_16463.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation

/-!
# Horizontal Tangent Spaces and Riemannian Geodesics on the Grassmannian

This module identifies the abstract Riemannian tangent space
`TangentSpace (GrassmannModel r m) (ofOrthonormalCols Y hY)` with the horizontal matrix space
$T_Y \mathrm{Gr}(r, m) = \{\Delta \in \mathbb{R}^{m \times r} : Y^T \Delta = 0\}$ endowed with the
Frobenius inner product, computes the horizontal velocity of smooth orthonormal curves, and proves
by first variation of energy that thin-SVD exponential curves
$t \mapsto \mathrm{span}((Y V \cos(t\Theta) + U \sin(t\Theta)) V^T)$ are Riemannian
geodesics on $\mathrm{Gr}(r, m)$.

## Main declarations

* `Papers.«arxiv-2606.16463».HorizontalTangent`: horizontal tangent space
  $\{\Delta \in \mathbb{R}^{m \times r} : Y^T \Delta = 0\}$ with its Frobenius inner-product space
  structure.
* `Papers.«arxiv-2606.16463».tangentSpaceEquiv`: linear isometric equivalence between
  `TangentSpace (GrassmannModel r m) (ofOrthonormalCols Y hY)` and `HorizontalTangent Y`.
* `Papers.«arxiv-2606.16463».tangentSpaceEquiv_curveVelocity`: formula
  $(I_m - Z(t) Z(t)^T) \dot{Z}(t)$ for the horizontal velocity of a smooth orthonormal curve.
* `Papers.«arxiv-2606.16463».isWeightedStiefel_weightedGrassmannExpCurve_unit`,
  `Papers.«arxiv-2606.16463».isGeodesicCurveOn_weightedGrassmannExpCurve`: variational proof that
  $t \mapsto \mathrm{span}((Y V \cos(t\Theta) + U \sin(t\Theta)) V^T)$ is a Riemannian
  geodesic.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 2.1 (`\label{sec:grassmann}`):
    $T_{\mathcal{Y}}\mathrm{Gr}(r, m) = \{\Delta : Y^T \Delta = 0\}$ with Frobenius inner product
    $\mathrm{tr}(\Delta_1^T \Delta_2)$.
  - Section 2.2: geodesic curves $(Y V \cos(t\Theta) + U \sin(t\Theta)) V^T$.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Horizontal Tangent Space Representation -/

/-- Horizontal tangent space
$T_Y \mathrm{Gr}(r, m) = \{ \Delta \in \mathbb{R}^{m \times r} : Y^T \Delta = 0 \}$
at an orthonormal matrix representative $Y$. -/
@[ext]
structure HorizontalTangent {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) where
  /-- Underlying $m \times r$ matrix of the tangent vector. -/
  val : Matrix (Fin m) (Fin r) ℝ
  /-- Orthogonality condition $Y^T \Delta = 0$. -/
  orth : Yᵀ * val = 0

namespace HorizontalTangent

variable {m r : ℕ} {Y : Matrix (Fin m) (Fin r) ℝ}

/-- Additive commutative group structure on `HorizontalTangent Y`. -/
@[expose, instance_reducible]
def htAddCommGroup (Y : Matrix (Fin m) (Fin r) ℝ) :
    AddCommGroup (HorizontalTangent Y) where
  zero := ⟨0, Matrix.mul_zero Yᵀ⟩
  add Δ₁ Δ₂ := ⟨Δ₁.val + Δ₂.val, by rw [Matrix.mul_add, Δ₁.orth, Δ₂.orth, add_zero]⟩
  neg Δ := ⟨-Δ.val, by rw [Matrix.mul_neg, Δ.orth, neg_zero]⟩
  sub Δ₁ Δ₂ := ⟨Δ₁.val - Δ₂.val, by rw [Matrix.mul_sub, Δ₁.orth, Δ₂.orth, sub_zero]⟩
  nsmul n Δ := ⟨(n : ℝ) • Δ.val, by rw [Matrix.mul_smul, Δ.orth, smul_zero]⟩
  zsmul z Δ := ⟨(z : ℝ) • Δ.val, by rw [Matrix.mul_smul, Δ.orth, smul_zero]⟩
  add_assoc a b c := by ext i j; exact add_assoc _ _ _
  zero_add a := by ext i j; exact zero_add (a.val i j)
  add_zero a := by ext i j; exact add_zero (a.val i j)
  nsmul_zero a := by
    ext i j
    change ((0 : ℕ) : ℝ) • a.val i j = 0
    simp
  nsmul_succ n a := by
    ext i j
    change ((n + 1 : ℕ) : ℝ) • a.val i j = (n : ℝ) • a.val i j + a.val i j
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  zsmul_zero' a := by
    ext i j
    change ((0 : ℤ) : ℝ) • a.val i j = 0
    simp
  zsmul_succ' n a := by
    ext i j
    change ((n.succ : ℕ) : ℝ) • a.val i j = (n : ℝ) • a.val i j + a.val i j
    simp only [smul_eq_mul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  zsmul_neg' n a := by
    ext i j
    change (Int.negSucc n : ℝ) • a.val i j = -(((n + 1 : ℕ) : ℝ) • a.val i j)
    simp only [Int.cast_negSucc, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  neg_add_cancel a := by ext i j; exact neg_add_cancel (a.val i j)
  add_comm a b := by ext i j; exact add_comm _ _
  sub_eq_add_neg a b := by ext i j; exact sub_eq_add_neg (a.val i j) (b.val i j)

/-- Real scalar-module structure on `HorizontalTangent Y`. -/
@[expose, instance_reducible]
def htModule (Y : Matrix (Fin m) (Fin r) ℝ) :
    let _ := htAddCommGroup Y
    Module ℝ (HorizontalTangent Y) :=
  let _ := htAddCommGroup Y
  { smul := fun c Δ ↦ ⟨c • Δ.val, by rw [Matrix.mul_smul, Δ.orth, smul_zero]⟩
    one_smul := fun a ↦ by ext i j; change (1 : ℝ) • a.val i j = a.val i j; simp
    mul_smul := fun c d a ↦ by
      ext i j; change (c * d) • a.val i j = c • (d • a.val i j); rw [mul_smul]
    smul_zero := fun c ↦ by ext i j; change c • (0 : ℝ) = 0; simp
    smul_add := fun c a b ↦ by
      ext i j; change c • (a.val i j + b.val i j) = c • a.val i j + c • b.val i j
      rw [smul_add]
    add_smul := fun c d a ↦ by
      ext i j; change (c + d) • a.val i j = c • a.val i j + d • a.val i j; rw [add_smul]
    zero_smul := fun a ↦ by ext i j; change (0 : ℝ) • a.val i j = 0; simp }

/-- Frobenius inner-product core on `HorizontalTangent Y`. -/
@[expose, instance_reducible]
def frobCore (Y : Matrix (Fin m) (Fin r) ℝ) :
    let _ := htAddCommGroup Y
    let _ := htModule Y
    InnerProductSpace.Core ℝ (HorizontalTangent Y) :=
  let _ := htAddCommGroup Y
  let _ := htModule Y
  { inner := fun Δ₁ Δ₂ ↦ (Δ₁.valᵀ * Δ₂.val).trace
    conj_inner_symm := fun Δ₁ Δ₂ ↦ by
      simp only [starRingEnd_apply, star_trivial]
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    re_inner_nonneg := fun Δ ↦ by
      simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    definite := fun Δ h ↦ by
      have hsum : ∑ j : Fin r, ∑ i : Fin m, (Δ.val i j) ^ 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
          using h
      have hij : ∀ j : Fin r, ∀ i : Fin m, Δ.val i j = 0 := fun j i ↦ by
        have h1 : (∑ i : Fin m, (Δ.val i j) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
            Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).1 hsum j (Finset.mem_univ j)
        have h2 : (Δ.val i j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).1 h1 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.1 h2
      ext i j
      exact hij j i
    add_left := fun Δ₁ Δ₂ Δ₃ ↦ by
      change ((Δ₁.val + Δ₂.val)ᵀ * Δ₃.val).trace = _
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    smul_left := fun Δ₁ Δ₂ c ↦ by
      change ((c • Δ₁.val)ᵀ * Δ₂.val).trace = _
      simp only [starRingEnd_apply, star_trivial, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul] }

@[instance_reducible]
instance instNormedAddCommGroupHorizontalTangent : NormedAddCommGroup (HorizontalTangent Y) :=
  let _ := htAddCommGroup Y
  let _ := htModule Y
  (frobCore Y).toNormedAddCommGroup

@[instance_reducible]
instance instInnerProductSpaceHorizontalTangent : InnerProductSpace ℝ (HorizontalTangent Y) :=
  let _ := htAddCommGroup Y
  let _ := htModule Y
  InnerProductSpace.ofCore (frobCore Y).toCore

@[simp] theorem val_zero : (0 : HorizontalTangent Y).val = 0 := rfl
@[simp] theorem val_add (Δ₁ Δ₂ : HorizontalTangent Y) : (Δ₁ + Δ₂).val = Δ₁.val + Δ₂.val := rfl
@[simp] theorem val_neg (Δ : HorizontalTangent Y) : (-Δ).val = -Δ.val := rfl
@[simp] theorem val_sub (Δ₁ Δ₂ : HorizontalTangent Y) : (Δ₁ - Δ₂).val = Δ₁.val - Δ₂.val := rfl
@[simp] theorem val_smul (c : ℝ) (Δ : HorizontalTangent Y) : (c • Δ).val = c • Δ.val := rfl

/-- Frobenius inner product formula on `HorizontalTangent Y`. -/
theorem inner_eq (Δ₁ Δ₂ : HorizontalTangent Y) :
    ⟪Δ₁, Δ₂⟫ = (Δ₁.valᵀ * Δ₂.val).trace :=
  rfl

/-- Frobenius norm identity `‖Δ‖ = ‖Δ.val‖_F` on `HorizontalTangent Y`. -/
theorem norm_eq_frobenius (Δ : HorizontalTangent Y) : ‖Δ‖ = ‖Δ.val‖ := by
  have h1 : ‖Δ‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin r, (Δ.val i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have h2 : ‖Δ.val‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin r, (Δ.val i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)

end HorizontalTangent

/-! ### 2. Identification of `TangentSpace` with `HorizontalTangent` -/

private def frobMatCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m * m)) :=
  (matModelCLE m m).toContinuousLinearMap

private lemma inner_frobMatCLM (m : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) :
    ⟪frobMatCLM m M₁, frobMatCLM m M₂⟫ = (M₁ᵀ * M₂).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [frobMatCLM, ContinuousLinearEquiv.coe_coe, star_trivial, dotProduct, matModelCLE_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin m × Fin m ↦ M₂ p.1 p.2 * M₁ p.1 p.2) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private def frobMatSymmCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m * m)) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  (matModelCLE m m).symm.toContinuousLinearMap

private theorem trace_proj_tangent_mul {m r : ℕ} {Y : Matrix (Fin m) (Fin r) ℝ}
    (hY : Yᵀ * Y = 1) {H₁ H₂ : Matrix (Fin m) (Fin r) ℝ}
    (h₁ : Yᵀ * H₁ = 0) (h₂ : Yᵀ * H₂ = 0) :
    ((H₁ * Yᵀ + Y * H₁ᵀ)ᵀ * (H₂ * Yᵀ + Y * H₂ᵀ)).trace = 2 * (H₁ᵀ * H₂).trace := by
  have h₁T : H₁ᵀ * Y = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h₁
  have h₂T : H₂ᵀ * Y = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h₂
  have hexp : (H₁ * Yᵀ + Y * H₁ᵀ)ᵀ * (H₂ * Yᵀ + Y * H₂ᵀ) =
      (Y * H₁ᵀ * H₂ * Yᵀ) + (Y * H₁ᵀ * Y * H₂ᵀ) + (H₁ * Yᵀ * H₂ * Yᵀ) + (H₁ * Yᵀ * Y * H₂ᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have t1 : (Y * H₁ᵀ * H₂ * Yᵀ).trace = (H₁ᵀ * H₂).trace := by
    calc (Y * H₁ᵀ * H₂ * Yᵀ).trace = (Yᵀ * (Y * H₁ᵀ * H₂)).trace := Matrix.trace_mul_comm _ _
      _ = ((Yᵀ * Y) * (H₁ᵀ * H₂)).trace := by simp only [Matrix.mul_assoc]
      _ = (H₁ᵀ * H₂).trace := by rw [hY, Matrix.one_mul]
  have t2 : (Y * H₁ᵀ * Y * H₂ᵀ).trace = 0 := by
    rw [Matrix.mul_assoc Y H₁ᵀ Y, h₁T, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have t3 : (H₁ * Yᵀ * H₂ * Yᵀ).trace = 0 := by
    rw [Matrix.mul_assoc H₁ Yᵀ H₂, h₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have t4 : (H₁ * Yᵀ * Y * H₂ᵀ).trace = (H₁ᵀ * H₂).trace := by
    calc (H₁ * Yᵀ * Y * H₂ᵀ).trace = (H₁ * (Yᵀ * Y) * H₂ᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (H₁ * H₂ᵀ).trace := by rw [hY, Matrix.mul_one]
      _ = ((H₁ * H₂ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (H₂ * H₁ᵀ).trace := by simp [Matrix.transpose_mul]
      _ = (H₁ᵀ * H₂).trace := Matrix.trace_mul_comm _ _
  rw [t1, t2, t3, t4]
  ring

private lemma hasDerivAt_matMul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul (fun c M N ↦ Matrix.smul_mul c M N)
      Matrix.mul_add (fun c M N ↦ Matrix.mul_smul M c N)).mkContinuous₂ 1 fun X Y ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul X Y
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_matTranspose {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t := by
  cases nonempty_fintype m; cases nonempty_fintype n
  let L : Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
    (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap.mkContinuous 1 fun X ↦ by
      rw [one_mul]; exact (Matrix.frobenius_norm_transpose X).le
  exact L.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_matDiagonal {n : Type*} [Finite n] [DecidableEq n]
    {f : n → ℝ → ℝ} {f' : n → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal fun i ↦ f i s) (Matrix.diagonal f') t := by
  cases nonempty_fintype n
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hf i).smul_const (Matrix.single i i (1 : ℝ))
  have hdiag (g : n → ℝ) : ∑ i : n, g i • Matrix.single i i (1 : ℝ) = Matrix.diagonal g := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_boole, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    by_cases hij : i = j; · subst hij; simp
    · simp [hij]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hdiag _).symm)
    |>.congr_deriv (hdiag _)

private lemma exists_orthonormalCols {r m : ℕ} (z : Grassmannian r m) :
    ∃ Uz : Matrix (Fin m) (Fin r) ℝ, ∃ hUz : Uzᵀ * Uz = 1,
      z = TauCeti.finiteGrassmannian.ofOrthonormalCols Uz hUz := by
  obtain ⟨fz, hfz⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective z
  let Uz : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ fz.1 j i
  have hUz : Uzᵀ * Uz = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.1 fz.2 i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hij
    simpa [Uz, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm] using hij
  exact ⟨Uz, hUz, by rw [← hfz]; rfl⟩

private theorem projMatrix_mul_self {r m : ℕ} (z : Grassmannian r m) :
    projMatrix z * projMatrix z = projMatrix z := by
  obtain ⟨Uz, hUz, rfl⟩ := exists_orthonormalCols z
  rw [projMatrix_ofOrthonormalCols, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uzᵀ Uz Uzᵀ, hUz, Matrix.one_mul]

private theorem projMatrix_transpose {r m : ℕ} (z : Grassmannian r m) :
    (projMatrix z)ᵀ = projMatrix z := by
  obtain ⟨Uz, hUz, rfl⟩ := exists_orthonormalCols z
  rw [projMatrix_ofOrthonormalCols, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem smul_matModelCLE_scaledProjectorVec (r m : ℕ) (z : Grassmannian r m) :
    (√2 : ℝ) • (matModelCLE m m).symm (scaledProjectorVec r m z) = projMatrix z := by
  rw [scaledProjectorVec_def, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    mul_one_div_cancel (by positivity : √2 ≠ 0), one_smul]

private theorem mvfderiv_scaledProjectorVec_eq {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (v : TangentSpace (GrassmannModel r m)
      (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)) :
    Yᵀ * ((√2 : ℝ) • (matModelCLE m m).symm
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v) * Y) = 0 ∧
      (√2 : ℝ) • (matModelCLE m m).symm
        (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
          (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v) =
        ((√2 : ℝ) • (matModelCLE m m).symm
          (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
            (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v) * Y) * Yᵀ +
          Y * ((√2 : ℝ) • (matModelCLE m m).symm
            (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
              (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v) * Y)ᵀ := by
  let x := TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY
  let dP : Matrix (Fin m) (Fin m) ℝ :=
    (√2 : ℝ) • (matModelCLE m m).symm
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v)
  let vE : GrassmannModelSpace r m := v
  let γ : ℝ → Grassmannian r m := fun t ↦
    (extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x + t • vE)
  have hγ0 : γ 0 = x := by
    simp only [γ, zero_smul, add_zero]
    exact (extChartAt (GrassmannModel r m) x).left_inv (mem_extChartAt_source x)
  have hderiv_P : HasDerivAt (fun t : ℝ ↦ projMatrix (γ t)) dP 0 := by
    have hd1 : HasMFDerivAt 𝓘(ℝ, ℝ) (GrassmannModel r m) γ 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ extChartAt (GrassmannModel r m) x x + t • vE)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight vE) 0 := by
        simpa using (hasFDerivAt_id (0 : ℝ)).smul_const vE
      have h0_pt : extChartAt (GrassmannModel r m) x x + (0 : ℝ) • vE =
          extChartAt (GrassmannModel r m) x x := by rw [zero_smul, add_zero]
      have h2 :=
        (contMDiffOn_extChartAt_symm (I := GrassmannModel r m) (n := ∞) x).mdifferentiableOn
          (by simp) _ (mem_extChartAt_target x)
      have h3 : MDifferentiableAt (GrassmannModel r m) (GrassmannModel r m)
          (extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x) :=
        h2.mdifferentiableAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      have hx_inv : (extChartAt (GrassmannModel r m) x).symm
          (extChartAt (GrassmannModel r m) x x) = x :=
        (extChartAt (GrassmannModel r m) x).left_inv (mem_extChartAt_source x)
      have h4 : HasMFDerivAt (GrassmannModel r m) (GrassmannModel r m)
          (extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x)
          (ContinuousLinearMap.id ℝ (TangentSpace (GrassmannModel r m) x)) := by
        refine ⟨h3.continuousAt, ?_⟩
        have hev : writtenInExtChartAt (GrassmannModel r m) (GrassmannModel r m)
            (extChartAt (GrassmannModel r m) x x)
            (extChartAt (GrassmannModel r m) x).symm =ᶠ[𝓝 (extChartAt (GrassmannModel r m) x x)]
            id := by
          filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
          change extChartAt (GrassmannModel r m)
              ((extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x))
              ((extChartAt (GrassmannModel r m) x).symm z) = z
          rw [hx_inv]
          exact (extChartAt (GrassmannModel r m) x).right_inv hz
        refine (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) ?_
        change extChartAt (GrassmannModel r m)
            ((extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x))
            ((extChartAt (GrassmannModel r m) x).symm (extChartAt (GrassmannModel r m) x x)) =
          extChartAt (GrassmannModel r m) x x
        rw [hx_inv]
      have h4' : HasMFDerivAt (GrassmannModel r m) (GrassmannModel r m)
          (extChartAt (GrassmannModel r m) x).symm
          (extChartAt (GrassmannModel r m) x x + (0 : ℝ) • vE)
          (ContinuousLinearMap.id ℝ (TangentSpace (GrassmannModel r m) x)) := by
        rw [h0_pt]
        exact h4
      have hcomp := h4'.comp 0 h1.hasMFDerivAt
      exact hcomp.congr_mfderiv (ContinuousLinearMap.id_comp _)
    have hmf : HasMFDerivAt (GrassmannModel r m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m)))
        (scaledProjectorVec r m) (γ 0)
        (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ 0)) :=
      ((contMDiff_scaledProjectorVec r m).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd2 : HasFDerivAt (scaledProjectorVec r m ∘ γ)
        ((mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ 0)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) 0 :=
      (hmf.comp 0 hd1).hasFDerivAt
    have hderiv_vec : HasDerivAt (fun t : ℝ ↦ scaledProjectorVec r m (γ t))
        (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v) 0 := by
      have hd2' := hd2.hasDerivAt
      rw [hγ0] at hd2'
      exact hd2'.congr_deriv (by simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq, one_smul])
    have h1 : (fun t : ℝ ↦ projMatrix (γ t)) =
        fun t : ℝ ↦ (√2 : ℝ) • frobMatSymmCLM m (scaledProjectorVec r m (γ t)) :=
      funext fun t ↦ (smul_matModelCLE_scaledProjectorVec r m (γ t)).symm
    rw [h1]
    exact ((hasDerivAt_const (0 : ℝ) (√2 : ℝ)).smul
      ((frobMatSymmCLM m).hasFDerivAt.comp_hasDerivAt 0 hderiv_vec)).congr_deriv (by
        ext i j
        simp only [zero_smul, add_zero, frobMatSymmCLM,
          ContinuousLinearEquiv.coe_coe, Matrix.smul_apply, smul_eq_mul]
        rfl)
  have hdP_self : dP = dP * (Y * Yᵀ) + (Y * Yᵀ) * dP := by
    have hprod := hasDerivAt_matMul hderiv_P hderiv_P
    rw [show (fun t : ℝ ↦ projMatrix (γ t) * projMatrix (γ t)) =
      fun t : ℝ ↦ projMatrix (γ t) from funext fun t ↦ projMatrix_mul_self (γ t)] at hprod
    have huniq := (hprod.unique hderiv_P).symm
    rwa [hγ0, projMatrix_ofOrthonormalCols Y hY] at huniq
  have hdP_orth : Yᵀ * (dP * Y) = 0 := by
    have h1 : Yᵀ * (dP * Y) = Yᵀ * (dP * (Y * (Yᵀ * Y)) + Y * (Yᵀ * (dP * Y))) := by
      calc Yᵀ * (dP * Y) = Yᵀ * (dP * (Y * Yᵀ) + (Y * Yᵀ) * dP) * Y := by
            rw [← hdP_self, Matrix.mul_assoc]
        _ = Yᵀ * (dP * (Y * (Yᵀ * Y)) + Y * (Yᵀ * (dP * Y))) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hY, Matrix.mul_one] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.mul_add, Matrix.add_apply] at hij
    have hij' : (Yᵀ * (dP * Y)) i j =
        (Yᵀ * (dP * Y)) i j + (Yᵀ * (Y * (Yᵀ * (dP * Y)))) i j := hij
    rw [← Matrix.mul_assoc Yᵀ Y, hY, Matrix.one_mul] at hij'
    simp only [Matrix.zero_apply]
    linarith
  have hdP_symm : dPᵀ = dP := by
    have hderiv_PT := hasDerivAt_matTranspose hderiv_P
    rw [show (fun t : ℝ ↦ (projMatrix (γ t))ᵀ) =
      fun t : ℝ ↦ projMatrix (γ t) from funext fun t ↦ projMatrix_transpose (γ t)] at hderiv_PT
    exact hderiv_PT.unique hderiv_P
  refine ⟨hdP_orth, ?_⟩
  change dP = (dP * Y) * Yᵀ + Y * (dP * Y)ᵀ
  calc dP = dP * (Y * Yᵀ) + (Y * Yᵀ) * dP := hdP_self
    _ = (dP * Y) * Yᵀ + Y * (Yᵀ * dPᵀ) := by rw [hdP_symm]; simp only [Matrix.mul_assoc]
    _ = (dP * Y) * Yᵀ + Y * (dP * Y)ᵀ := by rw [Matrix.transpose_mul]

private def tangentSpaceEquivAux {r m : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) :
    { f : TangentSpace (GrassmannModel r m)
        (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) ≃ₗᵢ[ℝ] HorizontalTangent Y //
      ∀ v, (f v).val =
        ((√2 : ℝ) • (matModelCLE m m).symm
          (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
            (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v)) * Y } := by
  set x := TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY
  let dP : TangentSpace (GrassmannModel r m) x →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (√2 : ℝ) • ((matModelCLE m m).symm.toLinearEquiv.toLinearMap.comp
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x :
        TangentSpace (GrassmannModel r m) x →ₗ[ℝ] EuclideanSpace ℝ (Fin (m * m))))
  have hdP_orth : ∀ v : TangentSpace (GrassmannModel r m) x,
      Yᵀ * (dP v * Y) = 0 := fun v ↦
    (mvfderiv_scaledProjectorVec_eq Y hY v).1
  have hdP_eq : ∀ v : TangentSpace (GrassmannModel r m) x,
      dP v = (dP v * Y) * Yᵀ + Y * (dP v * Y)ᵀ := fun v ↦
    (mvfderiv_scaledProjectorVec_eq Y hY v).2
  let toFun : TangentSpace (GrassmannModel r m) x →ₗ[ℝ] HorizontalTangent Y :=
    { toFun := fun v ↦ ⟨dP v * Y, hdP_orth v⟩
      map_add' := fun v w ↦ by ext i j; simp [map_add, Matrix.add_mul]
      map_smul' := fun c v ↦ by ext i j; simp [map_smul, Matrix.smul_mul] }
  have hnorm : ∀ v : TangentSpace (GrassmannModel r m) x, ‖toFun v‖ = ‖v‖ := fun v ↦ by
    have hv_inner : ‖v‖ ^ 2 =
        ⟪mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v,
          mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      exact grassmannRiemannianMetric_inner r m x v v
    have hvec_eq : mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v =
        (1 / √2 : ℝ) • matModelCLE m m (dP v) := by
      dsimp only [dP]
      rw [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, smul_smul,
        one_div_mul_cancel (by positivity : √2 ≠ 0), one_smul]
    have hmat_inner : ‖mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) x v‖ ^ 2 =
        (1 / 2 : ℝ) * ((dP v)ᵀ * dP v).trace := by
      rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
        div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, matModelCLE_apply]
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin m × Fin m ↦ dP v p.1 p.2 ^ 2)
        (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [real_inner_self_eq_norm_sq] at hv_inner
    have hnorm_sq : ‖toFun v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, HorizontalTangent.inner_eq,
        hv_inner, hmat_inner, hdP_eq v, trace_proj_tangent_mul hY (hdP_orth v) (hdP_orth v)]
      change ((dP v * Y)ᵀ * (dP v * Y)).trace =
        (1 / 2 : ℝ) * (2 * ((dP v * Y)ᵀ * (dP v * Y)).trace)
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hnorm_sq
  let iso : TangentSpace (GrassmannModel r m) x →ₗᵢ[ℝ] HorizontalTangent Y :=
    { toLinearMap := toFun
      norm_map' := hnorm }
  have : FiniteDimensional ℝ (HorizontalTangent Y) :=
    FiniteDimensional.of_injective
      { toFun := HorizontalTangent.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (fun _ _ h ↦ HorizontalTangent.ext h)
  have hfinrank : Module.finrank ℝ (HorizontalTangent Y) =
      Module.finrank ℝ (TangentSpace (GrassmannModel r m) x) := by
    classical
    have hrm : r ≤ m := by
      have hinj : Function.Injective Y.toEuclideanLin := by
        intro u v huv
        have h1 : Yᵀ *ᵥ (Y *ᵥ (u - v).ofLp) = 0 := by
          have : Y *ᵥ (u - v).ofLp = 0 := by
            simpa [Matrix.mulVec_sub] using congrArg WithLp.ofLp (sub_eq_zero.2 huv)
          rw [this, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, hY, Matrix.one_mulVec] at h1
        exact sub_eq_zero.1 (WithLp.ofLp_injective 2 h1)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simpa using hle
    let orthMap : Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
      { toFun := fun Δ ↦ Yᵀ * Δ
        map_add' := fun A B ↦ Matrix.mul_add _ _ _
        map_smul' := fun c A ↦ Matrix.mul_smul _ _ _ }
    have hsurj : Function.Surjective orthMap := fun M ↦ ⟨Y * M, by
      simp [orthMap, ← Matrix.mul_assoc, hY]⟩
    have hker : LinearMap.ker orthMap ≃ₗ[ℝ] HorizontalTangent Y :=
      { toFun := fun Δ ↦ ⟨Δ.1, Δ.2⟩
        invFun := fun Δ ↦ ⟨Δ.1, Δ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrk := LinearMap.finrank_range_add_finrank_ker orthMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker.finrank_eq] at hrk
    have hmat_mr : Module.finrank ℝ (Matrix (Fin m) (Fin r) ℝ) = m * r := by
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have hmat_rr : Module.finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r * r := by
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have hdim_H : Module.finrank ℝ (HorizontalTangent Y) = r * (m - r) := by
      rw [hmat_mr, hmat_rr] at hrk
      have hmul : r * r + r * (m - r) = m * r := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hrm, mul_comm]
      omega
    have hdim_T : Module.finrank ℝ (TangentSpace (GrassmannModel r m) x) = r * (m - r) :=
      finrank_euclideanSpace_fin
    exact hdim_H.trans hdim_T.symm
  refine ⟨LinearIsometryEquiv.ofSurjective iso
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank.symm).1 iso.injective),
    fun v ↦ ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective]
  rfl

/-- Linear isometric equivalence between
`TangentSpace (GrassmannModel r m) (ofOrthonormalCols Y hY)` and `HorizontalTangent Y`, given by
$v \mapsto d(\mathrm{proj})_Y(v) Y$. -/
def tangentSpaceEquiv {r m : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) :
    TangentSpace (GrassmannModel r m) (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) ≃ₗᵢ[ℝ]
      HorizontalTangent Y :=
  (tangentSpaceEquivAux Y hY).1

/-- Coordinate formula for `tangentSpaceEquiv`: $v \mapsto d(\mathrm{proj})_Y(v) Y$. -/
@[simp]
theorem tangentSpaceEquiv_val {r m : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (v : TangentSpace (GrassmannModel r m) (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY)) :
    (tangentSpaceEquiv Y hY v).val =
      ((√2 : ℝ) • (matModelCLE m m).symm
        (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m)
          (TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY) v)) * Y :=
  (tangentSpaceEquivAux Y hY).2 v

/-- Evaluating `tangentSpaceEquiv` on `curveVelocity` of a smooth orthonormal-column curve
$t \mapsto \mathrm{span}(Z(t))$ yields $(I_m - Z(t) Z(t)^T) \dot{Z}(t)$. -/
theorem tangentSpaceEquiv_curveVelocity {r m : ℕ} (Z : ℝ → Matrix (Fin m) (Fin r) ℝ)
    (hZ : ∀ t, (Z t)ᵀ * Z t = 1) (hZ_smooth : ∀ i j, ContDiff ℝ ∞ fun t ↦ Z t i j) (t : ℝ) :
    (tangentSpaceEquiv (Z t) (hZ t)
      (TauCeti.Manifold.curveVelocity (GrassmannModel r m)
        (fun s ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z s) (hZ s)) t)).val =
      (1 - Z t * (Z t)ᵀ) * deriv Z t := by
  set γ : ℝ → Grassmannian r m :=
    fun s ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z s) (hZ s)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel r m) ∞ γ :=
    contMDiff_ofOrthonormalCols Z hZ hZ_smooth
  have hP_eq : (fun s : ℝ ↦ projMatrix (γ s)) = fun s ↦ Z s * (Z s)ᵀ :=
    funext fun s ↦ projMatrix_ofOrthonormalCols (Z s) (hZ s)
  have hZ_diff : DifferentiableAt ℝ Z t :=
    differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦
      (hZ_smooth i j).differentiable (by simp) t
  have hderiv_Z : HasDerivAt Z (deriv Z t) t := hZ_diff.hasDerivAt
  have hderiv_ZZT : HasDerivAt (fun s : ℝ ↦ Z s * (Z s)ᵀ)
      (deriv Z t * (Z t)ᵀ + Z t * (deriv Z t)ᵀ) t :=
    hasDerivAt_matMul hderiv_Z (hasDerivAt_matTranspose hderiv_Z)
  have hmf_proj : HasMFDerivAt (GrassmannModel r m)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) (scaledProjectorVec r m) (γ t)
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ t)) :=
    ((contMDiff_scaledProjectorVec r m (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hmf_γ : HasMFDerivAt 𝓘(ℝ, ℝ) (GrassmannModel r m) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t)) :=
    TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hγ_smooth t).mdifferentiableAt (by simp))
  have hd_f : HasFDerivAt (scaledProjectorVec r m ∘ γ)
      ((mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t))) t :=
    (hmf_proj.comp t hmf_γ).hasFDerivAt
  have hderiv_vec : HasDerivAt (fun s : ℝ ↦ scaledProjectorVec r m (γ s))
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ t)
        (TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t)) t :=
    hd_f.hasDerivAt.congr_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
      change mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ t)
        ((1 : ℝ) • TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t) = _
      rw [one_smul])
  have hderiv_vec2 : HasDerivAt (fun s : ℝ ↦ scaledProjectorVec r m (γ s))
      ((1 / √2 : ℝ) • matModelCLE m m (deriv Z t * (Z t)ᵀ + Z t * (deriv Z t)ᵀ)) t := by
    have hvec_eq : (fun s : ℝ ↦ scaledProjectorVec r m (γ s)) =
        fun s : ℝ ↦ (1 / √2 : ℝ) • matModelCLE m m (Z s * (Z s)ᵀ) :=
      funext fun s ↦ by rw [scaledProjectorVec_def, projMatrix_ofOrthonormalCols (Z s) (hZ s)]
    rw [hvec_eq]
    exact ((matModelCLE m m).hasFDerivAt.comp_hasDerivAt t hderiv_ZZT).const_smul (1 / √2 : ℝ)
  have hDP_eq : (√2 : ℝ) • (matModelCLE m m).symm
      (mvfderiv (GrassmannModel r m) (scaledProjectorVec r m) (γ t)
        (TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ t)) =
      deriv Z t * (Z t)ᵀ + Z t * (deriv Z t)ᵀ := by
    rw [hderiv_vec.unique hderiv_vec2, map_smul, ContinuousLinearEquiv.symm_apply_apply,
      smul_smul, mul_one_div_cancel (by positivity : √2 ≠ 0), one_smul]
  rw [tangentSpaceEquiv_val, hDP_eq]
  have horth_deriv : (Z t)ᵀ * deriv Z t + (deriv Z t)ᵀ * Z t = 0 := by
    have hd := hasDerivAt_matMul (hasDerivAt_matTranspose hderiv_Z) hderiv_Z
    have hconst : (fun s : ℝ ↦ (Z s)ᵀ * Z s) = fun _ ↦ (1 : Matrix (Fin r) (Fin r) ℝ) :=
      funext hZ
    rw [hconst] at hd
    exact (add_comm _ _).trans ((hasDerivAt_const t (1 : Matrix (Fin r) (Fin r) ℝ)).unique hd).symm
  have hskew : (deriv Z t)ᵀ * Z t = -((Z t)ᵀ * deriv Z t) :=
    eq_neg_of_add_eq_zero_right horth_deriv
  calc (deriv Z t * (Z t)ᵀ + Z t * (deriv Z t)ᵀ) * Z t
      = deriv Z t * ((Z t)ᵀ * Z t) + Z t * ((deriv Z t)ᵀ * Z t) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = deriv Z t - Z t * ((Z t)ᵀ * deriv Z t) := by
          rw [hZ t, Matrix.mul_one, hskew, Matrix.mul_neg, ← sub_eq_add_neg]
    _ = (1 - Z t * (Z t)ᵀ) * deriv Z t := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-! ### 3. Variational Proof That Thin-SVD Exponential Curves Are Geodesics -/

lemma isWeightedStiefel_weightedGrassmannExpCurve_unit {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix.unitaryGroup (Fin r) ℝ) (σ : Fin r → ℝ)
    (hΔ : Yᵀ * (U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0) (t : ℝ) :
    (WeightedStiefel.weightedGrassmannExpCurve Y 1 U
      (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t)ᵀ *
      WeightedStiefel.weightedGrassmannExpCurve Y 1 U
        (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t = 1 := by
  have h := WeightedStiefel.isWeightedStiefel_weightedGrassmannExpCurve
    (S := (1 : Matrix (Fin m) (Fin m) ℝ))
    (O := (1 : Matrix (Fin m) (Fin m) ℝ)) Matrix.isSymm_one
    ((WeightedStiefel.isWeightedStiefel_iff 1 Y).2 (by simpa using hY))
    (show (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * 1 * 1 = 1 by simp) hU
    (Matrix.mem_unitaryGroup_iff.1 V.2)
    (Matrix.mem_unitaryGroup_iff'.1 V.2)
    ((WeightedStiefel.isInWeightedGrassmannTangent_iff 1 Y
      (1 * U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ)).2
      (by simpa using hΔ)) t
  have h1 := (WeightedStiefel.isWeightedStiefel_iff 1
    (WeightedStiefel.weightedGrassmannExpCurve Y 1 U
      (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t)).1 h
  simpa only [Matrix.mul_one] using h1

private lemma contDiff_weightedGrassmannExpCurve {r m : ℕ}
    (Y U : Matrix (Fin m) (Fin r) ℝ) (Vm : Matrix (Fin r) (Fin r) ℝ) (σ : Fin r → ℝ)
    (i : Fin m) (j : Fin r) :
    ContDiff ℝ ∞ fun t : ℝ ↦ WeightedStiefel.weightedGrassmannExpCurve Y 1 U Vmᵀ σ t i j := by
  simp_rw [WeightedStiefel.weightedGrassmannExpCurve_def]
  simp only [Matrix.one_mul, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  refine ContDiff.sum fun k _ ↦ ContDiff.mul ?_ contDiff_const
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)))

private lemma contMDiff_weightedGrassmannExpCurve {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix.unitaryGroup (Fin r) ℝ) (σ : Fin r → ℝ)
    (hΔ : Yᵀ * (U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0) :
    ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel r m) ∞
      (fun t : ℝ ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols
        (WeightedStiefel.weightedGrassmannExpCurve Y 1 U
          (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t)
        (isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY U hU V σ hΔ t)) :=
  contMDiff_ofOrthonormalCols _ _
    (contDiff_weightedGrassmannExpCurve Y U (V : Matrix (Fin r) (Fin r) ℝ) σ)

private theorem trace_proj_tangent_mul_accel {m r : ℕ}
    {Z H D : Matrix (Fin m) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hZH : Zᵀ * H = 0) (hZD : Zᵀ * D = 0) :
    ((H * Zᵀ + Z * Hᵀ)ᵀ * (-(2 • (Z * S * Zᵀ)) + 2 • (D * Dᵀ))).trace = 0 := by
  have hHZ : Hᵀ * Z = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hZH
  have hDZ : Dᵀ * Z = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hZD
  have hexp : (H * Zᵀ + Z * Hᵀ)ᵀ * (-(2 • (Z * S * Zᵀ)) + 2 • (D * Dᵀ)) =
      -(2 • (Z * Hᵀ * Z * S * Zᵀ)) + 2 • (Z * Hᵀ * D * Dᵀ) +
        -(2 • (H * Zᵀ * Z * S * Zᵀ)) + 2 • (H * Zᵀ * D * Dᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_assoc, smul_add]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul]
  have t1 : (Z * Hᵀ * Z * S * Zᵀ).trace = 0 := by
    rw [Matrix.mul_assoc Z Hᵀ Z, hHZ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.trace_zero]
  have t2 : (Z * Hᵀ * D * Dᵀ).trace = 0 := by
    calc (Z * Hᵀ * D * Dᵀ).trace = (Dᵀ * (Z * Hᵀ * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Dᵀ * Z) * Hᵀ * D).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDZ, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have t3 : (H * Zᵀ * Z * S * Zᵀ).trace = 0 := by
    calc (H * Zᵀ * Z * S * Zᵀ).trace = (Zᵀ * (H * Zᵀ * Z * S)).trace := Matrix.trace_mul_comm _ _
      _ = ((Zᵀ * H) * Zᵀ * Z * S).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZH, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have t4 : (H * Zᵀ * D * Dᵀ).trace = 0 := by
    rw [Matrix.mul_assoc H Zᵀ D, hZD, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [t1, t2, t3, t4]
  simp

/-- **Geodesic property of Grassmann exponential curves**: for any orthonormal matrix $Y$
($Y^T Y = I_r$) and horizontal tangent vector $\Delta = U \mathrm{diag}(\sigma) V^T$
($Y^T \Delta = 0$, $U^T U = I_r$, $V \in O(r)$), the curve
$$\gamma(t) = \mathrm{span}\!\bigl((Y V \cos(t\Theta) + U \sin(t\Theta)) V^T\bigr)$$
is a Riemannian geodesic on $\mathrm{Gr}(r, m)$ for all $t \in \mathbb{R}$. -/
theorem isGeodesicCurveOn_weightedGrassmannExpCurve {r m : ℕ}
    (Y : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1)
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix.unitaryGroup (Fin r) ℝ) (σ : Fin r → ℝ)
    (hΔ : Yᵀ * (U * Matrix.diagonal σ * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 0) :
    TauCeti.Manifold.IsGeodesicCurveOn (GrassmannModel r m)
      (fun t : ℝ ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols
        (WeightedStiefel.weightedGrassmannExpCurve Y 1 U
          (V : Matrix (Fin r) (Fin r) ℝ)ᵀ σ t)
        (isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY U hU V σ hΔ t))
      Set.univ := by
  let Vm : Matrix (Fin r) (Fin r) ℝ := (V : Matrix (Fin r) (Fin r) ℝ)
  let Vt : Matrix (Fin r) (Fin r) ℝ := Vmᵀ
  have hVmV : Vm * Vt = 1 := Matrix.mem_unitaryGroup_iff.1 V.2
  have hVVm : Vt * Vm = 1 := Matrix.mem_unitaryGroup_iff'.1 V.2
  let Z : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun t ↦ WeightedStiefel.weightedGrassmannExpCurve Y 1 U Vt σ t
  have hZ : ∀ t, (Z t)ᵀ * Z t = 1 :=
    isWeightedStiefel_weightedGrassmannExpCurve_unit Y hY U hU V σ hΔ
  let γ : ℝ → Grassmannian r m :=
    fun t ↦ TauCeti.finiteGrassmannian.ofOrthonormalCols (Z t) (hZ t)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (GrassmannModel r m) ∞ γ :=
    contMDiff_weightedGrassmannExpCurve Y hY U hU V σ hΔ
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_univ]
  refine ⟨fun t _ ↦ ((hγ_smooth t).of_le (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt,
    fun t₀ _ ↦ ?_⟩
  let a : ℝ := t₀ - 1
  let b : ℝ := t₀ + 1
  have hab : a < b := by dsimp [a, b]; linarith
  have ht₀_mem : t₀ ∈ uIoo a b := by
    rw [uIoo_of_le hab.le]
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hcrit : TauCeti.Manifold.IsEnergyCritical (GrassmannModel r m) (2 : ℕ∞) γ a b := by
    refine ⟨fun t _ ↦ (hγ_smooth t).of_le (WithTop.coe_le_coe.2 le_top), fun {F} hF0 hF ↦ ?_⟩
    obtain ⟨U₀, V₀, hUo, hVo, h0U, hV, hfUV⟩ :=
      TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF.contMDiffAt
    have hUVo : IsOpen (U₀ ×ˢ V₀) := hUo.prod hVo
    let Φ := scaledProjectorVec r m
    let G : ℝ × ℝ → EuclideanSpace ℝ (Fin (m * m)) := fun z ↦ Φ (F z.1 z.2)
    have hG : ContDiffOn ℝ 2 G (U₀ ×ˢ V₀) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) 2 G (U₀ ×ˢ V₀) :=
        ((contMDiff_scaledProjectorVec r m).of_le
          (WithTop.coe_le_coe.2 le_top)).comp_contMDiffOn hfUV
      simpa [contMDiffOn_iff_contDiffOn] using h1
    let G_t : ℝ × ℝ → EuclideanSpace ℝ (Fin (m * m)) := fun z ↦ fderiv ℝ G z (0, 1)
    let K : ℝ × ℝ → ℝ := fun z ↦ ⟪G_t z, G_t z⟫
    have hfderiv_G : ContDiffOn ℝ 1 (fderiv ℝ G) (U₀ ×ˢ V₀) :=
      hG.fderiv_of_isOpen hUVo (by norm_num)
    have hG_t : ContDiffOn ℝ 1 G_t (U₀ ×ˢ V₀) :=
      hfderiv_G.clm_apply contDiffOn_const
    have hK : ContDiffOn ℝ 1 K (U₀ ×ˢ V₀) :=
      hG_t.inner ℝ hG_t
    have henergy_eq : (fun s ↦ TauCeti.Manifold.energy (GrassmannModel r m) (F s) a b) =ᶠ[𝓝 0]
        fun s ↦ (∫ t in a..b, K (s, t)) / 2 := by
      filter_upwards [hUo.mem_nhds h0U] with s hs
      rw [TauCeti.Manifold.energy_def]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hst : (s, t) ∈ U₀ ×ˢ V₀ := ⟨hs, hV ht⟩
      have hf_st : MDifferentiableAt 𝓘(ℝ, ℝ) (GrassmannModel r m) (F s) t :=
        ((hfUV.contMDiffAt (hUVo.mem_nhds hst)).comp t
          (((contDiffAt_const (c := s)).prodMk contDiffAt_id).contMDiffAt.of_le
            (WithTop.coe_le_coe.2 le_top))).mdifferentiableAt two_ne_zero
      have hd1 : HasDerivAt (fun u ↦ G (s, u))
          (mvfderiv (GrassmannModel r m) Φ (F s t)
            (TauCeti.Manifold.curveVelocity (GrassmannModel r m) (F s) t)) t := by
        have hmf_proj : HasMFDerivAt (GrassmannModel r m)
            𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) Φ (F s t)
            (mvfderiv (GrassmannModel r m) Φ (F s t)) :=
          ((contMDiff_scaledProjectorVec r m (F s t)).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmf_Fs : HasMFDerivAt 𝓘(ℝ, ℝ) (GrassmannModel r m) (F s) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (TauCeti.Manifold.curveVelocity (GrassmannModel r m) (F s) t)) :=
          TauCeti.Manifold.hasMFDerivAt_curveVelocity hf_st
        have hd_f : HasFDerivAt (Φ ∘ F s)
            ((mvfderiv (GrassmannModel r m) Φ (F s t)).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight
                (TauCeti.Manifold.curveVelocity (GrassmannModel r m) (F s) t))) t :=
          (hmf_proj.comp t hmf_Fs).hasFDerivAt
        change HasDerivAt (Φ ∘ F s) _ t
        exact hd_f.hasDerivAt.congr_deriv (by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
          change mvfderiv (GrassmannModel r m) Φ (F s t)
            ((1 : ℝ) • TauCeti.Manifold.curveVelocity (GrassmannModel r m) (F s) t) = _
          rw [one_smul])
      have hd2 : HasDerivAt (fun u ↦ G (s, u)) (G_t (s, t)) t :=
        ((hG.differentiableOn (by simp) (s, t) hst).differentiableAt
          (hUVo.mem_nhds hst)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right s t)
      have hgt : G_t (s, t) = mvfderiv (GrassmannModel r m) Φ (F s t)
          (TauCeti.Manifold.curveVelocity (GrassmannModel r m) (F s) t) := hd2.unique hd1
      dsimp only [K]
      rw [← real_inner_self_eq_norm_sq, hgt]
      dsimp only [Φ]
      exact grassmannRiemannianMetric_inner r m (F s t) _ _
    obtain ⟨_, hK_deriv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hK
      (prod_mono (singleton_subset_iff.mpr h0U) hV)
    refine ((hK_deriv.div_const 2).congr_of_eventuallyEq henergy_eq).congr_deriv ?_
    let V_E : ℝ → EuclideanSpace ℝ (Fin (m * m)) := fun t ↦ fderiv ℝ G (0, t) (1, 0)
    let W_E : ℝ → EuclideanSpace ℝ (Fin (m * m)) := fun t ↦ G_t (0, t)
    have hV_E : ContDiffOn ℝ 1 V_E V₀ :=
      (hfderiv_G.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn
        fun t ht ↦ ⟨h0U, ht⟩).clm_apply contDiffOn_const
    have hW_E : ContDiffOn ℝ 1 W_E V₀ :=
      hG_t.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun t ht ↦ ⟨h0U, ht⟩
    have hVW_diff : ∀ t ∈ V₀,
        HasDerivAt (fun r ↦ ⟪V_E r, W_E r⟫)
          (⟪V_E t, deriv W_E t⟫ + ⟪deriv V_E t, W_E t⟫) t := fun t ht ↦
      ((hV_E.differentiableOn one_ne_zero t ht).differentiableAt
        (hVo.mem_nhds ht)).hasDerivAt.inner ℝ
        ((hW_E.differentiableOn one_ne_zero t ht).differentiableAt
          (hVo.mem_nhds ht)).hasDerivAt
    have hK_pt : ∀ t ∈ V₀, fderiv ℝ K (0, t) (1, 0) / 2 =
        (⟪V_E t, deriv W_E t⟫ + ⟪deriv V_E t, W_E t⟫) - ⟪V_E t, deriv W_E t⟫ := by
      intro t ht
      have h0t : ((0 : ℝ), t) ∈ U₀ ×ˢ V₀ := ⟨h0U, ht⟩
      have hd_G := ((hfderiv_G.differentiableOn one_ne_zero ((0 : ℝ), t) h0t).differentiableAt
        (hUVo.mem_nhds h0t)).hasFDerivAt
      have hGt_s : HasDerivAt (fun s : ℝ ↦ G_t (s, t))
          (fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (1, 0) (0, 1)) 0 := by
        have hcomp :=
          (hd_G.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) ((0 : ℝ), t))).comp_hasDerivAt
            (0 : ℝ) (hasDerivAt_prodMk_left (0 : ℝ) t)
        dsimp only [G_t]
        exact hcomp.congr_deriv (by simp)
      have hK_s : HasDerivAt (fun s : ℝ ↦ K (s, t))
          (2 * ⟪W_E t, fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (1, 0) (0, 1)⟫) 0 := by
        refine (hGt_s.inner ℝ hGt_s).congr_deriv ?_
        dsimp only [W_E]
        rw [real_inner_comm (fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (1, 0) (0, 1)) (G_t ((0 : ℝ), t)),
          ← two_mul]
      have hK_s2 : HasDerivAt (fun s : ℝ ↦ K (s, t)) (fderiv ℝ K ((0 : ℝ), t) (1, 0)) 0 := by
        change HasDerivAt (K ∘ fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) _ 0
        exact ((hK.differentiableOn one_ne_zero ((0 : ℝ), t) h0t).differentiableAt
          (hUVo.mem_nhds h0t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk_left (0 : ℝ) t)
      have hVE_t : HasDerivAt V_E (fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (0, 1) (1, 0)) t := by
        have hcomp :=
          (hd_G.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) ((0 : ℝ), t))).comp_hasDerivAt
            t (hasDerivAt_prodMk_right (0 : ℝ) t)
        dsimp only [V_E]
        exact hcomp.congr_deriv (by simp)
      have hsymm : fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (1, 0) (0, 1) =
          fderiv ℝ (fderiv ℝ G) ((0 : ℝ), t) (0, 1) (1, 0) :=
        ((hG.contDiffAt (hUVo.mem_nhds h0t)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
      have hKf : fderiv ℝ K ((0 : ℝ), t) (1, 0) = 2 * ⟪deriv V_E t, W_E t⟫ := by
        rw [hK_s2.unique hK_s, hsymm, ← hVE_t.deriv, real_inner_comm]
      rw [hKf]
      ring
    have hVE_end : ∀ c : ℝ, c ∈ V₀ → (∀ᶠ s in 𝓝 (0 : ℝ), F s c = F 0 c) → V_E c = 0 := by
      intro c hc hFc
      have hd1 : HasDerivAt (fun s : ℝ ↦ G (s, c)) (V_E c) 0 := by
        change HasDerivAt (G ∘ fun s : ℝ ↦ ((s, c) : ℝ × ℝ)) (V_E c) 0
        exact ((hG.differentiableOn (by simp) ((0 : ℝ), c) ⟨h0U, hc⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, hc⟩)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk_left (0 : ℝ) c)
      have hd2 : HasDerivAt (fun s : ℝ ↦ G (s, c)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (G ((0 : ℝ), c))).congr_of_eventuallyEq
          (hFc.mono fun s hs ↦ by simp [G, hs])
      exact hd1.unique hd2
    have hVW_int : IntervalIntegrable (fun t ↦ ⟪V_E t, deriv W_E t⟫ + ⟪deriv V_E t, W_E t⟫)
        MeasureTheory.volume a b :=
      (((hV_E.continuousOn.inner (hW_E.continuousOn_deriv_of_isOpen hVo le_rfl)).add
        ((hV_E.continuousOn_deriv_of_isOpen hVo le_rfl).inner
          hW_E.continuousOn)).mono hV).intervalIntegrable
    have hFTC : ∫ t in a..b, (⟪V_E t, deriv W_E t⟫ + ⟪deriv V_E t, W_E t⟫) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hVW_diff t (hV ht)) hVW_int,
        hVE_end a (hV left_mem_uIcc) hF.eventually_apply_left,
        hVE_end b (hV right_mem_uIcc) hF.eventually_apply_right,
        inner_zero_left, inner_zero_left, sub_self]
    let Z₁ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun s ↦
      (-(Y * Vm * Matrix.diagonal (fun i ↦ σ i * Real.sin (s * σ i))) +
        U * Matrix.diagonal (fun i ↦ σ i * Real.cos (s * σ i))) * Vt
    let S : Matrix (Fin r) (Fin r) ℝ :=
      Vm * Matrix.diagonal (fun i ↦ σ i * σ i) * Vt
    let Z₂ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun s ↦ -(Z s * S)
    have hZ_eq : Z = fun s ↦
        (Y * Vm * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
          U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) * Vt := by
      funext s
      simp only [Z, Vt]
      rw [WeightedStiefel.weightedGrassmannExpCurve_def, Matrix.one_mul, Matrix.transpose_transpose]
    have hZ₁ : ∀ s : ℝ, HasDerivAt Z (Z₁ s) s := fun s ↦ by
      have hcos : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ Real.cos (u * σ i))
          (Matrix.diagonal fun i ↦ -(σ i * Real.sin (s * σ i))) s :=
        hasDerivAt_matDiagonal (f' := fun i ↦ -(σ i * Real.sin (s * σ i))) fun i ↦
          (((hasDerivAt_id' s).mul_const (σ i)).cos).congr_deriv (by ring)
      have hsin : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ Real.sin (u * σ i))
          (Matrix.diagonal fun i ↦ σ i * Real.cos (s * σ i)) s :=
        hasDerivAt_matDiagonal (f' := fun i ↦ σ i * Real.cos (s * σ i)) fun i ↦
          (((hasDerivAt_id' s).mul_const (σ i)).sin).congr_deriv (by ring)
      rw [hZ_eq]
      refine (hasDerivAt_matMul ((hasDerivAt_matMul (hasDerivAt_const s (Y * Vm)) hcos).fun_add
        (hasDerivAt_matMul (hasDerivAt_const s U) hsin)) (hasDerivAt_const s Vt)).congr_deriv ?_
      have hneg : Matrix.diagonal (fun i ↦ -(σ i * Real.sin (s * σ i))) =
          -(Matrix.diagonal fun i ↦ σ i * Real.sin (s * σ i)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      simp only [Z₁, hneg, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg]
    have hZ₂ : ∀ s : ℝ, HasDerivAt Z₁ (Z₂ s) s := fun s ↦ by
      have hsin : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ σ i * Real.sin (u * σ i))
          (Matrix.diagonal fun i ↦ σ i * σ i * Real.cos (s * σ i)) s :=
        hasDerivAt_matDiagonal (f' := fun i ↦ σ i * σ i * Real.cos (s * σ i)) fun i ↦
          ((((hasDerivAt_id' s).mul_const (σ i)).sin).const_mul (σ i)).congr_deriv (by ring)
      have hcos' : HasDerivAt (fun u ↦ Matrix.diagonal fun i ↦ σ i * Real.cos (u * σ i))
          (Matrix.diagonal fun i ↦ -(σ i * σ i * Real.sin (s * σ i))) s :=
        hasDerivAt_matDiagonal (f' := fun i ↦ -(σ i * σ i * Real.sin (s * σ i))) fun i ↦
          ((((hasDerivAt_id' s).mul_const (σ i)).cos).const_mul (σ i)).congr_deriv (by ring)
      refine (hasDerivAt_matMul ((hasDerivAt_matMul (hasDerivAt_const s (Y * Vm)) hsin).neg.fun_add
        (hasDerivAt_matMul (hasDerivAt_const s U) hcos')) (hasDerivAt_const s Vt)).congr_deriv ?_
      have hneg_diag : Matrix.diagonal (fun i ↦ -(σ i * σ i * Real.sin (s * σ i))) =
          -(Matrix.diagonal fun i ↦ σ i * σ i * Real.sin (s * σ i)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have hmc : Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) *
          Matrix.diagonal (fun i ↦ σ i * σ i) =
          Matrix.diagonal (fun i ↦ σ i * σ i * Real.cos (s * σ i)) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
      have hms : Matrix.diagonal (fun i ↦ Real.sin (s * σ i)) *
          Matrix.diagonal (fun i ↦ σ i * σ i) =
          Matrix.diagonal (fun i ↦ σ i * σ i * Real.sin (s * σ i)) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
      simp only [hneg_diag, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg]
      have heq_sub : -(Y * Vm * Matrix.diagonal (fun i ↦ σ i * σ i * Real.cos (s * σ i))) +
          -(U * Matrix.diagonal (fun i ↦ σ i * σ i * Real.sin (s * σ i))) =
          -((Y * Vm * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
              U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) *
            Matrix.diagonal (fun i ↦ σ i * σ i)) := by
        rw [Matrix.add_mul, Matrix.mul_assoc (Y * Vm), hmc, Matrix.mul_assoc U, hms, neg_add]
      rw [heq_sub, Matrix.neg_mul]
      have hZS : (Y * Vm * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
          U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) *
          Matrix.diagonal (fun i ↦ σ i * σ i) * Vt = Z s * S := by
        calc (Y * Vm * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
              U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) *
              Matrix.diagonal (fun i ↦ σ i * σ i) * Vt
            = (Y * Vm * Matrix.diagonal (fun i ↦ Real.cos (s * σ i)) +
                U * Matrix.diagonal (fun i ↦ Real.sin (s * σ i))) *
                (Vt * Vm) * Matrix.diagonal (fun i ↦ σ i * σ i) * Vt := by
                rw [hVVm, Matrix.mul_one]
          _ = Z s * S := by
                rw [congrFun hZ_eq s]
                simp only [S, Matrix.mul_assoc]
      rw [hZS]
    have hZ_orth1 : ∀ s : ℝ, (Z s)ᵀ * Z₁ s = 0 := fun s ↦ by
      have hYU : Yᵀ * U * Matrix.diagonal σ = 0 := by
        calc Yᵀ * U * Matrix.diagonal σ = (Yᵀ * (U * Matrix.diagonal σ * Vt)) * Vm := by
              simp only [Matrix.mul_assoc, hVVm, Matrix.mul_one]
          _ = 0 := by rw [hΔ, Matrix.zero_mul]
      have hYU_diag :
          ∀ f : Fin r → ℝ, Yᵀ * U * Matrix.diagonal (fun i ↦ σ i * f i) = 0 := fun f ↦ by
        rw [show Matrix.diagonal (fun i ↦ σ i * f i) = Matrix.diagonal σ * Matrix.diagonal f from
          (Matrix.diagonal_mul_diagonal _ _).symm, ← Matrix.mul_assoc, hYU, Matrix.zero_mul]
      have hDsUY : Matrix.diagonal (fun i ↦ Real.sin (s * σ i)) * Uᵀ * Y = 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.zero_apply]
        by_cases hσ : σ i = 0
        · simp [hσ]
        · have hij := congrFun (congrFun hYU j) i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hij
          have hsum0 : (∑ x : Fin m, Real.sin (s * σ i) * U x i * Y x j) =
              Real.sin (s * σ i) * ∑ x : Fin m, Y x j * U x i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
          rw [hsum0, (mul_eq_zero.1 hij).resolve_right hσ, mul_zero]
      set Dc := Matrix.diagonal (fun i ↦ Real.cos (s * σ i))
      set Ds := Matrix.diagonal (fun i ↦ Real.sin (s * σ i))
      set Dss := Matrix.diagonal (fun i ↦ σ i * Real.sin (s * σ i))
      set Dsc := Matrix.diagonal (fun i ↦ σ i * Real.cos (s * σ i))
      have hmid : (Dc * Vt * Yᵀ + Ds * Uᵀ) * (-(Y * Vm * Dss) + U * Dsc) = 0 := by
        have t1 : Dc * Vt * Yᵀ * (Y * Vm * Dss) = Dc * Dss := by
          calc Dc * Vt * Yᵀ * (Y * Vm * Dss)
              = Dc * Vt * (Yᵀ * Y) * Vm * Dss := by simp only [Matrix.mul_assoc]
            _ = Dc * (Vt * Vm) * Dss := by rw [hY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Dc * Dss := by rw [hVVm, Matrix.mul_one]
        have t2 : Dc * Vt * Yᵀ * (U * Dsc) = 0 := by
          calc Dc * Vt * Yᵀ * (U * Dsc) = Dc * Vt * (Yᵀ * U * Dsc) := by
                simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hYU_diag, Matrix.mul_zero]
        have t3 : Ds * Uᵀ * (Y * Vm * Dss) = 0 := by
          calc Ds * Uᵀ * (Y * Vm * Dss) = (Ds * Uᵀ * Y) * (Vm * Dss) := by
                simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hDsUY, Matrix.zero_mul]
        have t4 : Ds * Uᵀ * (U * Dsc) = Ds * Dsc := by
          calc Ds * Uᵀ * (U * Dsc) = Ds * (Uᵀ * U) * Dsc := by simp only [Matrix.mul_assoc]
            _ = Ds * Dsc := by rw [hU, Matrix.mul_one]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg,
          t1, t2, t3, t4, neg_zero, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      calc (Z s)ᵀ * Z₁ s
          = Vm * ((Dc * Vt * Yᵀ + Ds * Uᵀ) * (-(Y * Vm * Dss) + U * Dsc)) * Vt := by
              simp only [Z, Z₁, Vt, Dc, Ds, Dss, Dsc]
              rw [WeightedStiefel.weightedGrassmannExpCurve_def]
              simp only [Matrix.one_mul, Matrix.transpose_add, Matrix.transpose_mul,
                Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
    let P_curve : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ Z s * (Z s)ᵀ
    let P_curve₁ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ Z₁ s * (Z s)ᵀ + Z s * (Z₁ s)ᵀ
    let P_curve₂ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦
      -(2 • (Z s * S * (Z s)ᵀ)) + 2 • (Z₁ s * (Z₁ s)ᵀ)
    have hP₁ : ∀ s : ℝ, HasDerivAt P_curve (P_curve₁ s) s := fun s ↦
      hasDerivAt_matMul (hZ₁ s) (hasDerivAt_matTranspose (hZ₁ s))
    have hP₂ : ∀ s : ℝ, HasDerivAt P_curve₁ (P_curve₂ s) s := fun s ↦ by
      have hS_symm : Sᵀ = S := by
        simp only [S, Vt, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      refine ((hasDerivAt_matMul (hZ₂ s) (hasDerivAt_matTranspose (hZ₁ s))).add
        (hasDerivAt_matMul (hZ₁ s) (hasDerivAt_matTranspose (hZ₂ s)))).congr_deriv ?_
      rw [show Z₂ s * (Z s)ᵀ = -(Z s * S * (Z s)ᵀ) by
            simp only [Z₂, Matrix.neg_mul, Matrix.mul_assoc],
        show Z s * (Z₂ s)ᵀ = -(Z s * S * (Z s)ᵀ) by
          simp only [Z₂, Matrix.transpose_neg, Matrix.transpose_mul, hS_symm, Matrix.mul_neg,
            Matrix.mul_assoc]]
      dsimp only [P_curve₂]
      simp only [two_smul, neg_add_rev]
      abel
    have hWE_eq : ∀ s ∈ V₀, W_E s = (1 / √2 : ℝ) • frobMatCLM m (P_curve₁ s) := by
      intro s hs
      have hd1 : HasDerivAt (fun u ↦ G (0, u)) (W_E s) s :=
        ((hG.differentiableOn (by simp) ((0 : ℝ), s) ⟨h0U, hs⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, hs⟩)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
      have hG0_eq : (fun u : ℝ ↦ G (0, u)) =
          fun u : ℝ ↦ (1 / √2 : ℝ) • frobMatCLM m (P_curve u) := by
        ext u k
        dsimp only [G, Φ, P_curve]
        rw [scaledProjectorVec_def, hF0]
        change ((1 / √2 : ℝ) • matModelCLE m m (projMatrix (γ u))).ofLp k = _
        have hP_γ : projMatrix (γ u) = Z u * (Z u)ᵀ :=
          projMatrix_ofOrthonormalCols (Z u) (hZ u)
        rw [hP_γ]
        rfl
      have hd2 : HasDerivAt (fun u ↦ G (0, u))
          ((1 / √2 : ℝ) • frobMatCLM m (P_curve₁ s)) s := by
        rw [hG0_eq]
        exact ((hasDerivAt_const s (1 / √2 : ℝ)).smul
          ((frobMatCLM m).hasFDerivAt.comp_hasDerivAt s (hP₁ s))).congr_deriv (by
            ext k
            simp only [zero_smul, add_zero]
            rfl)
      exact hd1.unique hd2
    have hdWE_eq : ∀ t ∈ V₀, deriv W_E t = (1 / √2 : ℝ) • frobMatCLM m (P_curve₂ t) := by
      intro t ht
      have hev : W_E =ᶠ[𝓝 t] fun s ↦ (1 / √2 : ℝ) • frobMatCLM m (P_curve₁ s) :=
        Filter.eventuallyEq_of_mem (hVo.mem_nhds ht) hWE_eq
      have hd : HasDerivAt (fun s ↦ (1 / √2 : ℝ) • frobMatCLM m (P_curve₁ s))
          ((1 / √2 : ℝ) • frobMatCLM m (P_curve₂ t)) t :=
        ((hasDerivAt_const t (1 / √2 : ℝ)).smul
          ((frobMatCLM m).hasFDerivAt.comp_hasDerivAt t (hP₂ t))).congr_deriv (by
            ext k
            simp only [zero_smul, add_zero]
            rfl)
      exact (hd.congr_of_eventuallyEq hev).deriv
    have horth_VW : ∀ t ∈ V₀, ⟪V_E t, deriv W_E t⟫ = 0 := by
      intro t ht
      have hf0t : MDifferentiableAt 𝓘(ℝ, ℝ) (GrassmannModel r m) (fun s ↦ F s t) 0 :=
        ((hfUV.contMDiffAt (hUVo.mem_nhds ⟨h0U, ht⟩)).comp (0 : ℝ)
          ((contDiff_prodMk_left t).contMDiff.of_le
            (WithTop.coe_le_coe.2 le_top)).contMDiffAt).mdifferentiableAt two_ne_zero
      have hd1 : HasDerivAt (fun s ↦ G (s, t))
          (mvfderiv (GrassmannModel r m) Φ (γ t)
            (TauCeti.Manifold.variationField (GrassmannModel r m) F t)) 0 := by
        have hF0t : F 0 t = γ t := congrFun hF0 t
        have hmf_proj : HasMFDerivAt (GrassmannModel r m)
            𝓘(ℝ, EuclideanSpace ℝ (Fin (m * m))) Φ (F 0 t)
            (mvfderiv (GrassmannModel r m) Φ (F 0 t)) :=
          ((contMDiff_scaledProjectorVec r m (F 0 t)).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmf_F : HasMFDerivAt 𝓘(ℝ, ℝ) (GrassmannModel r m) (fun s ↦ F s t) 0
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (TauCeti.Manifold.variationField (GrassmannModel r m) F t)) := by
          simpa only [TauCeti.Manifold.variationField_def] using
            TauCeti.Manifold.hasMFDerivAt_curveVelocity hf0t
        have hd_f : HasFDerivAt (Φ ∘ fun s ↦ F s t)
            ((mvfderiv (GrassmannModel r m) Φ (F 0 t)).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight
                (TauCeti.Manifold.variationField (GrassmannModel r m) F t))) 0 :=
          (hmf_proj.comp (0 : ℝ) hmf_F).hasFDerivAt
        have h' : HasDerivAt (fun s : ℝ ↦ Φ (F s t))
            (mvfderiv (GrassmannModel r m) Φ (F 0 t)
              (TauCeti.Manifold.variationField (GrassmannModel r m) F t)) 0 :=
          hd_f.hasDerivAt.congr_deriv (by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
            change mvfderiv (GrassmannModel r m) Φ (F 0 t)
              ((1 : ℝ) • TauCeti.Manifold.variationField (GrassmannModel r m) F t) = _
            rw [one_smul])
        rwa [hF0t] at h'
      have hd2 : HasDerivAt (fun s ↦ G (s, t)) (V_E t) 0 := by
        change HasDerivAt (G ∘ fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) (V_E t) 0
        exact ((hG.differentiableOn (by simp) ((0 : ℝ), t) ⟨h0U, ht⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, ht⟩)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk_left (0 : ℝ) t)
      have hVE_mvf : V_E t = mvfderiv (GrassmannModel r m) Φ (γ t)
          (TauCeti.Manifold.variationField (GrassmannModel r m) F t) :=
        hd2.unique hd1
      let v : TangentSpace (GrassmannModel r m) (γ t) :=
        TauCeti.Manifold.variationField (GrassmannModel r m) F t
      let Δ : HorizontalTangent (Z t) := tangentSpaceEquiv (Z t) (hZ t) v
      have hΔ_eq : V_E t = (1 / √2 : ℝ) • frobMatCLM m (Δ.val * (Z t)ᵀ + Z t * Δ.valᵀ) := by
        have h1 : (√2 : ℝ) • (matModelCLE m m).symm (V_E t) =
            Δ.val * (Z t)ᵀ + Z t * Δ.valᵀ := by
          rw [hVE_mvf]
          have h2 := (mvfderiv_scaledProjectorVec_eq (Z t) (hZ t) v).2
          have hΔv : Δ.val = ((√2 : ℝ) • (matModelCLE m m).symm
              (mvfderiv (GrassmannModel r m) Φ (γ t) v)) * Z t :=
            tangentSpaceEquiv_val (Z t) (hZ t) v
          rwa [← hΔv] at h2
        apply (matModelCLE m m).symm.injective
        have hsymm_eq : (matModelCLE m m).symm
            ((1 / √2 : ℝ) • frobMatCLM m (Δ.val * (Z t)ᵀ + Z t * Δ.valᵀ)) =
            (1 / √2 : ℝ) • (Δ.val * (Z t)ᵀ + Z t * Δ.valᵀ) := by
          rw [map_smul]
          congr 1
          ext i j
          simp [frobMatCLM, Equiv.symm_apply_apply]
        rw [hsymm_eq]
        calc (matModelCLE m m).symm (V_E t)
            = (1 / √2 : ℝ) • (√2 • (matModelCLE m m).symm (V_E t)) := by
                rw [smul_smul, one_div_mul_cancel (by positivity : √2 ≠ 0), one_smul]
          _ = (1 / √2 : ℝ) • (Δ.val * (Z t)ᵀ + Z t * Δ.valᵀ) := by rw [h1]
      rw [hΔ_eq, hdWE_eq t ht, inner_smul_left, inner_smul_right,
        inner_frobMatCLM, trace_proj_tangent_mul_accel Δ.orth (hZ_orth1 t)]
      simp
    have hint_eq : ∫ t in a..b, fderiv ℝ K (0, t) (1, 0) =
        2 * ∫ t in a..b, (⟪V_E t, deriv W_E t⟫ + ⟪deriv V_E t, W_E t⟫) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have h1 := hK_pt t (hV ht)
      have h2 := horth_VW t (hV ht)
      linarith
    rw [hint_eq, hFTC]
    simp
  have hgeo_loc := (TauCeti.Manifold.isEnergyCritical_iff_isGeodesicCurveOn (n := (2 : ℕ∞))
    (le_refl 2) (fun t _ ↦ (hγ_smooth t).of_le (WithTop.coe_le_coe.2 le_top))).1 hcrit
  exact ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1 hgeo_loc).2 t₀ ht₀_mem

end Papers.arxiv_2606_16463
