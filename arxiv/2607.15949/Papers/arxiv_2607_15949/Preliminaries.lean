module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Preliminaries: Weighted Norms and Stochastic LTI State-Space Models

This module formalizes Subsections 2.1 and 2.2 of András Sasfi, Alberto Padoan, Ivan
Markovsky, and Florian Dörfler, *"Gaussian behaviors and stochastic data-driven control"*
(`arXiv:2607.15949v1`), under standard Lean axioms:

1. **Weighted quadratic semi-norms and trace-Frobenius identities**: `weightedSqNorm`,
   `weightedNorm`, `CFC.sqrt` factorizations, definiteness ($P \succ 0$), triangle inequality,
   homogeneity, convexity/strict convexity, inverse-matrix duality, and $\mathrm{tr}(Q K S K^\top)$
   factorization, nonnegativity (`trace_mul_transpose_mul_nonneg`), and convexity.
2. **Discrete-time stochastic LTI state-space systems**: `StochasticStateSpace`, `stateSeq`,
   `outputSeq`, `stateSeq_eq_pow_add_sum`, `extObservabilityMatrix`, `blockToeplitzInput`,
   `blockToeplitzNoise`, and `outputSeq_eq_observability_add_toeplitz`.

## Source correspondence (`main.tex`)

- Subsection 2.1: `weightedSqNorm`, `weightedNorm`, `weightedSqNorm_inv_posDef`,
  `trace_mul_transpose_mul_eq_trace_cfcSqrt`, `trace_mul_transpose_mul_nonneg`,
  `convexOn_trace_mul_transpose_mul`.
- Subsection 2.2 (stochastic LTI state-space systems and lifted rollout):
  `StochasticStateSpace`, `stateSeq`, `outputSeq`, `extObservabilityMatrix`,
  `blockToeplitzInput`, `blockToeplitzNoise`, `outputSeq_eq_observability_add_toeplitz`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15949

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Weighted Quadratic Semi-Norms and Trace-Frobenius Identities -/

section WeightedNorms

variable {N : ℕ}

/-- Weighted squared semi-norm $\|x\|_P^2 = x^\top P x$. -/
noncomputable def weightedSqNorm (P : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪x, P.toEuclideanLin x⟫_ℝ

/-- Definitional unfolding of `weightedSqNorm`. -/
theorem weightedSqNorm_def (P : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm P x = ⟪x, P.toEuclideanLin x⟫_ℝ := rfl

/-- Dot-product form $\|x\|_P^2 = x \cdot (P x)$ of `weightedSqNorm`. -/
theorem weightedSqNorm_eq_dotProduct (P : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : weightedSqNorm P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  simp only [weightedSqNorm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Weighted squared semi-norm with zero weight matrix vanishes. -/
@[simp, grind =] lemma weightedSqNorm_zero_left (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm (0 : Matrix (Fin N) (Fin N) ℝ) x = 0 := by simp [weightedSqNorm_def]

/-- Weighted squared semi-norm of the zero vector vanishes. -/
@[simp, grind =] lemma weightedSqNorm_zero_right (P : Matrix (Fin N) (Fin N) ℝ) :
    weightedSqNorm P 0 = 0 := by simp [weightedSqNorm_def]

/-- Weighted squared semi-norm with identity weight equals the squared Euclidean norm. -/
@[simp, grind =] lemma weightedSqNorm_one (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm (1 : Matrix (Fin N) (Fin N) ℝ) x = ‖x‖ ^ 2 := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x := by ext i; simp
  rw [weightedSqNorm_def, h1, real_inner_self_eq_norm_sq]

/-- Quadratic homogeneity $\|c x\|_P^2 = c^2 \|x\|_P^2$ of `weightedSqNorm`. -/
@[simp, grind =] lemma weightedSqNorm_smul (P : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : weightedSqNorm P (c • x) = c ^ 2 * weightedSqNorm P x := by
  simp only [weightedSqNorm_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring

/-- Sign invariance $\|-x\|_P^2 = \|x\|_P^2$ of `weightedSqNorm`. -/
@[simp, grind =] lemma weightedSqNorm_neg (P : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : weightedSqNorm P (-x) = weightedSqNorm P x := by
  rw [← neg_one_smul ℝ x, weightedSqNorm_smul]; norm_num

/-- Additivity of `weightedSqNorm` in the weight matrix. -/
theorem weightedSqNorm_add_left (P₁ P₂ : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm (P₁ + P₂) x = weightedSqNorm P₁ x + weightedSqNorm P₂ x := by
  simp only [weightedSqNorm_def, map_add, LinearMap.add_apply, inner_add_right]

/-- Scalar homogeneity of `weightedSqNorm` in the weight matrix. -/
theorem weightedSqNorm_smul_left (c : ℝ) (P : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : weightedSqNorm (c • P) x = c * weightedSqNorm P x := by
  simp only [weightedSqNorm_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, map_smul,
    LinearMap.smul_apply, inner_smul_right]

private lemma toEuclideanLin_mul' {L M K : ℕ}
    (A : Matrix (Fin L) (Fin M) ℝ) (B : Matrix (Fin M) (Fin K) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin K) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin M) ℝ).toBasis (EuclideanSpace.basisFun (Fin L) ℝ).toBasis A B

private lemma cfcSqrt_isHermitian {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) :
    (CFC.sqrt P).IsHermitian := (CFC.sqrt_nonneg P).isSelfAdjoint

private lemma cfcSqrt_mul_self {M : ℕ} (P : Matrix (Fin M) (Fin M) ℝ) (hP : P.PosSemidef) :
    CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.nonneg

/-- Nonnegativity of `weightedSqNorm` for positive semi-definite weight matrices $P \succeq 0$. -/
theorem weightedSqNorm_nonneg (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ weightedSqNorm P x := by
  rw [weightedSqNorm_eq_dotProduct]; simpa using hP.dotProduct_mulVec_nonneg x.ofLp

/-- Euclidean square-root factorization $\|x\|_P^2 = \|P^{1/2} x\|_2^2$ for $P \succeq 0$. -/
theorem weightedSqNorm_eq_norm_sq_cfcSqrt (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm P x = ‖(CFC.sqrt P).toEuclideanLin x‖ ^ 2 := by
  have hsymm : (CFC.sqrt P).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (cfcSqrt_isHermitian P)
  rw [← real_inner_self_eq_norm_sq, hsymm _, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul', cfcSqrt_mul_self P hP, weightedSqNorm_def]

/-- Definiteness of `weightedSqNorm`: for $P \succ 0$, $\|x\|_P^2 = 0$ if and only if $x = 0$. -/
theorem weightedSqNorm_eq_zero_iff (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin N)) : weightedSqNorm P x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ weightedSqNorm_zero_right P⟩
  by_contra hx0
  have hpos := hP.dotProduct_mulVec_pos (fun h ↦ hx0 (WithLp.ofLp_injective _ h))
  exact (by simpa [weightedSqNorm_eq_dotProduct] using hpos : 0 < weightedSqNorm P x).ne' hx

/-- Strict positivity of `weightedSqNorm` on nonzero vectors when $P \succ 0$. -/
theorem weightedSqNorm_pos (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) : 0 < weightedSqNorm P x :=
  lt_of_le_of_ne (weightedSqNorm_nonneg P hP.posSemidef x)
    (Ne.symm ((weightedSqNorm_eq_zero_iff P hP x).not.mpr hx))

/-- Weighted semi-norm $\|x\|_P = \sqrt{x^\top P x}$. -/
noncomputable def weightedNorm (P : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ := √(weightedSqNorm P x)

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def (P : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    weightedNorm P x = √(weightedSqNorm P x) := rfl

/-- Weighted semi-norm with zero weight matrix vanishes. -/
@[simp, grind =] lemma weightedNorm_zero_left (x : EuclideanSpace ℝ (Fin N)) :
    weightedNorm (0 : Matrix (Fin N) (Fin N) ℝ) x = 0 := by simp [weightedNorm_def]

/-- Weighted semi-norm of the zero vector vanishes. -/
@[simp, grind =] lemma weightedNorm_zero_right (P : Matrix (Fin N) (Fin N) ℝ) :
    weightedNorm P 0 = 0 := by simp [weightedNorm_def]

/-- Weighted semi-norm with identity weight equals the Euclidean norm. -/
@[simp, grind =] lemma weightedNorm_one (x : EuclideanSpace ℝ (Fin N)) :
    weightedNorm (1 : Matrix (Fin N) (Fin N) ℝ) x = ‖x‖ := by simp [weightedNorm_def]

/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg (P : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ weightedNorm P x := Real.sqrt_nonneg _

/-- Squaring `weightedNorm` recovers `weightedSqNorm` when $P \succeq 0$. -/
theorem weightedNorm_sq (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) : weightedNorm P x ^ 2 = weightedSqNorm P x :=
  Real.sq_sqrt (weightedSqNorm_nonneg P hP x)

/-- Euclidean square-root representation $\|x\|_P = \|P^{1/2} x\|_2$ for $P \succeq 0$. -/
theorem weightedNorm_eq_norm_cfcSqrt (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) : weightedNorm P x = ‖(CFC.sqrt P).toEuclideanLin x‖ := by
  rw [weightedNorm_def, weightedSqNorm_eq_norm_sq_cfcSqrt P hP x, Real.sqrt_sq (norm_nonneg _)]

/-- Definiteness of `weightedNorm`: for $P \succ 0$, $\|x\|_P = 0$ if and only if $x = 0$. -/
theorem weightedNorm_eq_zero_iff (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin N)) : weightedNorm P x = 0 ↔ x = 0 := by
  rw [weightedNorm_def, Real.sqrt_eq_zero (weightedSqNorm_nonneg P hP.posSemidef x),
    weightedSqNorm_eq_zero_iff P hP x]

/-- Triangle inequality $\|x + y\|_P \le \|x\|_P + \|y\|_P$ for $P \succeq 0$. -/
theorem weightedNorm_add_le (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin N)) :
    weightedNorm P (x + y) ≤ weightedNorm P x + weightedNorm P y := by
  simp only [weightedNorm_eq_norm_cfcSqrt P hP, map_add]; exact norm_add_le _ _

/-- Absolute homogeneity $\|c x\|_P = |c| \|x\|_P$ for $P \succeq 0$. -/
theorem weightedNorm_smul (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) : weightedNorm P (c • x) = |c| * weightedNorm P x := by
  simp only [weightedNorm_eq_norm_cfcSqrt P hP, map_smul, norm_smul, Real.norm_eq_abs]

/-- Convexity of the weighted semi-norm $x \mapsto \|x\|_P$ on $\mathbb{R}^N$ for $P \succeq 0$. -/
theorem convexOn_weightedNorm (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef) :
    ConvexOn ℝ Set.univ (weightedNorm P) := by
  rw [show weightedNorm P = norm ∘ (CFC.sqrt P).toEuclideanLin from
    funext (weightedNorm_eq_norm_cfcSqrt P hP)]
  exact convexOn_univ_norm.comp_linearMap (CFC.sqrt P).toEuclideanLin

private lemma inner_norm_sq_convex_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hid := inner_norm_sq_convex_identity u v hab
  have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  change ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2; linarith

private lemma strictConvexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrictConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hid := inner_norm_sq_convex_identity u v hab
  have hpos : 0 < a * b * ‖u - v‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr huv))
  change ‖a • u + b • v‖ ^ 2 < a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2; linarith

/-- Convexity of $x \mapsto \|x\|_P^2$ on $\mathbb{R}^N$ for $P \succeq 0$. -/
theorem convexOn_weightedSqNorm (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosSemidef) :
    ConvexOn ℝ Set.univ (weightedSqNorm P) := by
  rw [show weightedSqNorm P = (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u‖ ^ 2) ∘
      (CFC.sqrt P).toEuclideanLin from funext (weightedSqNorm_eq_norm_sq_cfcSqrt P hP)]
  exact convexOn_univ_norm_sq.comp_linearMap (CFC.sqrt P).toEuclideanLin

/-- Strict convexity of $x \mapsto \|x\|_P^2$ on $\mathbb{R}^N$ for $P \succ 0$. -/
theorem strictConvexOn_weightedSqNorm (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef) :
    StrictConvexOn ℝ Set.univ (weightedSqNorm P) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [weightedSqNorm_eq_norm_sq_cfcSqrt P hP.posSemidef, map_add, map_smul]
  refine strictConvexOn_univ_norm_sq.2 (Set.mem_univ _) (Set.mem_univ _) ?_ ha hb hab
  intro heq; apply hxy
  rw [← sub_eq_zero, ← weightedSqNorm_eq_zero_iff P hP,
    weightedSqNorm_eq_norm_sq_cfcSqrt P hP.posSemidef, map_sub, heq, sub_self, norm_zero]
  norm_num

/-- Inverse-matrix quadratic identity $\|P x\|_{P^{-1}}^2 = \|x\|_P^2$ for $P \succ 0$. -/
theorem weightedSqNorm_inv_posDef (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm P⁻¹ (P.toEuclideanLin x) = weightedSqNorm P x := by
  have hsymm : P.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x := by ext i; simp
  rw [weightedSqNorm_def, ← LinearMap.comp_apply, ← toEuclideanLin_mul',
    nonsing_inv_mul P hP.det_pos.ne'.isUnit, h1, hsymm x x, weightedSqNorm_def]

/-- Dual inverse-matrix quadratic identity $\|P^{-1} y\|_P^2 = \|y\|_{P^{-1}}^2$ for $P \succ 0$. -/
theorem weightedSqNorm_posDef_inv (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    (y : EuclideanSpace ℝ (Fin N)) :
    weightedSqNorm P (P⁻¹.toEuclideanLin y) = weightedSqNorm P⁻¹ y := by
  have hsymm : P⁻¹.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hP.posSemidef.inv.isHermitian
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin y = y := by ext i; simp
  rw [weightedSqNorm_def, ← LinearMap.comp_apply, ← toEuclideanLin_mul',
    mul_nonsing_inv P hP.det_pos.ne'.isUnit, h1, hsymm y y, weightedSqNorm_def]

/-- Weighted Cauchy--Schwarz inequality $|\langle x, y \rangle| \le \|x\|_P \|y\|_{P^{-1}}$. -/
theorem abs_inner_le_weightedNorm_mul_inv (P : Matrix (Fin N) (Fin N) ℝ) (hP : P.PosDef)
    (x y : EuclideanSpace ℝ (Fin N)) : |⟪x, y⟫_ℝ| ≤ weightedNorm P x * weightedNorm P⁻¹ y := by
  let M : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt P * P⁻¹
  have hMt : Mᵀ = P⁻¹ * CFC.sqrt P := by
    simp only [M, Matrix.transpose_mul]
    rw [show (P⁻¹)ᵀ = P⁻¹ from hP.posSemidef.inv.isHermitian.eq,
      show (CFC.sqrt P)ᵀ = CFC.sqrt P from (cfcSqrt_isHermitian P).eq]
  have hMtM : Mᵀ * M = P⁻¹ := by
    calc Mᵀ * M = P⁻¹ * (CFC.sqrt P * CFC.sqrt P) * P⁻¹ := by simp only [M, hMt, Matrix.mul_assoc]
      _ = P⁻¹ * P * P⁻¹ := by rw [cfcSqrt_mul_self P hP.posSemidef]
      _ = P⁻¹ := by rw [nonsing_inv_mul P hP.det_pos.ne'.isUnit, Matrix.one_mul]
  have hnorm_y : ‖M.toEuclideanLin y‖ = weightedNorm P⁻¹ y := by
    have hadj : M.toEuclideanLin.adjoint = Mᵀ.toEuclideanLin := by
      simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
    have hsymmPinv : P⁻¹.toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.mpr hP.posSemidef.inv.isHermitian
    have hsq : ‖M.toEuclideanLin y‖ ^ 2 = weightedSqNorm P⁻¹ y := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, hadj,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul', hMtM, hsymmPinv y y, weightedSqNorm_def]
    rw [weightedNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hinner : ⟪x, y⟫_ℝ = ⟪(CFC.sqrt P).toEuclideanLin x, M.toEuclideanLin y⟫_ℝ := by
    have hsymm : (CFC.sqrt P).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.mpr (cfcSqrt_isHermitian P)
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin y = y := by ext i; simp
    symm; rw [hsymm x (M.toEuclideanLin y), ← LinearMap.comp_apply, ← toEuclideanLin_mul',
      ← Matrix.mul_assoc, cfcSqrt_mul_self P hP.posSemidef,
      mul_nonsing_inv P hP.det_pos.ne'.isUnit, h1]
  rw [hinner, weightedNorm_eq_norm_cfcSqrt P hP.posSemidef x, ← hnorm_y]
  exact abs_real_inner_le_norm _ _

end WeightedNorms

section TraceFrobenius

/-- Frobenius norm squared identity $\mathrm{tr}(A^\top A) = \sum_{i,j} A_{i,j}^2$. -/
theorem trace_transpose_mul_self_eq_sum {p k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin p, ∑ j : Fin k, A i j ^ 2 := by
  rw [Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag, Matrix.mul_apply, sq]

/-- Nonnegativity of $\mathrm{tr}(A^\top A)$ for any real matrix $A$. -/
theorem trace_transpose_mul_self_nonneg {p k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) :
    0 ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_self_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace-Frobenius factorization
$\mathrm{tr}(Q K S K^\top) = \mathrm{tr}((Q^{1/2} K S^{1/2})^\top (Q^{1/2} K S^{1/2}))$. -/
theorem trace_mul_transpose_mul_eq_trace_cfcSqrt {p k : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef) (K : Matrix (Fin p) (Fin k) ℝ) :
    (Q * K * S * Kᵀ).trace =
      ((CFC.sqrt Q * K * CFC.sqrt S)ᵀ * (CFC.sqrt Q * K * CFC.sqrt S)).trace := by
  have hQt : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by simpa using (cfcSqrt_isHermitian Q).eq
  have hSt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by simpa using (cfcSqrt_isHermitian S).eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hSt, hQt]
  calc (Q * K * S * Kᵀ).trace
      = (Kᵀ * (Q * K * S)).trace := Matrix.trace_mul_comm (Q * K * S) Kᵀ
    _ = (Kᵀ * ((CFC.sqrt Q * CFC.sqrt Q) * K * (CFC.sqrt S * CFC.sqrt S))).trace := by
        rw [cfcSqrt_mul_self Q hQ, cfcSqrt_mul_self S hS]
    _ = ((Kᵀ * CFC.sqrt Q * CFC.sqrt Q * K * CFC.sqrt S) * CFC.sqrt S).trace := by
        simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt S * (Kᵀ * CFC.sqrt Q * CFC.sqrt Q * K * CFC.sqrt S)).trace :=
        Matrix.trace_mul_comm _ (CFC.sqrt S)
    _ = ((CFC.sqrt S * (Kᵀ * CFC.sqrt Q)) * (CFC.sqrt Q * K * CFC.sqrt S)).trace := by
        simp only [Matrix.mul_assoc]

/-- Nonnegativity of $\mathrm{tr}(Q K S K^\top)$ for $Q \succeq 0$ and $S \succeq 0$. -/
theorem trace_mul_transpose_mul_nonneg {p k : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef) (K : Matrix (Fin p) (Fin k) ℝ) :
    0 ≤ (Q * K * S * Kᵀ).trace := by
  rw [trace_mul_transpose_mul_eq_trace_cfcSqrt Q hQ S hS K]
  exact trace_transpose_mul_self_nonneg _

private def matrixToEuclidean {p k : ℕ} :
    Matrix (Fin p) (Fin k) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin k) where
  toFun A := WithLp.toLp 2 (fun ij : Fin p × Fin k ↦ A ij.1 ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_sq_matrixToEuclidean {p k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) :
    ‖matrixToEuclidean A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, trace_transpose_mul_self_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ‖matrixToEuclidean A (i, j)‖ = |A i j| from Real.norm_eq_abs _, sq_abs]

private def leftRightMulLinear {p k : ℕ}
    (L : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin p) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin k) ℝ where
  toFun K := L * K * R
  map_add' K₁ K₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c K := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Convexity of $K \mapsto \mathrm{tr}(Q K S K^\top)$ for $Q \succeq 0$ and $S \succeq 0$. -/
theorem convexOn_trace_mul_transpose_mul {p k : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef) :
    ConvexOn ℝ Set.univ (fun K : Matrix (Fin p) (Fin k) ℝ ↦ (Q * K * S * Kᵀ).trace) := by
  let T := matrixToEuclidean.comp (leftRightMulLinear (CFC.sqrt Q) (CFC.sqrt S))
  have hEq : (fun K : Matrix (Fin p) (Fin k) ℝ ↦ (Q * K * S * Kᵀ).trace) =
      (fun u : EuclideanSpace ℝ (Fin p × Fin k) ↦ ‖u‖ ^ 2) ∘ T := by
    ext K; simp only [Function.comp_apply, T, LinearMap.comp_apply, leftRightMulLinear,
      LinearMap.coe_mk, AddHom.coe_mk, norm_sq_matrixToEuclidean]
    exact trace_mul_transpose_mul_eq_trace_cfcSqrt Q hQ S hS K
  rw [hEq]; exact convexOn_univ_norm_sq.comp_linearMap T

/-- Convexity of $K \mapsto \mathrm{tr}(Q (M K + C) S (M K + C)^\top)$ for
$Q \succeq 0$ and $S \succeq 0$. -/
theorem convexOn_trace_affine_mul_transpose_mul {p r k : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef)
    (M : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) :
    ConvexOn ℝ Set.univ
      (fun K : Matrix (Fin r) (Fin k) ℝ ↦ (Q * (M * K + C) * S * (M * K + C)ᵀ).trace) := by
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : M * (a • K₁ + b • K₂) + C = a • (M * K₁ + C) + b • (M * K₂ + C) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add]
    conv_lhs => rw [show C = a • C + b • C by rw [← add_smul, hab, one_smul]]
    abel
  change (Q * (M * (a • K₁ + b • K₂) + C) * S * (M * (a • K₁ + b • K₂) + C)ᵀ).trace ≤
    a * (Q * (M * K₁ + C) * S * (M * K₁ + C)ᵀ).trace +
      b * (Q * (M * K₂ + C) * S * (M * K₂ + C)ᵀ).trace
  rw [hcomb]; exact (convexOn_trace_mul_transpose_mul Q hQ S hS).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Convexity of $K \mapsto \mathrm{tr}(Q (M K + I) S (M K + I)^\top)$ for
$Q \succeq 0$ and $S \succeq 0$. -/
theorem convexOn_trace_mul_add_one_transpose_mul {p k : ℕ}
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef) (M : Matrix (Fin p) (Fin k) ℝ) :
    ConvexOn ℝ Set.univ
      (fun K : Matrix (Fin k) (Fin p) ℝ ↦ (Q * (M * K + 1) * S * (M * K + 1)ᵀ).trace) :=
  convexOn_trace_affine_mul_transpose_mul Q hQ S hS M 1

end TraceFrobenius

/-! ### 2. Discrete-Time Stochastic LTI State-Space Systems -/

section StochasticStateSpaceSection

/-- Discrete-time stochastic LTI state-space model
$x_{t+1} = A x_t + B u_t + \xi_t$, $y_t = C x_t + D u_t + \eta_t$ with noise covariances
$\Sigma^\xi \succeq 0$ and $\Sigma^\eta \succeq 0$. -/
@[ext]
structure StochasticStateSpace (n m p : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input-to-state matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State-to-output matrix $C \in \mathbb{R}^{p \times n}$. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Direct feedthrough matrix $D \in \mathbb{R}^{p \times m}$. -/
  D : Matrix (Fin p) (Fin m) ℝ
  /-- Process noise covariance matrix $\Sigma^\xi \in \mathbb{R}^{n \times n}$. -/
  SigmaXi : Matrix (Fin n) (Fin n) ℝ
  /-- Measurement noise covariance matrix $\Sigma^\eta \in \mathbb{R}^{p \times p}$. -/
  SigmaEta : Matrix (Fin p) (Fin p) ℝ
  sigmaXi_posSemidef : SigmaXi.PosSemidef
  sigmaEta_posSemidef : SigmaEta.PosSemidef

/-- Extensionality characterization for `StochasticStateSpace`. -/
lemma stochasticStateSpace_ext_iff {n m p : ℕ} (s₁ s₂ : StochasticStateSpace n m p) :
    s₁ = s₂ ↔ s₁.A = s₂.A ∧ s₁.B = s₂.B ∧ s₁.C = s₂.C ∧ s₁.D = s₂.D ∧
      s₁.SigmaXi = s₂.SigmaXi ∧ s₁.SigmaEta = s₂.SigmaEta := StochasticStateSpace.ext_iff

/-- State trajectory $x_t$ of `sys` starting from $x_0$ under input $u$ and process noise $\xi$. -/
def stateSeq {n m p : ℕ} (sys : StochasticStateSpace n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => sys.A *ᵥ stateSeq sys x₀ u ξ t + sys.B *ᵥ u t + ξ t

/-- Structural recursion characterization of `stateSeq`. -/
theorem stateSeq_def {n m p : ℕ} (sys : StochasticStateSpace n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) :
    stateSeq sys x₀ u ξ = Nat.rec x₀ (fun t xt ↦ sys.A *ᵥ xt + sys.B *ᵥ u t + ξ t) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [stateSeq, ih]

/-- Initial state value $x_0$ of `stateSeq`. -/
@[simp, grind =] lemma stateSeq_zero {n m p : ℕ} (sys : StochasticStateSpace n m p)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) :
    stateSeq sys x₀ u ξ 0 = x₀ := rfl

/-- One-step state transition $x_{t+1} = A x_t + B u_t + \xi_t$ of `stateSeq`. -/
@[simp, grind =] lemma stateSeq_succ {n m p : ℕ} (sys : StochasticStateSpace n m p)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (t : ℕ) :
    stateSeq sys x₀ u ξ (t + 1) = sys.A *ᵥ stateSeq sys x₀ u ξ t + sys.B *ᵥ u t + ξ t := rfl

/-- Closed-form expansion $x_t = A^t x_0 + \sum_{j=0}^{t-1} A^{t - 1 - j} (B u_j + \xi_j)$. -/
theorem stateSeq_eq_pow_add_sum {n m p : ℕ} (sys : StochasticStateSpace n m p)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (t : ℕ) :
    stateSeq sys x₀ u ξ t = sys.A ^ t *ᵥ x₀ +
      ∑ j : Fin t, sys.A ^ (t - 1 - j.1) *ᵥ (sys.B *ᵥ u j.1 + ξ j.1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [stateSeq_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ', Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mulVec]
    have hsum : sys.A *ᵥ ∑ j : Fin t, sys.A ^ (t - 1 - j.1) *ᵥ (sys.B *ᵥ u j.1 + ξ j.1) =
        ∑ j : Fin t, sys.A ^ (t - j.1) *ᵥ (sys.B *ᵥ u j.1 + ξ j.1) := by
      rw [mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 < t := j.2
      rw [mulVec_mulVec, ← pow_succ', show t - j.1 = t - 1 - j.1 + 1 by omega]
    rw [hsum]; abel

/-- Output trajectory $y_t = C x_t + D u_t + \eta_t$ of `sys`. -/
def outputSeq {n m p : ℕ} (sys : StochasticStateSpace n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (η : ℕ → Fin p → ℝ) (t : ℕ) : Fin p → ℝ :=
  sys.C *ᵥ stateSeq sys x₀ u ξ t + sys.D *ᵥ u t + η t

/-- Definitional unfolding of `outputSeq`. -/
theorem outputSeq_def {n m p : ℕ} (sys : StochasticStateSpace n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (η : ℕ → Fin p → ℝ) (t : ℕ) :
    outputSeq sys x₀ u ξ η t = sys.C *ᵥ stateSeq sys x₀ u ξ t + sys.D *ᵥ u t + η t := rfl

/-- Pointwise evaluation of `outputSeq`. -/
@[simp, grind =] lemma outputSeq_apply {n m p : ℕ} (sys : StochasticStateSpace n m p)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (η : ℕ → Fin p → ℝ)
    (t : ℕ) (i : Fin p) :
    outputSeq sys x₀ u ξ η t i = (sys.C *ᵥ stateSeq sys x₀ u ξ t + sys.D *ᵥ u t + η t) i := rfl

/-- Extended observability matrix $\mathcal{O}_L \in \mathbb{R}^{(L p) \times n}$. -/
def extObservabilityMatrix {n p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin L × Fin p) (Fin n) ℝ :=
  Matrix.of fun (t, i) j ↦ (C * A ^ t.1) i j

/-- Definitional unfolding of `extObservabilityMatrix`. -/
theorem extObservabilityMatrix_def {n p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    extObservabilityMatrix L A C = Matrix.of fun (t, i) j ↦ (C * A ^ t.1) i j := rfl

/-- Entrywise evaluation of `extObservabilityMatrix`. -/
@[simp, grind =] lemma extObservabilityMatrix_apply {n p : ℕ} (L : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (t : Fin L) (i : Fin p) (j : Fin n) :
    extObservabilityMatrix L A C (t, i) j = (C * A ^ t.1) i j := rfl

/-- Lower-triangular block-Toeplitz input matrix $\mathcal{T}_L^{\mathrm{u}}$. -/
def blockToeplitzInput {n m p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin L × Fin p) (Fin L × Fin m) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if t = s then D i j else if s.1 < t.1 then (C * A ^ (t.1 - s.1 - 1) * B) i j else 0

/-- Definitional unfolding of `blockToeplitzInput`. -/
theorem blockToeplitzInput_def {n m p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    blockToeplitzInput L A B C D = Matrix.of fun (t, i) (s, j) ↦
      if t = s then D i j else if s.1 < t.1 then (C * A ^ (t.1 - s.1 - 1) * B) i j else 0 := rfl

/-- Entrywise evaluation of `blockToeplitzInput`. -/
@[simp, grind =] lemma blockToeplitzInput_apply {n m p : ℕ} (L : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (t s : Fin L) (i : Fin p) (j : Fin m) :
    blockToeplitzInput L A B C D (t, i) (s, j) =
      if t = s then D i j else if s.1 < t.1 then (C * A ^ (t.1 - s.1 - 1) * B) i j else 0 := rfl

/-- Strictly lower-triangular blocks ($s < t$) of `blockToeplitzInput`. -/
lemma blockToeplitzInput_apply_of_lt {n m p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) {t s : Fin L} (hst : s.1 < t.1) (i : Fin p) (j : Fin m) :
    blockToeplitzInput L A B C D (t, i) (s, j) = (C * A ^ (t.1 - s.1 - 1) * B) i j := by
  have hne : t ≠ s := fun h ↦ by omega
  simp [hne, hst]

/-- Strictly upper-triangular blocks ($t < s$) of `blockToeplitzInput` vanish. -/
lemma blockToeplitzInput_apply_of_gt {n m p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) {t s : Fin L} (hts : t.1 < s.1) (i : Fin p) (j : Fin m) :
    blockToeplitzInput L A B C D (t, i) (s, j) = 0 := by
  have hne : t ≠ s := fun h ↦ by omega
  have hnlt : ¬ s.1 < t.1 := by omega
  simp [hne, hnlt]

/-- Lower-triangular block-Toeplitz process-noise matrix $\mathcal{T}_L^\xi$. -/
def blockToeplitzNoise {n p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin L × Fin p) (Fin L × Fin n) ℝ :=
  blockToeplitzInput L A 1 C 0

/-- Definitional unfolding of `blockToeplitzNoise`. -/
theorem blockToeplitzNoise_def {n p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    blockToeplitzNoise L A C = blockToeplitzInput L A 1 C 0 := rfl

/-- Entrywise evaluation of `blockToeplitzNoise`. -/
@[simp, grind =] lemma blockToeplitzNoise_apply {n p : ℕ} (L : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (t s : Fin L) (i : Fin p) (j : Fin n) :
    blockToeplitzNoise L A C (t, i) (s, j) =
      if s.1 < t.1 then (C * A ^ (t.1 - s.1 - 1)) i j else 0 := by
  rw [blockToeplitzNoise_def, blockToeplitzInput_apply]
  split_ifs with h1 h2
  · subst h1; exact False.elim (lt_irrefl _ h2)
  · simp
  · simp
  · rfl

/-- Stacked length-$L$ vector representation of a time-indexed sequence. -/
def stackSeq {q : ℕ} (L : ℕ) (z : ℕ → Fin q → ℝ) : (Fin L × Fin q) → ℝ :=
  fun ti ↦ z ti.1.1 ti.2

/-- Definitional unfolding of `stackSeq`. -/
theorem stackSeq_def {q : ℕ} (L : ℕ) (z : ℕ → Fin q → ℝ) :
    stackSeq L z = fun ti ↦ z ti.1.1 ti.2 := rfl

/-- Entrywise evaluation of `stackSeq`. -/
@[simp, grind =] lemma stackSeq_apply {q : ℕ} (L : ℕ) (z : ℕ → Fin q → ℝ)
    (t : Fin L) (i : Fin q) : stackSeq L z (t, i) = z t.1 i := rfl

private lemma blockToeplitzInput_mulVec_stackSeq {n m p : ℕ} (L : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (z : ℕ → Fin m → ℝ) (t : Fin L) (i : Fin p) :
    (blockToeplitzInput L A B C D *ᵥ stackSeq L z) (t, i) =
      (D *ᵥ z t.1) i + ∑ j : Fin t.1, ((C * A ^ (t.1 - 1 - j.1) * B) *ᵥ z j.1) i := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ s : Fin L, (∑ k : Fin m,
      blockToeplitzInput L A B C D (t, i) (s, k) * stackSeq L z (s, k)) =
      (if s = t then ∑ k : Fin m, D i k * z s.1 k else 0) +
        (if s.1 < t.1 then ∑ k : Fin m, (C * A ^ (t.1 - s.1 - 1) * B) i k * z s.1 k else 0) := by
    intro s; by_cases hst : s = t
    · subst hst; simp
    · have hne : t ≠ s := Ne.symm hst
      by_cases hlt : s.1 < t.1 <;> simp [hst, hne, hlt]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_filter]
  congr 1; refine Finset.sum_bij (fun s hs ↦ ⟨s.1, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun _ _ ↦ by simp only [mulVec, dotProduct, Nat.sub_right_comm])

/-- Finite-horizon affine output trajectory representation
$y = \mathcal{O}_L x_0 + \mathcal{T}_L^{\mathrm{u}} u + \mathcal{T}_L^\xi \xi + \eta$. -/
theorem outputSeq_eq_observability_add_toeplitz {n m p : ℕ}
    (sys : StochasticStateSpace n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (ξ : ℕ → Fin n → ℝ) (η : ℕ → Fin p → ℝ) (L : ℕ) :
    stackSeq L (outputSeq sys x₀ u ξ η) =
      extObservabilityMatrix L sys.A sys.C *ᵥ x₀ +
        blockToeplitzInput L sys.A sys.B sys.C sys.D *ᵥ stackSeq L u +
        blockToeplitzNoise L sys.A sys.C *ᵥ stackSeq L ξ + stackSeq L η := by
  ext ⟨t, i⟩
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, stackSeq_apply, outputSeq_apply,
    stateSeq_eq_pow_add_sum sys x₀ u ξ t.1, Pi.add_apply, Pi.add_apply, mulVec_add, Pi.add_apply,
    mulVec_mulVec, blockToeplitzInput_mulVec_stackSeq, blockToeplitzNoise_def,
    blockToeplitzInput_mulVec_stackSeq, stackSeq_apply]
  have hobs : (extObservabilityMatrix L sys.A sys.C *ᵥ x₀) (t, i) =
      ((sys.C * sys.A ^ t.1) *ᵥ x₀) i := by simp [mulVec, dotProduct]
  have hsum : (sys.C *ᵥ ∑ j : Fin t.1,
      sys.A ^ (t.1 - 1 - j.1) *ᵥ (sys.B *ᵥ u j.1 + ξ j.1)) i =
      (∑ j : Fin t.1, ((sys.C * sys.A ^ (t.1 - 1 - j.1) * sys.B) *ᵥ u j.1) i) +
        ∑ j : Fin t.1, ((sys.C * sys.A ^ (t.1 - 1 - j.1) * (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          ξ j.1) i := by
    rw [mulVec_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_one, Pi.add_apply]
  rw [hobs, hsum]; simp only [zero_mulVec, Pi.zero_apply, zero_add]; ring

end StochasticStateSpaceSection

end Papers.arxiv_2607_15949
