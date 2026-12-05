module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.Sylvester

/-!
# AdaGrad Variants, Preconditioner Bounds, and Logarithmic Step-Size Thresholds

Core algorithmic definitions and matrix-analytic / scalar estimation tools for AdaGrad sequential
convergence under standard Lean axioms:

- Global minimizer set `argMinSet` on `EuclideanSpace ℝ (Fin n)`.
- The unified AdaGrad algorithm template (`AdaGradVariant`: `adaNorm`, `adaDiag`, `adaFull`),
  per-step gradient outer-product / diagonal / scalar-identity summands `adaGradGradMatrix`,
  cumulative squared-gradient norm `gradNormSqSum`, mutual recurrence `adaGradIter`,
  `adaGradAccumulator`, and `adaGradPrecond`, closed-form specializations for `adaNorm` and
  `adaDiag`, and Hermitian / positive-definite / operator-norm / quadratic-form bounds.
- Operator Lipschitz bound for the matrix square root `CFC.sqrt` on positive-definite matrices
  bounded below by `m • 1` (`norm_cfcSqrt_sub_le_div_two_sqrt_of_posSemidef` and
  `norm_cfcSqrt_sub_le_div_two_sqrt`).
- Logarithmic exponential dominance (`exp_mul_ge_mul_add`) and the explicit learning-rate
  thresholds `etaStarAdaDiag` and `etaStarAdaFull` together with their `log 2` upper bounds and
  interval-separation inequalities `(10 * s₁ + 2 * L₀ ^ 2 / L₁ ^ 2 < s₂)`.

## Main declarations

- **Minimizer set**: `argMinSet`, `argMinSet_def`, `mem_argMinSet_iff`.
- **AdaGrad template**: `AdaGradVariant`, `adaGradGradMatrix`,
  `adaGradGradMatrix_adaDiag_eq_diagonal_vecMulVec_diag`, `gradNormSqSum`, `adaGradIter`,
  `adaGradAccumulator`, `adaGradPrecond`, `adaGradIter_zero`, `adaGradIter_succ`,
  `adaGradAccumulator_eq`, `adaGradPrecond_eq`, `adaGradPrecond_eq_sqrt_inv`.
- **Accumulator & preconditioner bounds**: `isHermitian_adaGradAccumulator`,
  `posDef_adaGradAccumulator`, `posSemidef_adaGradAccumulator_sub_smul_one`,
  `posSemidef_adaGradAccumulator_succ_sub`, `norm_adaGradAccumulator_le`,
  `isHermitian_adaGradPrecond`, `posDef_adaGradPrecond`, `sqrt_mul_adaGradPrecond`,
  `adaGradPrecond_mul_sqrt`, `adaGradPrecond_mul_self`, `norm_adaGradPrecond_le`,
  `le_inner_adaGradPrecond_self`, `adaGradAccumulator_adaNorm`, `adaGradPrecond_adaNorm`,
  `adaGradAccumulator_adaDiag`, `adaGradPrecond_adaDiag`.
- **Matrix square-root Lipschitz property**: `norm_cfcSqrt_sub_le_div_two_sqrt_of_posSemidef`,
  `norm_cfcSqrt_sub_le_div_two_sqrt`.
- **Logarithmic estimation & step-size thresholds**: `exp_mul_ge_mul_add`, `adaGradSMin`,
  `adaGradBarrierS1`, `adaGradBarrierS2AdaDiag`, `adaGradBarrierS2AdaFull`, `etaStarAdaDiag`,
  `etaStarAdaFull`, `etaStarAdaDiag_pos`, `etaStarAdaFull_pos`, `etaStarAdaDiag_le_log_two_div`,
  `etaStarAdaFull_le_log_two_div`, `ten_mul_s1_add_lt_s2_adaDiag`, `ten_mul_s1_add_lt_s2_adaFull`.

## Source correspondence

Anchored to `adagrad_sequence_convergence.tex` and
`appendix.tex` (`arXiv:2608.00482v1`):
- `\label{alg:adagradtemplate}`, `\label{step:AdaFull}`: `AdaGradVariant`, `adaGradGradMatrix`,
  `adaGradAccumulator`, `adaGradPrecond`, `adaGradIter`, `gradNormSqSum`.
- `\label{eq:upper-bound-G-k}`, `\label{eq:estimate-LHS}`: `norm_adaGradAccumulator_le`,
  `le_inner_adaGradPrecond_self`.
- `\label{lem:sqrt-lip}`, `\label{eq:sqrt-lip}`: `norm_cfcSqrt_sub_le_div_two_sqrt`,
  `norm_cfcSqrt_sub_le_div_two_sqrt_of_posSemidef`.
- `\label{eq:s1-s2-construction}`, `\label{lemma:technical-estimation}`:
  `exp_mul_ge_mul_add`, `adaGradSMin`, `adaGradBarrierS1`, `adaGradBarrierS2AdaDiag`,
  `adaGradBarrierS2AdaFull`, `etaStarAdaDiag`, `etaStarAdaFull`, `ten_mul_s1_add_lt_s2_adaDiag`,
  `ten_mul_s1_add_lt_s2_adaFull`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2608_00482

/-! ### Global minimizer set -/

/-- The set of global minimizers of `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def argMinSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `argMinSet`. -/
theorem argMinSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    argMinSet f = {x | IsMinOn f Set.univ x} := by
  rfl

@[simp, grind =]
theorem mem_argMinSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ argMinSet f ↔ ∀ y : EuclideanSpace ℝ (Fin n), f x ≤ f y := by
  simp [argMinSet, IsMinOn, IsMinFilter]

/-! ### Auxiliary matrix facts for positive-definite square roots and diagonal CFC -/

private theorem vecMulVec_self_isHermitian {n : ℕ} (g : Fin n → ℝ) :
    (Matrix.vecMulVec g g).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private theorem vecMulVec_self_posSemidef {n : ℕ} (g : Fin n → ℝ) :
    (Matrix.vecMulVec g g).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecMulVec_self_isHermitian g, fun x ↦ ?_⟩
  have hdot : star x ⬝ᵥ Matrix.vecMulVec g g *ᵥ x = (x ⬝ᵥ g) ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  positivity

private theorem norm_vecMulVec_self_le {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec g.ofLp g.ofLp‖ ≤ ‖g‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖g‖) fun x ↦ ?_
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec g.ofLp g.ofLp) x =
      ⟪g, x⟫_ℝ • g := by
    ext i
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.vecMulVec_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul, norm_smul, Real.norm_eq_abs]
  calc |⟪g, x⟫_ℝ| * ‖g‖
      ≤ (‖g‖ * ‖x‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g x) (norm_nonneg g)
    _ = ‖g‖ ^ 2 * ‖x‖ := by ring

private theorem smul_one_eq_diagonal {n : ℕ} (c : ℝ) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [smul_one_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro _
  exact hc

private theorem cfcSqrt_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have hpsd_d : (Matrix.diagonal d).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 hd
  have hpsd_s : (Matrix.diagonal (fun i ↦ Real.sqrt (d i))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 (fun i ↦ Real.sqrt_nonneg (d i))
  rw [CFC.sqrt_eq_iff _ _ hpsd_d.nonneg hpsd_s.nonneg, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hd i)]
  · simp [hij]

private theorem cfcSqrt_smul_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [smul_one_eq_diagonal c, smul_one_eq_diagonal (Real.sqrt c),
    cfcSqrt_diagonal (fun _ ↦ hc)]

private theorem posDef_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hsp : IsStrictlyPositive A := hA.isStrictlyPositive
  have hunit : IsUnit (CFC.sqrt A) := hsp.isUnit_cfcSqrt
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr hunit

private theorem le_re_inner_toEuclideanCLM_of_posSemidef_sub_smul_one {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} {α : ℝ}
    (hM : (M - (α : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    α * ‖x‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := 𝕜) M x, x⟫_𝕜 := by
  have hdot := hM.re_dotProduct_nonneg x.ofLp
  have hinner : star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := 𝕜) M x⟫_𝕜 := by
    simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply, dotProduct,
      Pi.star_apply, RCLike.star_def, mul_comm]
  have hre_symm : RCLike.re ⟪x, Matrix.toEuclideanCLM (𝕜 := 𝕜) M x⟫_𝕜 =
      RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := 𝕜) M x, x⟫_𝕜 :=
    inner_re_symm x (Matrix.toEuclideanCLM (𝕜 := 𝕜) M x)
  have hsub : star x.ofLp ⬝ᵥ ((M - (α : 𝕜) • (1 : Matrix ι ι 𝕜)) *ᵥ x.ofLp) =
      star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) - (α : 𝕜) * (star x.ofLp ⬝ᵥ x.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
      smul_eq_mul]
  have hxx : RCLike.re ((α : 𝕜) * (star x.ofLp ⬝ᵥ x.ofLp)) = α * ‖x‖ ^ 2 := by
    have hnorm : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      have h1 : star x.ofLp ⬝ᵥ x.ofLp = ⟪x, x⟫_𝕜 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply,
          RCLike.star_def, mul_comm]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hnorm, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [hsub, map_sub, hinner, hre_symm, hxx] at hdot
  linarith

private theorem posSemidef_cfcSqrt_sub_smul_one {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι 𝕜} {m : ℝ} (hm : 0 ≤ m)
    (hM : (M - (m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef) :
    (CFC.sqrt M - (Real.sqrt m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
  have hm_psd : ((m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    have hdiag : (m : 𝕜) • (1 : Matrix ι ι 𝕜) = Matrix.diagonal (fun _ : ι ↦ (m : 𝕜)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro _
    exact RCLike.ofReal_nonneg.2 hm
  have hM_psd : M.PosSemidef := by
    simpa only [add_sub_cancel] using hm_psd.add hM
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hspec : CFC.sqrt M = hM_herm.cfc (fun t ↦ Real.sqrt (max t 0)) := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ M, hM_herm.cfc_eq]
    congr 1
    ext t
    rw [Real.coe_sqrt, Real.coe_toNNReal']
  have hone : (Real.sqrt m : 𝕜) • (1 : Matrix ι ι 𝕜) =
      Unitary.conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) hM_herm.eigenvectorUnitary
        (Matrix.diagonal (fun _ : ι ↦ (Real.sqrt m : 𝕜))) := by
    have hd : Matrix.diagonal (fun _ : ι ↦ (Real.sqrt m : 𝕜)) =
        (Real.sqrt m : 𝕜) • (1 : Matrix ι ι 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, map_smul, map_one]
  rw [hspec, Matrix.IsHermitian.cfc, hone, ← map_sub, Unitary.conjStarAlgAut_apply]
  have hunit : IsUnit (hM_herm.eigenvectorUnitary : Matrix ι ι 𝕜) :=
    Unitary.isUnit_coe
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hunit]
  have hdiag_sub :
      Matrix.diagonal (RCLike.ofReal ∘ (fun t ↦ Real.sqrt (max t 0)) ∘ hM_herm.eigenvalues) -
        Matrix.diagonal (fun _ : ι ↦ (Real.sqrt m : 𝕜)) =
      Matrix.diagonal (fun i ↦
        ((Real.sqrt (max (hM_herm.eigenvalues i) 0) - Real.sqrt m : ℝ) : 𝕜)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag_sub, Matrix.posSemidef_diagonal_iff]
  intro i
  rw [RCLike.ofReal_nonneg, sub_nonneg]
  refine Real.sqrt_le_sqrt ?_
  let v := hM_herm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
  have hMv : Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M v = (hM_herm.eigenvalues i : 𝕜) • v := by
    apply PiLp.ext
    intro j
    have hmul := congr_fun (hM_herm.mulVec_eigenvectorBasis i) j
    change (M *ᵥ v.ofLp) j = ((hM_herm.eigenvalues i : 𝕜) • v.ofLp) j
    rw [hmul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hcoer := le_re_inner_toEuclideanCLM_of_posSemidef_sub_smul_one hM v
  rw [hv_norm, one_pow, mul_one, hMv, inner_smul_left, RCLike.conj_ofReal,
    inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, mul_one,
    RCLike.ofReal_re] at hcoer
  exact hcoer.trans (le_max_left _ _)

/-! ### Operator Lipschitz property of the matrix square root -/

/-- **Operator Lipschitz bound for `CFC.sqrt` on matrices bounded below by `m • 1`.**
For any matrices `A, B : Matrix ι ι 𝕜` satisfying `A ≥ m • 1` and `B ≥ m • 1` with `m > 0`,
`‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * √m)) * ‖A - B‖` in `L2` operator norm. -/
theorem norm_cfcSqrt_sub_le_div_two_sqrt_of_posSemidef {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι 𝕜} {m : ℝ} (hm : 0 < m)
    (hAm : (A - (m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef)
    (hBm : (B - (m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * Real.sqrt m)) * ‖A - B‖ := by
  have hm_psd : ((m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    have hdiag : (m : 𝕜) • (1 : Matrix ι ι 𝕜) = Matrix.diagonal (fun _ : ι ↦ (m : 𝕜)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro _
    exact RCLike.ofReal_nonneg.2 hm.le
  have hA0 : 0 ≤ A := (by simpa only [add_sub_cancel] using hm_psd.add hAm : A.PosSemidef).nonneg
  have hB0 : 0 ≤ B := (by simpa only [add_sub_cancel] using hm_psd.add hBm : B.PosSemidef).nonneg
  let SA := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (CFC.sqrt A)
  let SB := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (CFC.sqrt B)
  have hSA_psd := posSemidef_cfcSqrt_sub_smul_one hm.le hAm
  have hSB_psd := posSemidef_cfcSqrt_sub_smul_one hm.le hBm
  have hSA_coer : ∀ x, Real.sqrt m * ‖x‖ ^ 2 ≤ RCLike.re ⟪SA x, x⟫_𝕜 :=
    le_re_inner_toEuclideanCLM_of_posSemidef_sub_smul_one hSA_psd
  have hSB_coer : ∀ y, Real.sqrt m * ‖y‖ ^ 2 ≤ RCLike.re ⟪SB y, y⟫_𝕜 :=
    le_re_inner_toEuclideanCLM_of_posSemidef_sub_smul_one hSB_psd
  have hSylv : SA ∘L (SA - SB) + (SA - SB) ∘L SB =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A - B) := by
    have hmul : CFC.sqrt A * (CFC.sqrt A - CFC.sqrt B) +
        (CFC.sqrt A - CFC.sqrt B) * CFC.sqrt B = A - B := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel,
        CFC.sqrt_mul_sqrt_self A hA0, CFC.sqrt_mul_sqrt_self B hB0]
    calc SA ∘L (SA - SB) + (SA - SB) ∘L SB
        = SA * (SA - SB) + (SA - SB) * SB := rfl
      _ = Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)
            (CFC.sqrt A * (CFC.sqrt A - CFC.sqrt B) +
              (CFC.sqrt A - CFC.sqrt B) * CFC.sqrt B) := by
          simp [SA, SB, map_add, map_sub, map_mul]
      _ = Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A - B) := by rw [hmul]
  have hbound := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hSA_coer hSB_coer (SA - SB)
  rw [hSylv, Matrix.l2_opNorm_toEuclideanCLM] at hbound
  have hnormX : ‖SA - SB‖ = ‖CFC.sqrt A - CFC.sqrt B‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (CFC.sqrt A - CFC.sqrt B), map_sub]
  rw [hnormX] at hbound
  have h2m : 0 < 2 * Real.sqrt m := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2m]
  linarith

/-- **Operator Lipschitz property of `t ↦ t^{1/2}`** on ordered Hermitian matrices `A ≥ B ≥ m • 1`
with `m > 0`: `‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * √m)) * ‖A - B‖`. -/
theorem norm_cfcSqrt_sub_le_div_two_sqrt {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} {m : ℝ} (_hA : A.IsHermitian) (_hB : B.IsHermitian) (hm : 0 < m)
    (hBm : (B - (m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef) (hAB : (A - B).PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * Real.sqrt m)) * ‖A - B‖ := by
  have hAm : (A - (m : 𝕜) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    simpa only [sub_add_sub_cancel] using hAB.add hBm
  exact norm_cfcSqrt_sub_le_div_two_sqrt_of_posSemidef hm hAm hBm

/-! ### AdaGrad template and variants -/

/-- The three AdaGrad variants studied in the paper: scalar norm (`adaNorm`), diagonal (`adaDiag`),
and full-matrix (`adaFull`). -/
inductive AdaGradVariant where
  | adaNorm
  | adaDiag
  | adaFull
  deriving DecidableEq, Repr

/-- Per-iteration gradient matrix summand added to the AdaGrad accumulator `G_k` for gradient
vector `g : EuclideanSpace ℝ (Fin n)`. -/
def adaGradGradMatrix {n : ℕ} (variant : AdaGradVariant) (g : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  match variant with
  | .adaNorm => ‖g‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  | .adaDiag => Matrix.diagonal (fun i ↦ (g i) ^ 2)
  | .adaFull => Matrix.vecMulVec g.ofLp g.ofLp

@[simp]
theorem adaGradGradMatrix_adaNorm {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    adaGradGradMatrix .adaNorm g = ‖g‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp]
theorem adaGradGradMatrix_adaDiag {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    adaGradGradMatrix .adaDiag g = Matrix.diagonal (fun i ↦ (g i) ^ 2) := by
  rfl

@[simp]
theorem adaGradGradMatrix_adaFull {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    adaGradGradMatrix .adaFull g = Matrix.vecMulVec g.ofLp g.ofLp := by
  rfl

/-- The diagonal AdaGrad summand `Matrix.diagonal (fun i ↦ (g i) ^ 2)` equals
`Matrix.diagonal (Matrix.vecMulVec g.ofLp g.ofLp).diag`, i.e., `diag(g gᵀ)`. -/
theorem adaGradGradMatrix_adaDiag_eq_diagonal_vecMulVec_diag {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n)) :
    Matrix.diagonal (Matrix.vecMulVec g.ofLp g.ofLp).diag = adaGradGradMatrix .adaDiag g := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [sq]
  · simp [hij]

/-- Cumulative squared gradient norm `S_T = ∑_{s=0}^T ‖∇ f (x_s)‖²`. -/
def gradNormSqSum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (T + 1), ‖gradient f (x s)‖ ^ 2

theorem gradNormSqSum_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    gradNormSqSum f x T = ∑ s ∈ Finset.range (T + 1), ‖gradient f (x s)‖ ^ 2 := by
  rfl

@[simp]
theorem gradNormSqSum_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    gradNormSqSum f x 0 = ‖gradient f (x 0)‖ ^ 2 := by
  simp [gradNormSqSum]

theorem gradNormSqSum_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    gradNormSqSum f x (T + 1) = gradNormSqSum f x T + ‖gradient f (x (T + 1))‖ ^ 2 := by
  simp [gradNormSqSum, Finset.sum_range_succ]

theorem gradNormSqSum_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    0 ≤ gradNormSqSum f x T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem gradNormSqSum_mono {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Monotone (gradNormSqSum f x) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [gradNormSqSum_succ]
    linarith [sq_nonneg ‖gradient f (x (k + 1))‖]

/-- Bundled AdaGrad state `(x_k, G_{k-1})` used internally to define the trajectory cleanly by
primitive recursion on `ℕ`. -/
private def adaGradState {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (x₀, (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  | k + 1 =>
    let prev := adaGradState variant f δ η x₀ k
    let gk := gradient f prev.1
    let Gk := prev.2 + adaGradGradMatrix variant gk
    let Γk := (CFC.sqrt Gk)⁻¹
    (prev.1 - η • Γk.toEuclideanLin gk, Gk)

/-- The AdaGrad iterate sequence `x_k` generated from initial point `x₀` with damping `δ` and
learning rate `η`. -/
def adaGradIter {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (adaGradState variant f δ η x₀ k).1

/-- The AdaGrad cumulative matrix `G_k = δ² I + ∑_{s=0}^k adaGradGradMatrix variant (∇ f (x_s))`. -/
def adaGradAccumulator {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (adaGradState variant f δ η x₀ (k + 1)).2

/-- The AdaGrad preconditioning matrix `Γ_k = (G_k^{1/2})⁻¹`. -/
def adaGradPrecond {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt (adaGradAccumulator variant f δ η x₀ k))⁻¹

@[simp]
theorem adaGradIter_zero {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    adaGradIter variant f δ η x₀ 0 = x₀ := by
  rfl

theorem adaGradPrecond_eq {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond variant f δ η x₀ k =
      (CFC.sqrt (adaGradAccumulator variant f δ η x₀ k))⁻¹ := by
  rfl

@[simp]
theorem adaGradIter_succ {n : ℕ} (variant : AdaGradVariant) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradIter variant f δ η x₀ (k + 1) =
      adaGradIter variant f δ η x₀ k -
        η • (adaGradPrecond variant f δ η x₀ k).toEuclideanLin
          (gradient f (adaGradIter variant f δ η x₀ k)) := by
  rfl

@[simp]
theorem adaGradAccumulator_zero {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    adaGradAccumulator variant f δ η x₀ 0 =
      (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        adaGradGradMatrix variant (gradient f x₀) := by
  rfl

theorem adaGradAccumulator_succ {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradAccumulator variant f δ η x₀ (k + 1) =
      adaGradAccumulator variant f δ η x₀ k +
        adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ (k + 1))) := by
  rfl

/-- Explicit summation formula `G_k = δ² I + ∑_{s=0}^k M(g_s)` matching the AdaGrad template. -/
theorem adaGradAccumulator_eq {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradAccumulator variant f δ η x₀ k =
      (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ∑ s ∈ Finset.range (k + 1),
          adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adaGradAccumulator_succ, ih, Finset.sum_range_succ (n := k + 1), add_assoc]

/-! ### Structural properties of `adaGradGradMatrix`, `adaGradAccumulator`, and `adaGradPrecond` -/

/-- Positive-semidefiniteness of the per-step gradient matrix `M(g)` for all three AdaGrad
variants. -/
theorem posSemidef_adaGradGradMatrix {n : ℕ} (variant : AdaGradVariant)
    (g : EuclideanSpace ℝ (Fin n)) :
    (adaGradGradMatrix variant g).PosSemidef := by
  cases variant with
  | adaNorm =>
    rw [adaGradGradMatrix_adaNorm, smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ sq_nonneg ‖g‖
  | adaDiag =>
    rw [adaGradGradMatrix_adaDiag, Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ sq_nonneg (g i)
  | adaFull =>
    exact vecMulVec_self_posSemidef g.ofLp

/-- Symmetry (`Matrix.IsHermitian`) of the per-step gradient matrix `M(g)`. -/
theorem isHermitian_adaGradGradMatrix {n : ℕ} (variant : AdaGradVariant)
    (g : EuclideanSpace ℝ (Fin n)) :
    (adaGradGradMatrix variant g).IsHermitian :=
  (posSemidef_adaGradGradMatrix variant g).isHermitian

/-- Operator norm bound `‖M(g)‖ ≤ ‖g‖ ^ 2` for all three AdaGrad variants. -/
theorem norm_adaGradGradMatrix_le {n : ℕ} (variant : AdaGradVariant)
    (g : EuclideanSpace ℝ (Fin n)) :
    ‖adaGradGradMatrix variant g‖ ≤ ‖g‖ ^ 2 := by
  cases variant with
  | adaNorm =>
    rw [adaGradGradMatrix_adaNorm, smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg ‖g‖)).2 fun _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖g‖)]
  | adaDiag =>
    rw [adaGradGradMatrix_adaDiag, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg ‖g‖)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g i))]
    have hsum : ∑ j : Fin n, (g j) ^ 2 = ‖g‖ ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j))]
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)
  | adaFull =>
    exact norm_vecMulVec_self_le g

/-- Uniform Loewner lower bound `G_k - δ² I ≥ 0` on the AdaGrad accumulator. -/
theorem posSemidef_adaGradAccumulator_sub_smul_one {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradAccumulator variant f δ η x₀ k -
      (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [adaGradAccumulator_eq, add_sub_cancel_left]
  induction k with
  | zero =>
    simpa using posSemidef_adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ 0))
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (posSemidef_adaGradGradMatrix variant _)

/-- Positive-semidefiniteness of the AdaGrad accumulator `G_k`. -/
theorem posSemidef_adaGradAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradAccumulator variant f δ η x₀ k).PosSemidef := by
  have h1 : ((δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
    exact fun _ ↦ sq_nonneg δ
  have h2 := posSemidef_adaGradAccumulator_sub_smul_one variant f δ η x₀ k
  simpa only [add_sub_cancel] using h1.add h2

/-- Strict positive-definiteness of the AdaGrad accumulator `G_k` when `δ > 0`. -/
theorem posDef_adaGradAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradAccumulator variant f δ η x₀ k).PosDef := by
  have h1 : ((δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    posDef_smul_one (sq_pos_of_pos hδ)
  have h2 := posSemidef_adaGradAccumulator_sub_smul_one variant f δ η x₀ k
  simpa only [add_sub_cancel] using h1.add_posSemidef h2

/-- Symmetry (`Matrix.IsHermitian`) of the AdaGrad accumulator `G_k`. -/
theorem isHermitian_adaGradAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradAccumulator variant f δ η x₀ k).IsHermitian :=
  (posSemidef_adaGradAccumulator variant f δ η x₀ k).isHermitian

/-- Loewner monotonicity `G_{k+1} - G_k ≥ 0` of consecutive AdaGrad accumulators. -/
theorem posSemidef_adaGradAccumulator_succ_sub {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradAccumulator variant f δ η x₀ (k + 1) -
      adaGradAccumulator variant f δ η x₀ k).PosSemidef := by
  rw [adaGradAccumulator_succ, add_sub_cancel_left]
  exact posSemidef_adaGradGradMatrix variant _

/-- Operator norm upper bound `‖G_k‖ ≤ δ ^ 2 + S_k` on the AdaGrad accumulator. -/
theorem norm_adaGradAccumulator_le {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖adaGradAccumulator variant f δ η x₀ k‖ ≤
      δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) k := by
  rw [adaGradAccumulator_eq, gradNormSqSum_def]
  have h1 : ‖(δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ ^ 2 := by
    rw [smul_one_eq_diagonal, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg δ)).2 fun _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
  calc ‖(δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ∑ s ∈ Finset.range (k + 1),
          adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ s))‖
      ≤ ‖(δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ +
          ‖∑ s ∈ Finset.range (k + 1),
            adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ s))‖ :=
        norm_add_le _ _
    _ ≤ δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
          ‖adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ s))‖ :=
        add_le_add h1 (norm_sum_le _ _)
    _ ≤ δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
          ‖gradient f (adaGradIter variant f δ η x₀ s)‖ ^ 2 :=
        add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ norm_adaGradGradMatrix_le variant _)

/-- `(CFC.sqrt G)⁻¹ = CFC.sqrt G⁻¹` for every positive-semidefinite (in particular
positive-definite) matrix `G`, so `adaGradPrecond` equals `CFC.sqrt G_k⁻¹`. -/
theorem adaGradPrecond_eq_sqrt_inv {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond variant f δ η x₀ k =
      CFC.sqrt (adaGradAccumulator variant f δ η x₀ k)⁻¹ := by
  rw [adaGradPrecond_eq]
  exact (posSemidef_adaGradAccumulator variant f δ η x₀ k).inv_sqrt

/-- Symmetry (`Matrix.IsHermitian`) of the AdaGrad preconditioner `Γ_k = G_k^{-1/2}`. -/
theorem isHermitian_adaGradPrecond {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradPrecond variant f δ η x₀ k).IsHermitian := by
  rw [adaGradPrecond_eq_sqrt_inv]
  exact (Matrix.LE.le.posSemidef
    (CFC.sqrt_nonneg (adaGradAccumulator variant f δ η x₀ k)⁻¹)).isHermitian

/-- Strict positive-definiteness of the AdaGrad preconditioner `Γ_k = G_k^{-1/2}` when `δ > 0`. -/
theorem posDef_adaGradPrecond {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (adaGradPrecond variant f δ η x₀ k).PosDef := by
  rw [adaGradPrecond_eq_sqrt_inv]
  exact posDef_cfcSqrt (posDef_adaGradAccumulator variant f hδ η x₀ k).inv

/-- Right-inverse identity `G_k^{1/2} * Γ_k = 1` when `δ > 0`. -/
theorem sqrt_mul_adaGradPrecond {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    CFC.sqrt (adaGradAccumulator variant f δ η x₀ k) *
      adaGradPrecond variant f δ η x₀ k = 1 := by
  rw [adaGradPrecond_eq]
  have hpd := posDef_cfcSqrt (posDef_adaGradAccumulator variant f hδ η x₀ k)
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hpd.det_pos.ne')

/-- Left-inverse identity `Γ_k * G_k^{1/2} = 1` when `δ > 0`. -/
theorem adaGradPrecond_mul_sqrt {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond variant f δ η x₀ k *
      CFC.sqrt (adaGradAccumulator variant f δ η x₀ k) = 1 := by
  rw [adaGradPrecond_eq]
  have hpd := posDef_cfcSqrt (posDef_adaGradAccumulator variant f hδ η x₀ k)
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hpd.det_pos.ne')

/-- Square of the preconditioner: `Γ_k * Γ_k = G_k⁻¹` for `δ > 0`. -/
theorem adaGradPrecond_mul_self {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond variant f δ η x₀ k * adaGradPrecond variant f δ η x₀ k =
      (adaGradAccumulator variant f δ η x₀ k)⁻¹ := by
  have hpd := posDef_adaGradAccumulator variant f hδ η x₀ k
  rw [adaGradPrecond_eq_sqrt_inv]
  exact CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg

/-- Operator norm bound `‖Γ_k‖ ≤ 1 / δ` for `δ > 0`. -/
theorem norm_adaGradPrecond_le {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖adaGradPrecond variant f δ η x₀ k‖ ≤ 1 / δ := by
  let S := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (CFC.sqrt (adaGradAccumulator variant f δ η x₀ k))
  let Γ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (adaGradPrecond variant f δ η x₀ k)
  have hsub := posSemidef_cfcSqrt_sub_smul_one (sq_nonneg δ)
    (posSemidef_adaGradAccumulator_sub_smul_one variant f δ η x₀ k)
  rw [Real.sqrt_sq hδ.le] at hsub
  have hcoer : ∀ x, δ * ‖x‖ ^ 2 ≤ ⟪S x, x⟫_ℝ :=
    le_re_inner_toEuclideanCLM_of_posSemidef_sub_smul_one hsub
  have hSΓ : S ∘L Γ = 1 := by
    change S * Γ = 1
    rw [← map_mul, sqrt_mul_adaGradPrecond variant f hδ η x₀ k, map_one]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound Γ (by positivity) fun u ↦ ?_
  rcases eq_or_ne (Γ u) 0 with h0 | hne
  · rw [h0, norm_zero]
    positivity
  · have hpos : 0 < ‖Γ u‖ := norm_pos_iff.2 hne
    have h1 := hcoer (Γ u)
    have hSU : S (Γ u) = u := by
      simpa using DFunLike.congr_fun hSΓ u
    rw [hSU] at h1
    have h2 : ⟪u, Γ u⟫_ℝ ≤ ‖u‖ * ‖Γ u‖ := real_inner_le_norm u (Γ u)
    have h3 : δ * ‖Γ u‖ ≤ ‖u‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact h3

/-- Lower bound on the preconditioner quadratic form:
`‖u‖ ^ 2 / √(δ ^ 2 + S_k) ≤ ⟪u, Γ_k u⟫_ℝ` for all `u` when `δ > 0`. -/
theorem le_inner_adaGradPrecond_self {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 / Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) k) ≤
      ⟪u, (adaGradPrecond variant f δ η x₀ k).toEuclideanLin u⟫_ℝ := by
  set M := δ ^ 2 + gradNormSqSum f (adaGradIter variant f δ η x₀) k
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg _ _ _)
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
  set Gk := adaGradAccumulator variant f δ η x₀ k
  let S := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (CFC.sqrt Gk)
  let Γ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (adaGradPrecond variant f δ η x₀ k)
  let G := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Gk
  have hSΓ : ∀ v, S (Γ v) = v := fun v ↦ by
    have hmul : S * Γ = 1 := by
      rw [← map_mul, sqrt_mul_adaGradPrecond variant f hδ η x₀ k, map_one]
    simpa using DFunLike.congr_fun hmul v
  have hSv_sq : ∀ v, ‖S v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := fun v ↦ by
    have hsq : ‖S v‖ ^ 2 = ⟪v, G v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [S, G,
          CFC.sqrt_mul_sqrt_self Gk (posSemidef_adaGradAccumulator variant f δ η x₀ k).nonneg]
        using Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Gk (1 : Matrix (Fin n) (Fin n) ℝ) v
    have hGnorm : ‖G‖ ≤ M := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact norm_adaGradAccumulator_le variant f δ η x₀ k
    calc ‖S v‖ ^ 2 = ⟪v, G v⟫_ℝ := hsq
      _ ≤ ‖v‖ * ‖G v‖ := real_inner_le_norm v (G v)
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (M * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg v))
            (norm_nonneg v)
      _ = M * ‖v‖ ^ 2 := by ring
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (CFC.sqrt (CFC.sqrt Gk))
  have hTS : ∀ v, ‖T v‖ ^ 2 = ⟪v, S v⟫_ℝ := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simpa [T, S, CFC.sqrt_mul_sqrt_self (CFC.sqrt Gk) (CFC.sqrt_nonneg Gk)]
      using Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin
        (CFC.sqrt Gk) (1 : Matrix (Fin n) (Fin n) ℝ) v
  have hTT : ∀ v, T (T v) = S v := fun v ↦ by
    have hmul : T * T = S := by
      rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg Gk)]
    simpa using DFunLike.congr_fun hmul v
  have hTv_le : ∀ v, ‖T v‖ ^ 2 ≤ Real.sqrt M * ‖v‖ ^ 2 := fun v ↦ by
    have h1 : ‖T v‖ ^ 2 ≤ ‖v‖ * ‖S v‖ := by
      rw [hTS v]
      exact real_inner_le_norm v (S v)
    have h2 : ‖S v‖ ≤ Real.sqrt M * ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (S v)), ← Real.sqrt_sq (norm_nonneg v),
        ← Real.sqrt_mul hM_pos.le]
      exact Real.sqrt_le_sqrt (hSv_sq v)
    calc ‖T v‖ ^ 2 ≤ ‖v‖ * (Real.sqrt M * ‖v‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
      _ = Real.sqrt M * ‖v‖ ^ 2 := by ring
  have hw := hTv_le (T (Γ u))
  rw [hTT (Γ u), hSΓ u, hTS (Γ u)] at hw
  have hsym : ⟪Γ u, S (Γ u)⟫_ℝ = ⟪u, (adaGradPrecond variant f δ η x₀ k).toEuclideanLin u⟫_ℝ := by
    rw [hSΓ u, real_inner_comm]
    simp [Γ]
  rw [hsym] at hw
  rw [div_le_iff₀ hsqrt_pos, mul_comm]
  exact hw

/-! ### Closed-form specializations for `adaNorm` and `adaDiag` -/

/-- Closed form of the `adaNorm` accumulator: `G_k = (δ ^ 2 + S_k) • 1`. -/
theorem adaGradAccumulator_adaNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradAccumulator .adaNorm f δ η x₀ k =
      (δ ^ 2 + gradNormSqSum f (adaGradIter .adaNorm f δ η x₀) k) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [adaGradAccumulator_eq, gradNormSqSum_def, add_smul, Finset.sum_smul]
  simp

private theorem inv_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ 1 / d i) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

/-- Closed form of the `adaNorm` preconditioner: `Γ_k = (1 / √(δ ^ 2 + S_k)) • 1` for `δ > 0`. -/
theorem adaGradPrecond_adaNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond .adaNorm f δ η x₀ k =
      (1 / Real.sqrt (δ ^ 2 + gradNormSqSum f (adaGradIter .adaNorm f δ η x₀) k)) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set c := δ ^ 2 + gradNormSqSum f (adaGradIter .adaNorm f δ η x₀) k
  have hc : 0 < c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg _ _ _)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [adaGradPrecond_eq, adaGradAccumulator_adaNorm, cfcSqrt_smul_one hc.le,
    smul_one_eq_diagonal (Real.sqrt c), smul_one_eq_diagonal (1 / Real.sqrt c),
    inv_diagonal_of_ne_zero (fun _ ↦ hsc.ne')]

/-- Closed form of the `adaDiag` accumulator:
`G_k = diagonal (fun i ↦ δ ^ 2 + ∑_{s=0}^k (∇ f(x_s)_i) ^ 2)`. -/
theorem adaGradAccumulator_adaDiag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradAccumulator .adaDiag f δ η x₀ k =
      Matrix.diagonal (fun i ↦
        δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
          (gradient f (adaGradIter .adaDiag f δ η x₀ s) i) ^ 2) := by
  rw [adaGradAccumulator_eq]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sum_apply]
  · simp [hij, Matrix.sum_apply]

/-- Closed form of the `adaDiag` preconditioner for `δ > 0`:
`Γ_k = diagonal (fun i ↦ 1 / √(δ ^ 2 + ∑_{s=0}^k (∇ f(x_s)_i) ^ 2))`. -/
theorem adaGradPrecond_adaDiag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrecond .adaDiag f δ η x₀ k =
      Matrix.diagonal (fun i ↦
        1 / Real.sqrt (δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
          (gradient f (adaGradIter .adaDiag f δ η x₀ s) i) ^ 2)) := by
  let d : Fin n → ℝ := fun i ↦
    δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
      (gradient f (adaGradIter .adaDiag f δ η x₀ s) i) ^ 2
  have hd : ∀ i, 0 < d i := fun i ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [adaGradPrecond_eq, adaGradAccumulator_adaDiag, cfcSqrt_diagonal (fun i ↦ (hd i).le),
    inv_diagonal_of_ne_zero (fun i ↦ (Real.sqrt_pos.2 (hd i)).ne')]

/-! ### Logarithmic estimation and explicit learning-rate thresholds `η⋆` -/

/-- **Technical logarithmic estimation.** For `a, b, c > 0`, if
`x ≥ log (1 + 2 * c + 16 * (b + 1) ^ 2 / a ^ 2) / a`, then `b * x + c ≤ exp (a * x)`. -/
theorem exp_mul_ge_mul_add {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : Real.log (1 + 2 * c + 16 * (b + 1) ^ 2 / a ^ 2) / a ≤ x) :
    b * x + c ≤ Real.exp (a * x) := by
  set y := 1 + 2 * c + 16 * (b + 1) ^ 2 / a ^ 2
  have hy_pos : 0 < y := by positivity
  have hax : Real.log y ≤ a * x := by
    have := (div_le_iff₀ ha).1 hx
    linarith
  have hexp_y : y ≤ Real.exp (a * x) := by
    rw [← Real.exp_log hy_pos]
    exact Real.exp_le_exp.2 hax
  have hy_gt : 2 * c < y := by
    have : 0 < 1 + 16 * (b + 1) ^ 2 / a ^ 2 := by positivity
    linarith [show y = 2 * c + (1 + 16 * (b + 1) ^ 2 / a ^ 2) by ring]
  have hexp_half1 : a * x / 2 ≤ Real.exp (a * x / 2) :=
    by linarith [Real.add_one_le_exp (a * x / 2)]
  have hexp_half2 : 4 * b / a ≤ Real.exp (a * x / 2) := by
    have hsq : (4 * b / a) ^ 2 ≤ y := by
      have h1 : (4 * b) ^ 2 ≤ 16 * (b + 1) ^ 2 := by nlinarith
      have h2 : (4 * b / a) ^ 2 ≤ 16 * (b + 1) ^ 2 / a ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg a)
      linarith [show 0 ≤ 1 + 2 * c by positivity]
    calc 4 * b / a = Real.sqrt ((4 * b / a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt (Real.exp (a * x)) := Real.sqrt_le_sqrt hexp_y
      _ = Real.exp (a * x / 2) := by
          rw [← Real.sqrt_sq (Real.exp_pos (a * x / 2)).le]
          congr 1
          rw [sq, ← Real.exp_add]
          ring_nf
  have hprod : 2 * b * x ≤ Real.exp (a * x) := by
    have hax_nn : 0 ≤ a * x / 2 := by
      have hy1 : 1 ≤ y := by linarith [show 0 ≤ 2 * c + 16 * (b + 1) ^ 2 / a ^ 2 by positivity]
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      linarith
    have hm := mul_le_mul hexp_half2 hexp_half1 hax_nn (by positivity)
    have hring : (4 * b / a) * (a * x / 2) = 2 * b * x := by
      field_simp [ha.ne']
      ring
    have hexp_eq : Real.exp (a * x / 2) * Real.exp (a * x / 2) = Real.exp (a * x) := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  linarith

/-- Minimum barrier floor `s_min = 10 * (B + δ² / 3) + 2 * L₀² / L₁²` in the `(L₀, L₁)` convergence
proof for `AdaDiag` and `AdaFull`. -/
def adaGradSMin (δ B L₀ L₁ : ℝ) : ℝ :=
  10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2

/-- Definitional unfolding of `adaGradSMin`. -/
theorem adaGradSMin_def (δ B L₀ L₁ : ℝ) :
    adaGradSMin δ B L₀ L₁ = 10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2 := by
  rfl

/-- Left endpoint `s₁` of the forbidden interval `[s₁, s₂]` for `AdaDiag` and `AdaFull`. -/
def adaGradBarrierS1 (n : ℕ) (δ Δ B L₀ L₁ η : ℝ) : ℝ :=
  (8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) + adaGradSMin δ B L₀ L₁

/-- Definitional unfolding of `adaGradBarrierS1`. -/
theorem adaGradBarrierS1_def (n : ℕ) (δ Δ B L₀ L₁ η : ℝ) :
    adaGradBarrierS1 n δ Δ B L₀ L₁ η =
      (8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) + adaGradSMin δ B L₀ L₁ := by
  rfl

/-- Right endpoint `s₂` of the forbidden interval `[s₁, s₂]` for `AdaDiag`. -/
def adaGradBarrierS2AdaDiag (n : ℕ) (δ L₁ η : ℝ) : ℝ :=
  δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * (n : ℝ)) ^ 2) - 1)

/-- Definitional unfolding of `adaGradBarrierS2AdaDiag`. -/
theorem adaGradBarrierS2AdaDiag_def (n : ℕ) (δ L₁ η : ℝ) :
    adaGradBarrierS2AdaDiag n δ L₁ η =
      δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * (n : ℝ)) ^ 2) - 1) := by
  rfl

/-- Right endpoint `s₂` of the forbidden interval `[s₁, s₂]` for `AdaFull`. -/
def adaGradBarrierS2AdaFull (n : ℕ) (δ L₁ η : ℝ) : ℝ :=
  δ ^ 2 * (Real.exp (1 / ((4 * η * L₁) ^ 2 * (n : ℝ))) - 1)

/-- Definitional unfolding of `adaGradBarrierS2AdaFull`. -/
theorem adaGradBarrierS2AdaFull_def (n : ℕ) (δ L₁ η : ℝ) :
    adaGradBarrierS2AdaFull n δ L₁ η =
      δ ^ 2 * (Real.exp (1 / ((4 * η * L₁) ^ 2 * (n : ℝ))) - 1) := by
  rfl

/-- Auxiliary constant `c` in the explicit `AdaDiag` step-size threshold `η⋆`. -/
def adaGradConstCAdaDiag (n : ℕ) (δ B L₀ L₁ : ℝ) : ℝ :=
  10 * (32 * Real.sqrt n * L₀) ^ 4 / (L₁ * δ) ^ 4 +
    100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 45

/-- Definitional unfolding of `adaGradConstCAdaDiag`. -/
theorem adaGradConstCAdaDiag_def (n : ℕ) (δ B L₀ L₁ : ℝ) :
    adaGradConstCAdaDiag n δ B L₀ L₁ =
      10 * (32 * Real.sqrt n * L₀) ^ 4 / (L₁ * δ) ^ 4 +
        100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 45 := by
  rfl

/-- Auxiliary constant `c` in the explicit `AdaFull` step-size threshold `η⋆`. -/
def adaGradConstCAdaFull (n : ℕ) (δ B L₀ L₁ : ℝ) : ℝ :=
  10 * (32 * (n : ℝ) * L₀) ^ 4 / (L₁ * δ) ^ 4 +
    100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 45

/-- Definitional unfolding of `adaGradConstCAdaFull`. -/
theorem adaGradConstCAdaFull_def (n : ℕ) (δ B L₀ L₁ : ℝ) :
    adaGradConstCAdaFull n δ B L₀ L₁ =
      10 * (32 * (n : ℝ) * L₀) ^ 4 / (L₁ * δ) ^ 4 +
        100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 45 := by
  rfl

/-- Explicit step-size threshold `η⋆` for `AdaDiag` under `(L₀, L₁)`-smoothness. -/
def etaStarAdaDiag (n : ℕ) (δ Δ B L₀ L₁ : ℝ) : ℝ :=
  let b := 640 * Δ ^ 2 / δ ^ 2
  let c := adaGradConstCAdaDiag n δ B L₀ L₁
  1 / (4 * (n : ℝ) * L₁ *
    Real.sqrt (Real.log (1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4)))

/-- Definitional unfolding of `etaStarAdaDiag`. -/
theorem etaStarAdaDiag_def (n : ℕ) (δ Δ B L₀ L₁ : ℝ) :
    etaStarAdaDiag n δ Δ B L₀ L₁ =
      let b := 640 * Δ ^ 2 / δ ^ 2
      let c := adaGradConstCAdaDiag n δ B L₀ L₁
      1 / (4 * (n : ℝ) * L₁ *
        Real.sqrt (Real.log (1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4))) := by
  rfl

/-- Explicit step-size threshold `η⋆` for `AdaFull` under `(L₀, L₁)`-smoothness. -/
def etaStarAdaFull (n : ℕ) (δ Δ B L₀ L₁ : ℝ) : ℝ :=
  let b := 640 * Δ ^ 2 / δ ^ 2
  let c := adaGradConstCAdaFull n δ B L₀ L₁
  1 / (4 * Real.sqrt n * L₁ *
    Real.sqrt (Real.log (1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4)))

/-- Definitional unfolding of `etaStarAdaFull`. -/
theorem etaStarAdaFull_def (n : ℕ) (δ Δ B L₀ L₁ : ℝ) :
    etaStarAdaFull n δ Δ B L₀ L₁ =
      let b := 640 * Δ ^ 2 / δ ^ 2
      let c := adaGradConstCAdaFull n δ B L₀ L₁
      1 / (4 * Real.sqrt n * L₁ *
        Real.sqrt (Real.log (1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4))) := by
  rfl

private theorem adaGradConstCAdaDiag_ge_45 {n : ℕ} {δ B L₀ L₁ : ℝ} (hB : 0 ≤ B) :
    45 ≤ adaGradConstCAdaDiag n δ B L₀ L₁ := by
  unfold adaGradConstCAdaDiag
  have h1 : 0 ≤ 10 * (32 * Real.sqrt n * L₀) ^ 4 / (L₁ * δ) ^ 4 := by positivity
  have h2 : 0 ≤ 100 * B / δ ^ 2 := by positivity
  have h3 : 0 ≤ 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) := by positivity
  linarith

private theorem adaGradConstCAdaFull_ge_45 {n : ℕ} {δ B L₀ L₁ : ℝ} (hB : 0 ≤ B) :
    45 ≤ adaGradConstCAdaFull n δ B L₀ L₁ := by
  unfold adaGradConstCAdaFull
  have h1 : 0 ≤ 10 * (32 * (n : ℝ) * L₀) ^ 4 / (L₁ * δ) ^ 4 := by positivity
  have h2 : 0 ≤ 100 * B / δ ^ 2 := by positivity
  have h3 : 0 ≤ 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) := by positivity
  linarith

private theorem log_91_gt_four : (4 : ℝ) < Real.log 91 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
  have he4 : Real.exp 4 < 91 := by
    have hpow : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h81 : (Real.exp 1) ^ 4 < 81 := by
      calc (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
        _ < 9 ^ 2 := by nlinarith [sq_nonneg (Real.exp 1)]
        _ = 81 := by norm_num
    linarith
  rw [← Real.log_exp 4]
  exact Real.log_lt_log (Real.exp_pos 4) he4

/-- Positivity of `etaStarAdaDiag` when `n > 0`, `δ > 0`, `L₁ > 0`, `L₀ ≥ 0`, and `B ≥ 0`. -/
theorem etaStarAdaDiag_pos {n : ℕ} {δ Δ B L₀ L₁ : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hL₁ : 0 < L₁) (_hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) :
    0 < etaStarAdaDiag n δ Δ B L₀ L₁ := by
  unfold etaStarAdaDiag
  dsimp only
  have hc := adaGradConstCAdaDiag_ge_45 (n := n) (δ := δ) (L₀ := L₀) (L₁ := L₁) hB
  have harg : 91 ≤ 1 + 2 * adaGradConstCAdaDiag n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by
    have : 0 ≤ 4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by positivity
    linarith
  have hlog : 0 < Real.log (1 + 2 * adaGradConstCAdaDiag n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4) :=
    (by positivity : (0 : ℝ) < 4).trans
      (log_91_gt_four.trans_le (Real.log_le_log (by norm_num) harg))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

/-- Positivity of `etaStarAdaFull` when `n > 0`, `δ > 0`, `L₁ > 0`, `L₀ ≥ 0`, and `B ≥ 0`. -/
theorem etaStarAdaFull_pos {n : ℕ} {δ Δ B L₀ L₁ : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hL₁ : 0 < L₁) (_hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) :
    0 < etaStarAdaFull n δ Δ B L₀ L₁ := by
  unfold etaStarAdaFull
  dsimp only
  have hc := adaGradConstCAdaFull_ge_45 (n := n) (δ := δ) (L₀ := L₀) (L₁ := L₁) hB
  have harg : 91 ≤ 1 + 2 * adaGradConstCAdaFull n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by
    have : 0 ≤ 4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by positivity
    linarith
  have hlog : 0 < Real.log (1 + 2 * adaGradConstCAdaFull n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4) :=
    (by positivity : (0 : ℝ) < 4).trans
      (log_91_gt_four.trans_le (Real.log_le_log (by norm_num) harg))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  positivity

/-- The `AdaDiag` threshold satisfies `etaStarAdaDiag n δ Δ B L₀ L₁ ≤ log 2 / (L₁ * √n)`. -/
theorem etaStarAdaDiag_le_log_two_div {n : ℕ} {δ Δ B L₀ L₁ : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hL₁ : 0 < L₁) (_hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) :
    etaStarAdaDiag n δ Δ B L₀ L₁ ≤ Real.log 2 / (L₁ * Real.sqrt n) := by
  unfold etaStarAdaDiag
  dsimp only
  set S := Real.sqrt (Real.log (1 + 2 * adaGradConstCAdaDiag n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4))
  have hc := adaGradConstCAdaDiag_ge_45 (n := n) (δ := δ) (L₀ := L₀) (L₁ := L₁) hB
  have harg : 91 ≤ 1 + 2 * adaGradConstCAdaDiag n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by
    have : 0 ≤ 4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by positivity
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log (1 + 2 * adaGradConstCAdaDiag n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4) :=
    log_91_gt_four.le.trans (Real.log_le_log (by norm_num) harg)
  have hsqrt2 : (2 : ℝ) ≤ S := by
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]
    exact Real.sqrt_le_sqrt hlog4
  have hn1 : (1 : ℝ) ≤ n := mod_cast hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by positivity)
  have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsn1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hn1
    nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans_le' (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (L₁ * Real.sqrt n)
      ≤ L₁ * (n : ℝ) := by nlinarith
    _ = (1 / 2) * (4 * (n : ℝ) * L₁ * 1 / 2) := by ring
    _ ≤ (1 / 2) * (4 * (n : ℝ) * L₁ * S) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) hL₁.le]
    _ ≤ Real.log 2 * (4 * (n : ℝ) * L₁ * S) :=
        mul_le_mul_of_nonneg_right hlog2.le (by positivity)

/-- The `AdaFull` threshold satisfies `etaStarAdaFull n δ Δ B L₀ L₁ ≤ log 2 / L₁`. -/
theorem etaStarAdaFull_le_log_two_div {n : ℕ} {δ Δ B L₀ L₁ : ℝ} (hn : 0 < n) (_hδ : 0 < δ)
    (hL₁ : 0 < L₁) (_hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) :
    etaStarAdaFull n δ Δ B L₀ L₁ ≤ Real.log 2 / L₁ := by
  unfold etaStarAdaFull
  dsimp only
  set S := Real.sqrt (Real.log (1 + 2 * adaGradConstCAdaFull n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4))
  have hc := adaGradConstCAdaFull_ge_45 (n := n) (δ := δ) (L₀ := L₀) (L₁ := L₁) hB
  have harg : 91 ≤ 1 + 2 * adaGradConstCAdaFull n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by
    have : 0 ≤ 4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by positivity
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log (1 + 2 * adaGradConstCAdaFull n δ B L₀ L₁ +
      4096 * (640 * Δ ^ 2 / δ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4) :=
    log_91_gt_four.le.trans (Real.log_le_log (by norm_num) harg)
  have hsqrt2 : (2 : ℝ) ≤ S := by
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]
    exact Real.sqrt_le_sqrt hlog4
  have hn1 : (1 : ℝ) ≤ n := mod_cast hn
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans_le' (by norm_num)
  rw [div_le_div_iff₀ (by positivity) hL₁]
  have hprod : 1 ≤ Real.sqrt n * S := by nlinarith
  calc 1 * L₁ ≤ (1 / 2) * (4 * (Real.sqrt n * S) * L₁) := by nlinarith
    _ = (1 / 2) * (4 * Real.sqrt n * L₁ * S) := by ring
    _ ≤ Real.log 2 * (4 * Real.sqrt n * L₁ * S) :=
        mul_le_mul_of_nonneg_right hlog2.le (by positivity)

/-- **Barrier separation for `AdaDiag`.** For every `0 < η ≤ etaStarAdaDiag n δ Δ B L₀ L₁`,
`10 * s₁ + 2 * L₀² / L₁² < s₂` holds strictly. -/
theorem ten_mul_s1_add_lt_s2_adaDiag {n : ℕ} {δ Δ B L₀ L₁ η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) (hη_pos : 0 < η)
    (hη_le : η ≤ etaStarAdaDiag n δ Δ B L₀ L₁) :
    10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2 <
      adaGradBarrierS2AdaDiag n δ L₁ η := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  let a : ℝ := 1 / (4 * (n : ℝ) * L₁) ^ 2
  let b : ℝ := 640 * Δ ^ 2 / δ ^ 2
  let c : ℝ := adaGradConstCAdaDiag n δ B L₀ L₁
  have ha : 0 < a := by positivity
  have hc_ge : 45 ≤ c := adaGradConstCAdaDiag_ge_45 hB
  have hc : 0 < c := by linarith
  have hη_log2 : η ≤ Real.log 2 / (L₁ * Real.sqrt n) :=
    hη_le.trans (etaStarAdaDiag_le_log_two_div hn hδ hL₁ hL₀ hB)
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hη_bound : η ≤ 1 / (L₁ * Real.sqrt n) :=
    hη_log2.trans (div_le_div_of_nonneg_right hlog2_lt1.le (by positivity))
  let y := 1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4
  have hy_eq : y = 1 + 2 * c + 16 * (b + 1) ^ 2 / a ^ 2 := by
    simp only [y, a]
    field_simp [hn'.ne', hL₁.ne']
    ring
  have hy_ge : 91 ≤ y := by
    dsimp only [y]
    have : 0 ≤ 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by positivity
    linarith
  have hlog_pos : 0 < Real.log y :=
    (by positivity : (0 : ℝ) < 4).trans
      (log_91_gt_four.trans_le (Real.log_le_log (by norm_num) hy_ge))
  have hx_ge : Real.log y / a ≤ 1 / η ^ 2 := by
    have hstar : etaStarAdaDiag n δ Δ B L₀ L₁ =
        1 / (4 * (n : ℝ) * L₁ * Real.sqrt (Real.log y)) := rfl
    have h1 : η * (4 * (n : ℝ) * L₁ * Real.sqrt (Real.log y)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hη_le.trans_eq hstar)
    have h2 : (η * (4 * (n : ℝ) * L₁ * Real.sqrt (Real.log y))) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη_pos.le
        (by positivity : 0 ≤ 4 * (n : ℝ) * L₁ * Real.sqrt (Real.log y))]
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le] at h2
    rw [div_le_div_iff₀ ha (sq_pos_of_pos hη_pos)]
    have ha_inv : 1 * a = 1 / (4 * (n : ℝ) * L₁) ^ 2 := by simp [a]
    rw [ha_inv, le_div_iff₀ (by positivity)]
    linarith
  have hexp_ge : b * (1 / η ^ 2) + c ≤ Real.exp (a * (1 / η ^ 2)) := by
    rcases eq_or_lt_of_le (show 0 ≤ b by positivity) with hb0 | hb_pos
    · rw [← hb0, zero_mul, zero_add]
      have hy_le : y ≤ Real.exp (a * (1 / η ^ 2)) := by
        rw [← Real.exp_log (by linarith : 0 < y)]
        have hax := (div_le_iff₀ ha).1 hx_ge
        exact Real.exp_le_exp.2 (by linarith)
      have hcy : c ≤ y := by
        dsimp only [y]
        have : 0 ≤ 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 4 * L₁ ^ 4 := by positivity
        linarith
      exact hcy.trans hy_le
    · rw [hy_eq] at hx_ge
      exact exp_mul_ge_mul_add ha hb_pos hc hx_ge
  have hterm_L0 : 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2 ≤
      10 * (32 * Real.sqrt n * L₀) ^ 4 / (L₁ * δ) ^ 4 := by
    have hbase : 32 * (n : ℝ) * η * L₀ ≤ 32 * Real.sqrt n * L₀ / L₁ := by
      have hηL : η * (L₁ * Real.sqrt n) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη_bound
      have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
      rw [le_div_iff₀ hL₁]
      calc 32 * (n : ℝ) * η * L₀ * L₁
          = (32 * Real.sqrt n * L₀) * (η * (L₁ * Real.sqrt n)) := by
            conv_lhs => rw [hn_sq]
            ring
        _ ≤ (32 * Real.sqrt n * L₀) * 1 :=
            mul_le_mul_of_nonneg_left hηL (by positivity)
        _ = 32 * Real.sqrt n * L₀ := mul_one _
    have hpow4 : (32 * (n : ℝ) * η * L₀) ^ 4 ≤ (32 * Real.sqrt n * L₀) ^ 4 / L₁ ^ 4 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hbase 4
    calc 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2
        = 10 * (32 * (n : ℝ) * η * L₀) ^ 4 / (δ ^ 2 * δ ^ 2) := by ring
      _ ≤ 10 * ((32 * Real.sqrt n * L₀) ^ 4 / L₁ ^ 4) / (δ ^ 2 * δ ^ 2) := by gcongr
      _ = 10 * (32 * Real.sqrt n * L₀) ^ 4 / (L₁ * δ) ^ 4 := by ring
  have hlhs_lt : (10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 + 1 <
      b * (1 / η ^ 2) + c := by
    unfold adaGradBarrierS1 adaGradSMin
    have h_alg : (10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 + 1 =
        b * (1 / η ^ 2) + 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2 +
          100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 133 / 3 := by
      simp only [b]
      field_simp [hδ.ne', hη_pos.ne', hL₁.ne']
      ring
    rw [h_alg]
    unfold c adaGradConstCAdaDiag
    linarith
  have hexp_arg : a * (1 / η ^ 2) = 1 / (4 * η * L₁ * (n : ℝ)) ^ 2 := by
    simp only [a]
    field_simp [hn'.ne', hL₁.ne', hη_pos.ne']
  have hstrict := hlhs_lt.trans_le hexp_ge
  rw [hexp_arg] at hstrict
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).1 (by linarith :
    (10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 <
      Real.exp (1 / (4 * η * L₁ * (n : ℝ)) ^ 2) - 1)
  unfold adaGradBarrierS2AdaDiag
  linarith

/-- **Barrier separation for `AdaFull`.** For every `0 < η ≤ etaStarAdaFull n δ Δ B L₀ L₁`,
`10 * s₁ + 2 * L₀² / L₁² < s₂` holds strictly. -/
theorem ten_mul_s1_add_lt_s2_adaFull {n : ℕ} {δ Δ B L₀ L₁ η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hL₀ : 0 ≤ L₀) (hB : 0 ≤ B) (hη_pos : 0 < η)
    (hη_le : η ≤ etaStarAdaFull n δ Δ B L₀ L₁) :
    10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2 <
      adaGradBarrierS2AdaFull n δ L₁ η := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  let a : ℝ := 1 / ((4 * L₁) ^ 2 * (n : ℝ))
  let b : ℝ := 640 * Δ ^ 2 / δ ^ 2
  let c : ℝ := adaGradConstCAdaFull n δ B L₀ L₁
  have ha : 0 < a := by positivity
  have hc_ge : 45 ≤ c := adaGradConstCAdaFull_ge_45 hB
  have hc : 0 < c := by linarith
  have hη_log2 : η ≤ Real.log 2 / L₁ :=
    hη_le.trans (etaStarAdaFull_le_log_two_div hn hδ hL₁ hL₀ hB)
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hη_bound : η ≤ 1 / L₁ :=
    hη_log2.trans (div_le_div_of_nonneg_right hlog2_lt1.le hL₁.le)
  let y := 1 + 2 * c + 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4
  have hy_eq : y = 1 + 2 * c + 16 * (b + 1) ^ 2 / a ^ 2 := by
    simp only [y, a]
    field_simp [hn'.ne', hL₁.ne']
    ring
  have hy_ge : 91 ≤ y := by
    dsimp only [y]
    have : 0 ≤ 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by positivity
    linarith
  have hlog_pos : 0 < Real.log y :=
    (by positivity : (0 : ℝ) < 4).trans
      (log_91_gt_four.trans_le (Real.log_le_log (by norm_num) hy_ge))
  have hx_ge : Real.log y / a ≤ 1 / η ^ 2 := by
    have hstar : etaStarAdaFull n δ Δ B L₀ L₁ =
        1 / (4 * Real.sqrt n * L₁ * Real.sqrt (Real.log y)) := rfl
    have h1 : η * (4 * Real.sqrt n * L₁ * Real.sqrt (Real.log y)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hη_le.trans_eq hstar)
    have h2 : (η * (4 * Real.sqrt n * L₁ * Real.sqrt (Real.log y))) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη_pos.le (by positivity :
        0 ≤ 4 * Real.sqrt n * L₁ * Real.sqrt (Real.log y))]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt hlog_pos.le] at h2
    rw [div_le_div_iff₀ ha (sq_pos_of_pos hη_pos)]
    have ha_inv : 1 * a = 1 / ((4 * L₁) ^ 2 * (n : ℝ)) := by simp [a]
    rw [ha_inv, le_div_iff₀ (by positivity)]
    nlinarith
  have hexp_ge : b * (1 / η ^ 2) + c ≤ Real.exp (a * (1 / η ^ 2)) := by
    rcases eq_or_lt_of_le (show 0 ≤ b by positivity) with hb0 | hb_pos
    · rw [← hb0, zero_mul, zero_add]
      have hy_le : y ≤ Real.exp (a * (1 / η ^ 2)) := by
        rw [← Real.exp_log (by linarith : 0 < y)]
        have hax := (div_le_iff₀ ha).1 hx_ge
        exact Real.exp_le_exp.2 (by linarith)
      have hcy : c ≤ y := by
        dsimp only [y]
        have : 0 ≤ 4096 * (b + 1) ^ 2 * (n : ℝ) ^ 2 * L₁ ^ 4 := by positivity
        linarith
      exact hcy.trans hy_le
    · rw [hy_eq] at hx_ge
      exact exp_mul_ge_mul_add ha hb_pos hc hx_ge
  have hterm_L0 : 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2 ≤
      10 * (32 * (n : ℝ) * L₀) ^ 4 / (L₁ * δ) ^ 4 := by
    have hbase : 32 * (n : ℝ) * η * L₀ ≤ 32 * (n : ℝ) * L₀ / L₁ := by
      have hηL : η * L₁ ≤ 1 := (le_div_iff₀ hL₁).1 hη_bound
      rw [le_div_iff₀ hL₁]
      calc 32 * (n : ℝ) * η * L₀ * L₁
          = (32 * (n : ℝ) * L₀) * (η * L₁) := by ring
        _ ≤ (32 * (n : ℝ) * L₀) * 1 := mul_le_mul_of_nonneg_left hηL (by positivity)
        _ = 32 * (n : ℝ) * L₀ := mul_one _
    have hpow4 : (32 * (n : ℝ) * η * L₀) ^ 4 ≤ (32 * (n : ℝ) * L₀) ^ 4 / L₁ ^ 4 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hbase 4
    calc 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2
        = 10 * (32 * (n : ℝ) * η * L₀) ^ 4 / (δ ^ 2 * δ ^ 2) := by ring
      _ ≤ 10 * ((32 * (n : ℝ) * L₀) ^ 4 / L₁ ^ 4) / (δ ^ 2 * δ ^ 2) := by gcongr
      _ = 10 * (32 * (n : ℝ) * L₀) ^ 4 / (L₁ * δ) ^ 4 := by ring
  have hlhs_lt : (10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 + 1 <
      b * (1 / η ^ 2) + c := by
    unfold adaGradBarrierS1 adaGradSMin
    have h_alg : (10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 + 1 =
        b * (1 / η ^ 2) + 10 * ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) / δ ^ 2 +
          100 * B / δ ^ 2 + 22 * L₀ ^ 2 / (δ ^ 2 * L₁ ^ 2) + 133 / 3 := by
      simp only [b]
      field_simp [hδ.ne', hη_pos.ne', hL₁.ne']
      ring
    rw [h_alg]
    unfold c adaGradConstCAdaFull
    linarith
  have hexp_arg : a * (1 / η ^ 2) = 1 / ((4 * η * L₁) ^ 2 * (n : ℝ)) := by
    simp only [a]
    field_simp [hn'.ne', hL₁.ne', hη_pos.ne']
  have hstrict := hlhs_lt.trans_le hexp_ge
  rw [hexp_arg] at hstrict
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).1 (by linarith :
    (10 * adaGradBarrierS1 n δ Δ B L₀ L₁ η + 2 * L₀ ^ 2 / L₁ ^ 2) / δ ^ 2 <
      Real.exp (1 / ((4 * η * L₁) ^ 2 * (n : ℝ))) - 1)
  unfold adaGradBarrierS2AdaFull
  linarith

end Papers.arxiv_2608_00482

end
