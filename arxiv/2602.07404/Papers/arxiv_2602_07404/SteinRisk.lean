module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2602_07404.Defs

import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stein's Unbiased Risk Estimate (SURE) for General Gaussian Covariance

Formalizes Lemma 1 (Stein's Unbiased Risk Estimate) for general nondegenerate multivariate Gaussian
distributions `N(μ, S)` via orthogonal spectral diagonalization, specializes it to the trial
covariance matrix (`eq:opt-prob-enhanced`), and proves the linear-shrinkage SURE formula and
minimizer (`revision_v2.tex:299–304`).

## Main declarations

* `Papers.«arxiv-2602.07404».integrable_sq_norm_sub_multivariateGaussian`: `L²` integrability of
  `‖x - τ‖ ^ 2` under `multivariateGaussian τ S`.
* `Papers.«arxiv-2602.07404».sure_risk_identity`: SURE risk identity (`eq:risk`).
* `Papers.«arxiv-2602.07404».sure_unbiased`: unbiasedness of `sureEstimate` (`eq:SURE`).
* `Papers.«arxiv-2602.07404».enhanced_risk_objective_eq`: specialization to `trialCovMatrix`
  (`eq:opt-prob-enhanced`).
* `Papers.«arxiv-2602.07404».sureEstimate_linearShrinkage`,
  `Papers.«arxiv-2602.07404».linearShrinkage_sure_min`: SURE formula and global minimizer for
  linear shrinkage.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Lemma 1 (`lemma:sure`, `eq:risk`, `eq:SURE`, Appendix A `sec:proofSureLemma`,
  `revision_v2.tex:261–277, 1188–1222`).
* Linear shrinkage SURE (`revision_v2.tex:299–304`) and Problem `eq:opt-prob-enhanced`
  (`revision_v2.tex:390–399`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Matrix Helpers and General-Covariance SURE (Lemma 1) -/

section SureLemma

private lemma toEuclideanLin_mul_apply {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x = x := by ext i; simp

private lemma toEuclideanLin_single {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (j i : Fin K) :
    A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  simp [Matrix.toLpLin_apply]

private lemma continuous_toEuclideanLin {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Continuous A.toEuclideanLin :=
  A.toEuclideanLin.toContinuousLinearMap.continuous

private lemma memLp_integrable_inner {K : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    {f g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫) μ := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hg).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hf)

private lemma fderiv_coord_apply {K : ℕ}
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : Differentiable ℝ g) (x v : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    fderiv ℝ (fun y ↦ g y i) x v = (fderiv ℝ g x v) i := by
  have hcomp : HasFDerivAt (fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i (g y))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ ↦ L v) hcomp.fderiv

private lemma toEuclideanLin_apply' {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    A.toEuclideanLin x i = ∑ k : Fin K, A i k * x k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma fderiv_comp_orthogonal {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)} (hg : Differentiable ℝ g)
    (z : EuclideanSpace ℝ (Fin K)) :
    jacobianMatrix (fun w ↦ Q.toEuclideanLin (g (Qᵀ.toEuclideanLin w))) z =
      Q * jacobianMatrix g (Qᵀ.toEuclideanLin z) * Qᵀ := by
  let LQ := Q.toEuclideanLin.toContinuousLinearMap
  let LQT := Qᵀ.toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (fun w ↦ Q.toEuclideanLin (g (Qᵀ.toEuclideanLin w)))
      (LQ.comp ((fderiv ℝ g (LQT z)).comp LQT)) z :=
    LQ.hasFDerivAt.comp z ((hg (LQT z)).hasFDerivAt.comp z LQT.hasFDerivAt)
  have harg (j : Fin K) : LQT (EuclideanSpace.single j (1 : ℝ)) =
      ∑ l : Fin K, Q j l • EuclideanSpace.single l (1 : ℝ) := by
    ext l
    change (Qᵀ.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) l =
      (EuclideanSpace.proj (𝕜 := ℝ) l) (∑ x : Fin K, Q j x • EuclideanSpace.single x (1 : ℝ))
    rw [toEuclideanLin_single, Matrix.transpose_apply, map_sum]
    simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single l]
    · by_cases hlj : l = j <;> simp [hlj]
    · intro x _ hxl; simp [hxl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  ext i j
  rw [jacobianMatrix_apply,
    fderiv_coord_apply (g := fun w ↦ Q.toEuclideanLin (g (Qᵀ.toEuclideanLin w)))
      (LQ.differentiable.comp (hg.comp LQT.differentiable)) z (EuclideanSpace.single j 1) i,
    hderiv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (Q.toEuclideanLin ((fderiv ℝ g (LQT z)) (LQT (EuclideanSpace.single j 1)))) i = _
  rw [harg j, map_sum, toEuclideanLin_apply']
  have hcoord (m : Fin K) :
      (∑ l : Fin K, Q j l • (fderiv ℝ g (LQT z)) (EuclideanSpace.single l 1)) m =
        ∑ l : Fin K, Q j l * jacobianMatrix g (LQT z) m l := by
    change (EuclideanSpace.proj (𝕜 := ℝ) m)
      (∑ l : Fin K, Q j l • (fderiv ℝ g (LQT z)) (EuclideanSpace.single l 1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, EuclideanSpace.coe_proj, smul_eq_mul, jacobianMatrix_apply,
      fderiv_coord_apply hg (LQT z) (EuclideanSpace.single l 1) m]
  simp_rw [map_smul, hcoord, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  dsimp [LQT]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_trace_mul_jacobian {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin K)))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg_jac : ∀ i j : Fin K, Integrable (fun x ↦ jacobianMatrix g x i j) γ) :
    Integrable (fun x ↦ (S * jacobianMatrix g x).trace) γ := by
  simp_rw [show ∀ x, (S * jacobianMatrix g x).trace =
      ∑ i : Fin K, ∑ j : Fin K, S i j * jacobianMatrix g x j i
    from fun x ↦ by simp [Matrix.trace, Matrix.mul_apply]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hg_jac j i).const_mul (S i j)

private lemma integral_inner_sub_eq_integral_trace_mul_jacobian {K : ℕ}
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg_diff : Differentiable ℝ g) (hg_mem : MemLp g 2 (multivariateGaussian μ S))
    (hg_jac : ∀ i j : Fin K,
      Integrable (fun x ↦ jacobianMatrix g x i j) (multivariateGaussian μ S)) :
    ∫ x, ⟪x - μ, g x⟫ ∂(multivariateGaussian μ S) =
      ∫ x, (S * jacobianMatrix g x).trace ∂(multivariateGaussian μ S) := by
  let U := hS.isHermitian.eigenvectorUnitary
  let Q : Matrix (Fin K) (Fin K) ℝ := (U : Matrix (Fin K) (Fin K) ℝ)ᵀ
  let d : Fin K → ℝ := hS.isHermitian.eigenvalues
  let D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal d
  let ν : EuclideanSpace ℝ (Fin K) := Q.toEuclideanLin μ
  let f : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun z ↦ Q.toEuclideanLin (g (Qᵀ.toEuclideanLin z))
  have hQT_Q : Qᵀ * Q = 1 := by
    have hu := U.prop; rw [Matrix.mem_unitaryGroup_iff] at hu
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hQSQ : Q * S * Qᵀ = D := by
    have hsp := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hsp
    simpa [Q, D, d, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
  have hQTDQ : Qᵀ * D * Q = S := by
    calc Qᵀ * D * Q = (Qᵀ * Q) * S * (Qᵀ * Q) := by rw [← hQSQ]; simp only [Matrix.mul_assoc]
      _ = S := by rw [hQT_Q, Matrix.one_mul, Matrix.mul_one]
  have hQ_inner (u v : EuclideanSpace ℝ (Fin K)) :
      ⟪Q.toEuclideanLin u, Q.toEuclideanLin v⟫ = ⟪u, v⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply, hQT_Q,
      toEuclideanLin_one_apply]
  have hQT_Q_vec (x : EuclideanSpace ℝ (Fin K)) :
      Qᵀ.toEuclideanLin (Q.toEuclideanLin x) = x := by
    rw [← toEuclideanLin_mul_apply, hQT_Q, toEuclideanLin_one_apply]
  have hmap_Z :
      (multivariateGaussian μ S).map (fun x ↦ Q.toEuclideanLin x) = multivariateGaussian ν D := by
    simpa [ν, hQSQ] using
      TauCeti.Probability.map_affine_multivariateGaussian μ hS.posSemidef Q 0
  have hD_psd : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ (hS.eigenvalues_pos k).le
  have hmap_Z_inv :
      (multivariateGaussian ν D).map (fun z ↦ Qᵀ.toEuclideanLin z) =
        multivariateGaussian μ S := by
    have hν : Qᵀ.toEuclideanLin ν = μ := by simp [ν, hQT_Q_vec]
    simpa [hν, hQTDQ] using
      TauCeti.Probability.map_affine_multivariateGaussian ν hD_psd Qᵀ 0
  let s : Fin K → ℝ := fun k ↦ √(d k)
  let Sh : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal s
  let η : EuclideanSpace ℝ (Fin K) := (Matrix.diagonal fun k ↦ (s k)⁻¹).toEuclideanLin ν
  have hs_pos (k : Fin K) : 0 < s k := Real.sqrt_pos.mpr (hS.eigenvalues_pos k)
  have hSh_eta : Sh.toEuclideanLin η = ν := by
    rw [← toEuclideanLin_mul_apply]
    have hmul : Sh * Matrix.diagonal (fun k ↦ (s k)⁻¹) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Sh, mul_inv_cancel₀ (hs_pos i).ne']
      · simp [Sh, hij]
    rw [hmul, toEuclideanLin_one_apply]
  have hSh_D : Sh * Shᵀ = D := by
    rw [Matrix.diagonal_transpose]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Sh, D, s] using Real.mul_self_sqrt (hS.eigenvalues_pos i).le
    · simp [Sh, D, hij]
  have hmap_W :
      (multivariateGaussian η 1).map (fun w ↦ Sh.toEuclideanLin w) =
        multivariateGaussian ν D := by
    simpa [hSh_eta, hSh_D] using
      TauCeti.Probability.map_affine_multivariateGaussian η Matrix.PosSemidef.one Sh 0
  have hcontQ : Continuous Q.toEuclideanLin := continuous_toEuclideanLin Q
  have hcontQT : Continuous Qᵀ.toEuclideanLin := continuous_toEuclideanLin Qᵀ
  have hcontSh : Continuous Sh.toEuclideanLin := continuous_toEuclideanLin Sh
  have hf_diff : Differentiable ℝ f :=
    Q.toEuclideanLin.toContinuousLinearMap.differentiable.comp
      (hg_diff.comp Qᵀ.toEuclideanLin.toContinuousLinearMap.differentiable)
  have hf_mem : MemLp f 2 (multivariateGaussian ν D) := by
    have hcomp : f ∘ (fun x ↦ Q.toEuclideanLin x) = Q.toEuclideanLin ∘ g := by
      funext x; simp [f, hQT_Q_vec]
    have hgQ : MemLp (f ∘ fun x ↦ Q.toEuclideanLin x) 2 (multivariateGaussian μ S) := by
      rw [hcomp]; exact Q.toEuclideanLin.toContinuousLinearMap.comp_memLp' hg_mem
    exact hmap_Z ▸ (memLp_map_measure_iff hf_diff.continuous.aestronglyMeasurable
      hcontQ.measurable.aemeasurable).mpr hgQ
  have hf_jac_int (k : Fin K) :
      Integrable (fun z ↦ jacobianMatrix f z k k) (multivariateGaussian ν D) := by
    have hjac_eq (z : EuclideanSpace ℝ (Fin K)) : jacobianMatrix f z k k =
        ∑ b : Fin K, ∑ a : Fin K,
          Q k a * jacobianMatrix g (Qᵀ.toEuclideanLin z) a b * Q k b := by
      have h := congrFun (congrFun (fderiv_comp_orthogonal Q hg_diff z) k) k
      simpa only [f, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] using h
    simp_rw [hjac_eq]
    refine integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ ?_
    have hga : Integrable (fun x ↦ jacobianMatrix g x a b)
        ((multivariateGaussian ν D).map (fun z ↦ Qᵀ.toEuclideanLin z)) :=
      hmap_Z_inv.symm ▸ hg_jac a b
    have hcomp_int :=
      (integrable_map_measure hga.aestronglyMeasurable hcontQT.measurable.aemeasurable).mp hga
    simpa [mul_assoc] using (hcomp_int.const_mul (Q k a)).mul_const (Q k b)
  let γ₁ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian η 1
  have hν_sub : MemLp (fun z : EuclideanSpace ℝ (Fin K) ↦ z - ν) 2 (multivariateGaussian ν D) :=
    IsGaussian.memLp_two_id.sub (memLp_const ν)
  have hη_sub : MemLp (fun w : EuclideanSpace ℝ (Fin K) ↦ w - η) 2 γ₁ :=
    IsGaussian.memLp_two_id.sub (memLp_const η)
  have hstep1 : ∫ x, ⟪x - μ, g x⟫ ∂(multivariateGaussian μ S) =
      ∫ z, ⟪z - ν, f z⟫ ∂(multivariateGaussian ν D) := by
    have heq : (fun x ↦ ⟪x - μ, g x⟫) =
        fun x ↦ ⟪Q.toEuclideanLin x - ν, f (Q.toEuclideanLin x)⟫ := funext fun x ↦ by
      rw [show Q.toEuclideanLin x - ν = Q.toEuclideanLin (x - μ) by simp [ν, map_sub],
        show f (Q.toEuclideanLin x) = Q.toEuclideanLin (g x) by simp [f, hQT_Q_vec], hQ_inner]
    have hint_map := hmap_Z ▸ memLp_integrable_inner hν_sub hf_mem
    rw [heq, ← hmap_Z, integral_map hcontQ.measurable.aemeasurable hint_map.aestronglyMeasurable]
  have hstep2 : ∫ z, ⟪z - ν, f z⟫ ∂(multivariateGaussian ν D) =
      ∫ w, ⟪Sh.toEuclideanLin w - ν, f (Sh.toEuclideanLin w)⟫ ∂γ₁ := by
    have hint_map := hmap_W ▸ memLp_integrable_inner hν_sub hf_mem
    rw [← hmap_W, integral_map hcontSh.measurable.aemeasurable hint_map.aestronglyMeasurable]
  have hf_w : MemLp (fun w ↦ f (Sh.toEuclideanLin w)) 2 γ₁ :=
    (memLp_map_measure_iff hf_diff.continuous.aestronglyMeasurable
      hcontSh.measurable.aemeasurable).mp (hmap_W ▸ hf_mem)
  have hcoord_ibp (k : Fin K) :
      ∫ w : EuclideanSpace ℝ (Fin K), (w k - η k) * f (Sh.toEuclideanLin w) k ∂γ₁ =
        ∫ w : EuclideanSpace ℝ (Fin K), s k * jacobianMatrix f (Sh.toEuclideanLin w) k k ∂γ₁ := by
    let hk : EuclideanSpace ℝ (Fin K) → ℝ := fun w ↦ f (Sh.toEuclideanLin w) k
    have hhk_diff : Differentiable ℝ hk := (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp
      (hf_diff.comp Sh.toEuclideanLin.toContinuousLinearMap.differentiable)
    have hxf : Integrable (fun w ↦ (w k - η k) * hk w) γ₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hη_sub).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hf_w)
    have hdf_eq (w : EuclideanSpace ℝ (Fin K)) :
        fderiv ℝ hk w (EuclideanSpace.single k 1) =
          s k * jacobianMatrix f (Sh.toEuclideanLin w) k k := by
      let LSh := Sh.toEuclideanLin.toContinuousLinearMap
      have hcomp : HasFDerivAt hk
          (((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ f (Sh.toEuclideanLin w))).comp LSh) w :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (Sh.toEuclideanLin w)
          (hf_diff _).hasFDerivAt).comp w LSh.hasFDerivAt
      have hLSh : LSh (EuclideanSpace.single k 1) = s k • EuclideanSpace.single k (1 : ℝ) := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [LSh, Sh, Matrix.toLpLin_apply]
        · simp [LSh, Sh, Matrix.toLpLin_apply, hjk]
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, hLSh, map_smul,
        smul_eq_mul]
      rw [jacobianMatrix_apply,
        fderiv_coord_apply hf_diff (Sh.toEuclideanLin w) (EuclideanSpace.single k 1) k]
    have hdf_int : Integrable (fun w ↦ fderiv ℝ hk w (EuclideanSpace.single k 1)) γ₁ := by
      simp_rw [hdf_eq]; have hi := hmap_W ▸ (hf_jac_int k)
      exact ((integrable_map_measure hi.aestronglyMeasurable
        hcontSh.measurable.aemeasurable).mp hi).const_mul (s k)
    simpa [hk, hdf_eq] using
      PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian
        η hk k hhk_diff hxf hdf_int
  have hstep3 : ∫ w, ⟪Sh.toEuclideanLin w - ν, f (Sh.toEuclideanLin w)⟫ ∂γ₁ =
      ∫ z, (D * jacobianMatrix f z).trace ∂(multivariateGaussian ν D) := by
    have hexpand (w : EuclideanSpace ℝ (Fin K)) :
        ⟪Sh.toEuclideanLin w - ν, f (Sh.toEuclideanLin w)⟫ =
          ∑ k : Fin K, s k * ((w k - η k) * f (Sh.toEuclideanLin w) k) := by
      rw [← hSh_eta, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Sh]; ring
    have hterm_int (k : Fin K) :
        Integrable (fun w ↦ s k * ((w k - η k) * f (Sh.toEuclideanLin w) k)) γ₁ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hη_sub).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hf_w)).const_mul (s k)
    simp_rw [hexpand]; rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    have hsum : ∑ k : Fin K, ∫ w, s k * ((w k - η k) * f (Sh.toEuclideanLin w) k) ∂γ₁ =
        ∑ k : Fin K, ∫ z, d k * jacobianMatrix f z k k ∂(multivariateGaussian ν D) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, hcoord_ibp k, ← integral_const_mul]
      have hss : (fun w ↦ s k * (s k * jacobianMatrix f (Sh.toEuclideanLin w) k k)) =
          fun w ↦ d k * jacobianMatrix f (Sh.toEuclideanLin w) k k := funext fun w ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hS.eigenvalues_pos k).le]
      have hi := hmap_W ▸ (hf_jac_int k).const_mul (d k)
      rw [hss, ← hmap_W, integral_map hcontSh.measurable.aemeasurable hi.aestronglyMeasurable]
    rw [hsum, ← integral_finsetSum Finset.univ fun k _ ↦ (hf_jac_int k).const_mul (d k)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [D, Matrix.trace, Matrix.diagonal_mul])
  have hstep4 : ∫ z, (D * jacobianMatrix f z).trace ∂(multivariateGaussian ν D) =
      ∫ x, (S * jacobianMatrix g x).trace ∂(multivariateGaussian μ S) := by
    have htr (x : EuclideanSpace ℝ (Fin K)) :
        (D * jacobianMatrix f (Q.toEuclideanLin x)).trace = (S * jacobianMatrix g x).trace := by
      have hfc := fderiv_comp_orthogonal Q hg_diff (Q.toEuclideanLin x)
      simp only [f, hQT_Q_vec] at hfc ⊢
      rw [hfc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (D * Q * jacobianMatrix g x) Qᵀ]
      simp only [← Matrix.mul_assoc, hQTDQ]
    have hmeas :
        Integrable (fun z ↦ (D * jacobianMatrix f z).trace) (multivariateGaussian ν D) := by
      simp_rw [show ∀ z,
          (D * jacobianMatrix f z).trace = ∑ k : Fin K, d k * jacobianMatrix f z k k
        from fun z ↦ by simp [D, Matrix.trace, Matrix.diagonal_mul]]
      exact integrable_finsetSum Finset.univ fun k _ ↦ (hf_jac_int k).const_mul (d k)
    rw [← hmap_Z,
      integral_map hcontQ.measurable.aemeasurable (hmap_Z ▸ hmeas).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ htr)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- `‖x - τ‖ ^ 2` is integrable under `multivariateGaussian τ S`. -/
theorem integrable_sq_norm_sub_multivariateGaussian {K : ℕ}
    {S : Matrix (Fin K) (Fin K) ℝ} (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ ‖x - τ‖ ^ 2) (multivariateGaussian τ S) := by
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin K) ↦ x - τ) 2 (multivariateGaussian τ S) :=
    IsGaussian.memLp_two_id.sub (memLp_const τ)
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem

/-- **Lemma 1 (SURE Risk Identity, `eq:risk`)**: for `X ~ N(μ, S)` with `S` positive definite,
differentiable `g ∈ L²(N(μ, S))` with integrable Jacobian entries,
`gaussianRisk S (fun x ↦ x - g x) μ = S.trace + ∫ x, (‖g x‖ ^ 2 - 2 * (S * J_g(x)).trace)`. -/
theorem sure_risk_identity {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg_diff : Differentiable ℝ g)
    (hg_mem : MemLp g 2 (multivariateGaussian μ S))
    (hg_jac : ∀ i j : Fin K,
      Integrable (fun x ↦ jacobianMatrix g x i j) (multivariateGaussian μ S)) :
    gaussianRisk S (fun x ↦ x - g x) μ =
      S.trace +
        ∫ x, (‖g x‖ ^ 2 - 2 * (S * jacobianMatrix g x).trace) ∂(multivariateGaussian μ S) := by
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian μ S
  have hsub_mem : MemLp (fun x : EuclideanSpace ℝ (Fin K) ↦ x - μ) 2 γ :=
    IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hsub_int : Integrable (fun x ↦ ‖x - μ‖ ^ 2) γ :=
    integrable_sq_norm_sub_multivariateGaussian μ
  have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).1 hg_mem
  have hcross_int : Integrable (fun x ↦ ⟪x - μ, g x⟫) γ := memLp_integrable_inner hsub_mem hg_mem
  have htr_int := integrable_trace_mul_jacobian S γ hg_jac
  have hexpand (x : EuclideanSpace ℝ (Fin K)) :
      ‖(x - g x) - μ‖ ^ 2 = ‖x - μ‖ ^ 2 - 2 * ⟪x - μ, g x⟫ + ‖g x‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real]
  rw [gaussianRisk_def]; simp_rw [hexpand]
  rw [integral_add (f := fun x ↦ ‖x - μ‖ ^ 2 - 2 * ⟪x - μ, g x⟫) (g := fun x ↦ ‖g x‖ ^ 2)
      (hsub_int.sub (hcross_int.const_mul 2)) hg_sq_int,
    integral_sub (f := fun x ↦ ‖x - μ‖ ^ 2) (g := fun x ↦ 2 * ⟪x - μ, g x⟫)
      hsub_int (hcross_int.const_mul 2),
    integral_const_mul,
    show ∫ x, ‖x - μ‖ ^ 2 ∂γ = S.trace from by
      simpa [gaussianRisk_def] using gaussianRisk_id hS.posSemidef μ,
    integral_inner_sub_eq_integral_trace_mul_jacobian hS μ hg_diff hg_mem hg_jac,
    integral_sub (f := fun x ↦ ‖g x‖ ^ 2) (g := fun x ↦ 2 * (S * jacobianMatrix g x).trace)
      hg_sq_int (htr_int.const_mul 2),
    integral_const_mul]
  ring

/-- **Unbiasedness of SURE (`eq:SURE`)**: `E[sureEstimate S g X] = gaussianRisk S (x - g x) μ`. -/
theorem sure_unbiased {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg_diff : Differentiable ℝ g)
    (hg_mem : MemLp g 2 (multivariateGaussian μ S))
    (hg_jac : ∀ i j : Fin K,
      Integrable (fun x ↦ jacobianMatrix g x i j) (multivariateGaussian μ S)) :
    ∫ x, sureEstimate S g x ∂(multivariateGaussian μ S) = gaussianRisk S (fun x ↦ x - g x) μ := by
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian μ S
  have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).1 hg_mem
  have hdiff_int : Integrable (fun x ↦ ‖g x‖ ^ 2 - 2 * (S * jacobianMatrix g x).trace) γ :=
    hg_sq_int.sub ((integrable_trace_mul_jacobian S γ hg_jac).const_mul 2)
  simp_rw [sureEstimate_def, add_sub_assoc]
  rw [integral_add (f := fun _ ↦ S.trace)
      (g := fun x ↦ ‖g x‖ ^ 2 - 2 * (S * jacobianMatrix g x).trace)
      (integrable_const S.trace) hdiff_int,
    integral_const, probReal_univ, one_smul, ← sure_risk_identity hS μ hg_diff hg_mem hg_jac]

/-- Specialization of Lemma 1 to the trial covariance matrix (`eq:opt-prob-enhanced`). -/
theorem enhanced_risk_objective_eq {K : ℕ} {V n : Fin (K + 1) → ℝ}
    (hV0 : 0 ≤ V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ) (hn : ∀ k : Fin (K + 1), 0 < n k)
    (τ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg_diff : Differentiable ℝ g)
    (hg_mem : MemLp g 2 (multivariateGaussian τ (trialCovMatrix V n)))
    (hg_jac : ∀ i j : Fin K,
      Integrable (fun x ↦ jacobianMatrix g x i j) (multivariateGaussian τ (trialCovMatrix V n))) :
    gaussianRisk (trialCovMatrix V n) (fun x ↦ x - g x) τ =
      (K : ℝ) * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ +
        ∫ x, (‖g x‖ ^ 2 - 2 * (trialCovMatrix V n * jacobianMatrix g x).trace)
          ∂(multivariateGaussian τ (trialCovMatrix V n)) := by
  rw [sure_risk_identity (posDef_trialCovMatrix hV0 hVpos hn) τ hg_diff hg_mem hg_jac,
    trace_trialCovMatrix]

/-- Closed-form SURE evaluation for linear shrinkage `g(y) = lam • y`. -/
theorem sureEstimate_linearShrinkage {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    sureEstimate S (fun y ↦ lam • y) x = S.trace + lam ^ 2 * ‖x‖ ^ 2 - 2 * lam * S.trace := by
  have hjac : jacobianMatrix (fun y ↦ lam • y) x = lam • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext i j
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ lam * y i)
        (lam • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul lam)
    rw [jacobianMatrix_apply]
    change
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin K) ↦ lam * y i) x (EuclideanSpace.single j 1) = _
    rw [hd.fderiv]; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [sureEstimate_def, hjac, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- For nonzero `x`, `S.trace / ‖x‖ ^ 2` globally minimizes `lam ↦ sureEstimate S (lam • ·) x`. -/
theorem linearShrinkage_sure_min {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ≠ 0) :
    IsMinOn (fun lam : ℝ ↦ sureEstimate S (fun y ↦ lam • y) x) Set.univ (S.trace / ‖x‖ ^ 2) := by
  rw [isMinOn_univ_iff]; intro lam
  rw [sureEstimate_linearShrinkage, sureEstimate_linearShrinkage]
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hdiff : S.trace + lam ^ 2 * ‖x‖ ^ 2 - 2 * lam * S.trace -
        (S.trace + (S.trace / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 - 2 * (S.trace / ‖x‖ ^ 2) * S.trace) =
      ‖x‖ ^ 2 * (lam - S.trace / ‖x‖ ^ 2) ^ 2 := by field_simp [hn2]; ring
  nlinarith [sq_nonneg ‖x‖, sq_nonneg (lam - S.trace / ‖x‖ ^ 2)]

end SureLemma

end Papers.arxiv_2602_07404

end
