module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.LinearBVP

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Eigenpair Branch Existence and Appendix C Eigenvalue Sensitivity

Unconditional existence of a smooth local branch of transverse primal eigenpairs
$(\lambda(\tilde{\mathcal{F}}), 0, Y_{\tilde{\mathcal{F}}}, \Theta_{\tilde{\mathcal{F}}})$
through any critical Hopf eigenpair with $\mathcal{N} \neq 0$ and $S_{1,0}(i\omega_c) \neq 0$,
yielding $\beta = \mathrm{d}\lambda / \mathrm{d}\tilde{\mathcal{F}}|_{\tilde{\mathcal{F}}_c}$.

## Main declarations

* `Papers.arxiv_2605_14702.exists_eigenbranch_deriv_eq_landauBeta`: smooth eigenbranch
  existence and Appendix C consistency identity under standard Lean axioms.

## Source correspondence

* Appendix C (`sec:consistency`) of `manuscript.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

open scoped Matrix.Norms.Operator ContDiff Topology

/-! ### Section 1: Matrix Helpers and Smoothness of Shooting Determinants -/

private noncomputable def matEntryCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (i j : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ →L[𝕜] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by
      simp only [LinearMap.coe_mk, one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j

private noncomputable def toMatrixCLM : (Fin 4 → Fin 4 → ℂ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 4
    fun M ↦ by
      change ‖Matrix.of M‖ ≤ 4 * ‖M‖
      have h4 : ∑ _ : Fin 4, ‖M‖₊ ≤ 4 * ‖M‖₊ := by simp [Finset.sum_const, nsmul_eq_mul]
      have hle : (Finset.univ.sup fun i : Fin 4 ↦ ∑ j : Fin 4, ‖M i j‖₊) ≤ 4 * ‖M‖₊ :=
        Finset.sup_le fun i _ ↦ (Finset.sum_le_sum fun j _ ↦
          (nnNorm_le_pi_nnNorm (M i) j).trans (nnNorm_le_pi_nnNorm M i)).trans h4
      rw [Matrix.linfty_opNorm_def]
      simpa [NNReal.coe_mul, NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr hle

private noncomputable def mulVecCLM (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.mkContinuous
    { toFun := Matrix.mulVec M, map_add' := Matrix.mulVec_add M
      map_smul' := fun c v ↦ by
        ext i; simp only [Pi.smul_apply, Complex.real_smul, Matrix.mulVec_smul]; rfl }
    ‖M‖ (Matrix.linfty_opNorm_mulVec M)

private theorem isBoundedBilinearMap_mulVec :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin 4) (Fin 4) ℂ × (Fin 4 → ℂ) ↦ Matrix.mulVec p.1 p.2) where
  add_left := Matrix.add_mulVec
  smul_left c M v := by
    ext i; simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Complex.real_smul,
      Matrix.smul_apply, Finset.mul_sum, mul_assoc]
  add_right := Matrix.mulVec_add
  smul_right c M v := by
    ext i; simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Complex.real_smul,
      Finset.mul_sum, mul_left_comm]
  bound := ⟨1, one_pos, fun M v ↦ by simpa using Matrix.linfty_opNorm_mulVec M v⟩

private theorem continuous_mulVec {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 4) (Fin 4) ℂ} {v : X → Fin 4 → ℂ}
    (hM : @Continuous X (Matrix (Fin 4) (Fin 4) ℂ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace M)
    (hv : Continuous v) : Continuous fun x ↦ Matrix.mulVec (M x) (v x) :=
  isBoundedBilinearMap_mulVec.continuous.comp (hM.prodMk hv)

private noncomputable def transverseMatC0 (kt2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1; 0, -(kt2 : ℂ), (kt2 : ℂ), 0]

private noncomputable def transverseMatC1 (kt1 kt2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, ((1 - kt2 / kt1 : ℝ) : ℂ) / (kt2 : ℂ);
     0, 0, 0, 0; 0, -((1 - kt2 / kt1 : ℝ) : ℂ), ((1 - 2 * kt2 / kt1 : ℝ) : ℂ), 0]

private noncomputable def transverseMatC2 (kt1 kt2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, ((-(1 - kt2 / kt1) / kt1 : ℝ) : ℂ), 0]

private noncomputable def transverseMatCmu (kt2 gt3 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; (kt2 : ℂ)⁻¹, 0, 0, 0; 0, 0, 0, 0; 0, 0, (gt3 : ℂ), 0]

private theorem transverseMatrix_eq_poly {kt1 kt2 gt3 : ℝ} (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0)
    (F : ℝ) (μ : ℂ) :
    transverseMatrix kt2 gt3 (1 - F / kt1) F μ = transverseMatC0 kt2 +
      (F : ℂ) • transverseMatC1 kt1 kt2 + ((F ^ 2 : ℝ) : ℂ) • transverseMatC2 kt1 kt2 +
      μ • transverseMatCmu kt2 gt3 := by
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  ext i j; rw [transverseMatrix_def]; fin_cases i <;> fin_cases j <;>
    simp [transverseMatC0, transverseMatC1, transverseMatC2, transverseMatCmu, anisoMu_def] <;>
    field_simp [hkt1_c, hkt2_c] <;> ring

private theorem transverseMatrix_mu_eq {kt2 gt3 nu Fc : ℝ} (μ : ℂ) :
    transverseMatrix kt2 gt3 nu Fc μ =
      transverseMatrix kt2 gt3 nu Fc 0 + μ • transverseMatCmu kt2 gt3 := by
  ext i j; rw [transverseMatrix_def, transverseMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [transverseMatCmu, div_eq_mul_inv]; ring

private theorem contDiff_shootingEntry {kt1 kt2 gt3 : ℝ} (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0)
    (a b : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : ℝ × ℂ ↦ shootingMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2 a b) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : ℝ × ℂ ↦ transverseMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2) := by
    rw [show (fun p : ℝ × ℂ ↦ transverseMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2) = fun p ↦
        transverseMatC0 kt2 + (p.1 : ℂ) • transverseMatC1 kt1 kt2 +
          ((p.1 ^ 2 : ℝ) : ℂ) • transverseMatC2 kt1 kt2 + p.2 • transverseMatCmu kt2 gt3 from
      funext fun p ↦ transverseMatrix_eq_poly hkt1 hkt2 p.1 p.2]
    exact (((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).smul
      contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.pow 2)).smul
      contDiff_const)).add (contDiff_snd.smul contDiff_const))
  have hEntry (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℂ ↦
      NormedSpace.exp (transverseMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2) i j) :=
    (matEntryCLM ℝ i j).contDiff.comp ((NormedSpace.contDiff_exp ℝ).comp hA)
  have hnu : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℂ ↦ ((1 - p.1 / kt1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_fst.div_const kt1))
  simp_rw [shootingMatrix_def]; fin_cases a <;> fin_cases b <;> dsimp
  · exact (hEntry 1 1).sub (hnu.mul (hEntry 2 1))
  · exact (hEntry 1 3).sub (hnu.mul (hEntry 2 3))
  · exact hEntry 3 1
  · exact hEntry 3 3

private theorem contDiff_shootingDet {kt1 kt2 gt3 : ℝ} (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : ℝ × ℂ ↦ (shootingMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2).det) := by
  simp_rw [Matrix.det_fin_two]
  exact ((contDiff_shootingEntry hkt1 hkt2 0 0).mul (contDiff_shootingEntry hkt1 hkt2 1 1)).sub
    ((contDiff_shootingEntry hkt1 hkt2 0 1).mul (contDiff_shootingEntry hkt1 hkt2 1 0))

private theorem differentiable_shootingDet_mu (kt2 gt3 nu Fc : ℝ) :
    Differentiable ℂ (fun μ : ℂ ↦ (shootingMatrix kt2 gt3 nu Fc μ).det) := by
  have hA : ContDiff ℂ (⊤ : ℕ∞ω) (fun μ : ℂ ↦ transverseMatrix kt2 gt3 nu Fc μ) := by
    rw [show (fun μ : ℂ ↦ transverseMatrix kt2 gt3 nu Fc μ) =
      fun μ ↦ transverseMatrix kt2 gt3 nu Fc 0 + μ • transverseMatCmu kt2 gt3 from
      funext transverseMatrix_mu_eq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hEntry (i j : Fin 4) : ContDiff ℂ (⊤ : ℕ∞ω)
      (fun μ : ℂ ↦ NormedSpace.exp (transverseMatrix kt2 gt3 nu Fc μ) i j) :=
    (matEntryCLM ℂ i j).contDiff.comp ((NormedSpace.contDiff_exp ℂ).comp hA)
  simp_rw [Matrix.det_fin_two, shootingMatrix_def]
  exact ((((hEntry 1 1).sub (contDiff_const.mul (hEntry 2 1))).mul (hEntry 3 3)).sub
    (((hEntry 1 3).sub (contDiff_const.mul (hEntry 2 3))).mul (hEntry 3 1))).differentiable
      (by decide)

private theorem shooting_cofactor_eval (kt2 gt3 nu Fc : ℝ) (μ : ℂ) :
    let A := transverseMatrix kt2 gt3 nu Fc μ
    let S := shootingMatrix kt2 gt3 nu Fc μ
    let v : Fin 4 → ℂ := ![0, S 1 1, 0, -(S 1 0)]
    Matrix.mulVec (NormedSpace.exp A) v 1 - (nu : ℂ) * Matrix.mulVec (NormedSpace.exp A) v 2 =
        S.det ∧
      Matrix.mulVec (NormedSpace.exp A) v 3 = 0 :=
  ⟨by simp [shootingMatrix_def, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring,
   by simp [shootingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩

/-! ### Section 2: Matrix-Exponential ODE, Duhamel Integrator, and Variation Formula -/

private theorem exp_mul_exp_neg (A : Matrix (Fin 4) (Fin 4) ℂ) (u s : ℝ) :
    NormedSpace.exp (u • A) * NormedSpace.exp ((-s) • A) = NormedSpace.exp ((u - s) • A) := by
  have h := (NormedSpace.exp_add_smul A u (-s)).symm; rwa [← sub_eq_add_neg] at h

private theorem hasDerivAt_exp_smul_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (u : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) ((A * NormedSpace.exp (u • A)) i j) u :=
  (matEntryCLM ℝ i j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' A u)

private theorem hasDerivAt_exp_smul_entry_right (A : Matrix (Fin 4) (Fin 4) ℂ) (u : ℝ)
    (i j : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (u • A) * A) i j) u := by
  rw [← ((Commute.refl A).smul_right u).exp_right.eq]; exact hasDerivAt_exp_smul_entry A u i j

private theorem hasDerivAt_mulVec_entry {A : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {A₀ A₁ : Matrix (Fin 4) (Fin 4) ℂ} {v : ℝ → Fin 4 → ℂ} {v₀ v₁ : Fin 4 → ℂ} {t₀ : ℝ}
    (hA0 : A t₀ = A₀) (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A₁ i j) t₀)
    (hv0 : v t₀ = v₀) (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v₁ j) t₀) (i : Fin 4) :
    HasDerivAt (fun t ↦ Matrix.mulVec (A t) (v t) i)
      (Matrix.mulVec A₁ v₀ i + Matrix.mulVec A₀ v₁ i) t₀ := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hA i j).mul (hv j)
  rw [show (fun t ↦ Matrix.mulVec (A t) (v t) i) = fun t ↦ ∑ j : Fin 4, A t i j * v t j from
    funext fun t ↦ by simp [Matrix.mulVec, dotProduct]]
  refine hsum.congr_deriv ?_; rw [Finset.sum_add_distrib, hA0, hv0]; simp [Matrix.mulVec,
    dotProduct]

private theorem hasDerivAt_exp_smul_mulVec_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ)
    (u : ℝ) (i : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ Matrix.mulVec (NormedSpace.exp (s • A)) v i)
      (Matrix.mulVec A (Matrix.mulVec (NormedSpace.exp (u • A)) v) i) u := by
  refine (hasDerivAt_mulVec_entry rfl (hasDerivAt_exp_smul_entry A u) rfl
    (fun j ↦ hasDerivAt_const u (v j)) i).congr_deriv ?_
  change Matrix.mulVec (A * NormedSpace.exp (u • A)) v i + Matrix.mulVec _ 0 i = _
  rw [Matrix.mulVec_zero, Pi.zero_apply, add_zero, ← Matrix.mulVec_mulVec]

private theorem hasDerivAt_duhamelSol_entry (A : Matrix (Fin 4) (Fin 4) ℂ) {rhs : ℝ → (Fin 4 → ℂ)}
    (hrhs : Continuous rhs) (z0 : Fin 4 → ℂ) (u : ℝ) (i : Fin 4) :
    HasDerivAt (fun s ↦ duhamelSol A rhs z0 s i)
      ((Matrix.mulVec A (duhamelSol A rhs z0 u) + rhs u) i) u := by
  let I : ℝ → (Fin 4 → ℂ) := fun s ↦
    z0 + ∫ ζ in (0 : ℝ)..s, Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ)
  have hI_cont : Continuous (fun ζ : ℝ ↦ Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ)) :=
    continuous_mulVec (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)) hrhs
  have hI_deriv : HasDerivAt I (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u)) u := by
    simpa [I] using (hI_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add z0
  have hI_comp (j : Fin 4) :
      HasDerivAt (fun s ↦ I s j) (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u) j) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt
      u hI_deriv
  have hd := hasDerivAt_mulVec_entry (A := fun s ↦ NormedSpace.exp (s • A)) rfl
    (hasDerivAt_exp_smul_entry A u) rfl hI_comp i
  rw [show (fun s ↦ Matrix.mulVec (NormedSpace.exp (s • A)) (I s) i) =
      fun s ↦ duhamelSol A rhs z0 s i from funext fun s ↦ by simp [duhamelSol_def, I]] at hd
  refine hd.congr_deriv ?_
  have hinv : NormedSpace.exp (u • A) * NormedSpace.exp ((-u) • A) = 1 := by
    rw [exp_mul_exp_neg, sub_self, zero_smul, NormedSpace.exp_zero]
  change Matrix.mulVec (A * NormedSpace.exp (u • A)) (I u) i +
    Matrix.mulVec (NormedSpace.exp (u • A)) (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u)) i =
      _
  rw [← Matrix.mulVec_mulVec, ← duhamelSol_def, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl

private theorem contDiff_two_of_deriv {f g h : ℝ → ℂ} (hf : ∀ u, HasDerivAt f (g u) u)
    (hg : ∀ u, HasDerivAt g (h u) u) (hh : Continuous h) : ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hf u).differentiableAt, fun h0 ↦ by simp at h0, ?_⟩
  rw [show deriv f = g from funext fun u ↦ (hf u).deriv, contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hg u).differentiableAt, by
    simpa only [show deriv g = h from funext fun u ↦ (hg u).deriv] using hh⟩

private theorem duhamelSol_transverse_ode {kt2 gt3 nu Fc : ℝ} (μ : ℂ) {rhs : ℝ → (Fin 4 → ℂ)}
    (hrhs : Continuous rhs) (hrhs0 : ∀ u, rhs u 0 = 0) (hrhs2 : ∀ u, rhs u 2 = 0)
    (z0 : Fin 4 → ℂ) :
    let A := transverseMatrix kt2 gt3 nu Fc μ
    let z := duhamelSol A rhs z0
    let y : ℝ → ℂ := fun u ↦ z u 0
    let θ : ℝ → ℂ := fun u ↦ z u 2
    ContDiff ℝ 2 y ∧ ContDiff ℝ 2 θ ∧ y 0 = z0 0 ∧ deriv y 0 = z0 1 ∧
      θ 0 = z0 2 ∧ deriv θ 0 = z0 3 ∧ (∀ u : ℝ, deriv y u = z u 1 ∧ deriv θ u = z u 3) ∧
      (∀ u : ℝ, iteratedDeriv 2 y u = (Matrix.mulVec A (z u) + rhs u) 1 ∧
        iteratedDeriv 2 θ u = (Matrix.mulVec A (z u) + rhs u) 3) := by
  intro A z y θ
  have hd (u : ℝ) (i : Fin 4) := hasDerivAt_duhamelSol_entry A hrhs z0 u i
  have hz_cont : Continuous z := continuous_pi_iff.mpr fun i ↦
    continuous_iff_continuousAt.mpr fun u ↦ (hd u i).continuousAt
  have hdy (u : ℝ) : HasDerivAt y (z u 1) u := by
    have h := hd u 0; change HasDerivAt y ((Matrix.mulVec A (z u) + rhs u) 0) u at h
    rwa [show (Matrix.mulVec A (z u) + rhs u) 0 = z u 1 by
      simp [A, transverseMatrix_def, dotProduct, Fin.sum_univ_four, hrhs0 u]] at h
  have hdθ (u : ℝ) : HasDerivAt θ (z u 3) u := by
    have h := hd u 2; change HasDerivAt θ ((Matrix.mulVec A (z u) + rhs u) 2) u at h
    rwa [show (Matrix.mulVec A (z u) + rhs u) 2 = z u 3 by
      simp [A, transverseMatrix_def, dotProduct, Fin.sum_univ_four, hrhs2 u]] at h
  have hc_rhs : Continuous (fun u ↦ Matrix.mulVec A (z u) + rhs u) :=
    ((mulVecCLM A).continuous.comp hz_cont).add hrhs
  have hdy_eq : deriv y = fun u ↦ z u 1 := funext fun u ↦ (hdy u).deriv
  have hdθ_eq : deriv θ = fun u ↦ z u 3 := funext fun u ↦ (hdθ u).deriv
  refine ⟨contDiff_two_of_deriv hdy (fun u ↦ hd u 1) ((continuous_apply 1).comp hc_rhs),
    contDiff_two_of_deriv hdθ (fun u ↦ hd u 3) ((continuous_apply 3).comp hc_rhs),
    by simp [y, z], by simp [hdy_eq, z], by simp [θ, z], by simp [hdθ_eq, z],
    fun u ↦ ⟨congrFun hdy_eq u, congrFun hdθ_eq u⟩, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdy_eq]; exact (hd u 1).deriv
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdθ_eq]; exact (hd u 3).deriv

private theorem transverse_homogeneous_ode_linearOpL {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) (μ : ℂ) (z0 : Fin 4 → ℂ) :
    let A := transverseMatrix kt2 gt3 nu Fc μ
    let z := fun u : ℝ ↦ Matrix.mulVec (NormedSpace.exp (u • A)) z0
    let y : ℝ → ℂ := fun u ↦ z u 0
    let θ : ℝ → ℂ := fun u ↦ z u 2
    ContDiff ℝ 2 y ∧ ContDiff ℝ 2 θ ∧ y 0 = z0 0 ∧ deriv y 0 = z0 1 ∧
      θ 0 = z0 2 ∧ deriv θ 0 = z0 3 ∧ (∀ u : ℝ, deriv y u = z u 1 ∧ deriv θ u = z u 3) ∧
      (∀ u : ℝ, iteratedDeriv 2 y u = Matrix.mulVec A (z u) 1 ∧
        iteratedDeriv 2 θ u = Matrix.mulVec A (z u) 3) ∧
      (∀ u : ℝ, ∀ i : Fin 3,
        linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u i = μ * mkProfile 0 y θ u i) := by
  intro A z y θ
  have hz_eq : z = duhamelSol A 0 z0 := by ext u i; simp [z, duhamelSol_def]
  obtain ⟨hy_cd, hθ_cd, hy0, hdy0, hθ0, hdθ0, hd1, hd2⟩ :=
    duhamelSol_transverse_ode (kt2 := kt2) (gt3 := gt3) (nu := nu) (Fc := Fc) μ
      continuous_zero (fun _ ↦ rfl) (fun _ ↦ rfl) z0
  rw [← hz_eq] at hy_cd hθ_cd hy0 hdy0 hθ0 hdθ0 hd1 hd2
  have hd2' (u : ℝ) : iteratedDeriv 2 y u = A.mulVec (z u) 1 ∧
      iteratedDeriv 2 θ u = A.mulVec (z u) 3 := by simpa using hd2 u
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  have hy_fun : (fun s ↦ mkProfile 0 y θ s 1) = y := funext (mkProfile_one 0 y θ)
  have hθ_fun : (fun s ↦ mkProfile 0 y θ s 2) = θ := funext (mkProfile_two 0 y θ)
  refine ⟨hy_cd, hθ_cd, hy0, hdy0, hθ0, hdθ0, hd1, hd2', fun u i ↦ ?_⟩
  fin_cases i
  · simp [mkProfile_zero]
  · change linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u 1 = μ * mkProfile 0 y θ u 1
    have hrow1 : Matrix.mulVec A (z u) 1 =
        (μ / (kt2 : ℂ)) * z u 0 + ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)) * z u 3 := by
      simp [A, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [linearOpL_one, hy_fun, hθ_fun, mkProfile_one, (hd2' u).1, (hd1 u).2, hrow1]
    field_simp [hkt2_c]; ring
  · change linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u 2 = μ * mkProfile 0 y θ u 2
    have hrow3 : Matrix.mulVec A (z u) 3 = -((anisoMu kt2 nu Fc : ℂ) * z u 1) +
        ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + (gt3 : ℂ) * μ) * z u 2 := by
      simp [A, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [linearOpL_two, hy_fun, hθ_fun, mkProfile_two, (hd2' u).2, (hd1 u).1, hrow3]
    field_simp [hgt3_c]; ring

private theorem hasDerivAt_exp_smul_mulVec_param
    {A : ℝ → Matrix (Fin 4) (Fin 4) ℂ} {A₀ A₁ : Matrix (Fin 4) (Fin 4) ℂ}
    {v : ℝ → (Fin 4 → ℂ)} {v₀ v₁ : Fin 4 → ℂ} {t₀ : ℝ}
    (hA0 : A t₀ = A₀) (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A₁ i j) t₀)
    (hv0 : v t₀ = v₀) (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v₁ j) t₀) (u : ℝ) (i : Fin 4) :
    HasDerivAt (fun t ↦ Matrix.mulVec (NormedSpace.exp (u • A t)) (v t) i)
      (duhamelSol A₀ (fun s ↦ Matrix.mulVec A₁ (Matrix.mulVec (NormedSpace.exp (s • A₀)) v₀))
        v₁ u i) t₀ := by
  let Φ : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
    fun p ↦ Matrix.mulVec (NormedSpace.exp (u • toMatrixCLM p.1)) p.2
  have hE_cd : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : (Fin 4 → Fin 4 → ℂ) × (Fin 4 → ℂ) ↦
        NormedSpace.exp (u • toMatrixCLM p.1)) :=
    (NormedSpace.contDiff_exp ℝ).comp
      ((contDiff_const (c := u)).smul (toMatrixCLM.contDiff.comp contDiff_fst))
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞ω) Φ :=
    isBoundedBilinearMap_mulVec.contDiff.comp (hE_cd.prodMk contDiff_snd)
  have hΦ_deriv := hΦ_cd.differentiable (by decide) (fun i j ↦ A₀ i j, v₀) |>.hasFDerivAt
  have hA_full : HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A₁ i j) t₀ := by
    simpa using
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hA i j).hasFDerivAt).hasDerivAt
  have hv_full : HasDerivAt v v₁ t₀ := by
    simpa using (hasFDerivAt_pi.mpr fun j ↦ (hv j).hasFDerivAt).hasDerivAt
  have hgen : HasDerivAt (fun t ↦ Φ (fun i j ↦ A t i j, v t) i)
      (fderiv ℝ Φ (fun i j ↦ A₀ i j, v₀) (fun i j ↦ A₁ i j, v₁) i) t₀ := by
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (fun i j ↦ A₀ i j, v₀)) (fun i j ↦ A t₀ i j, v t₀) := by
      rw [hA0, hv0]; exact hΦ_deriv.congr_fderiv hΦ_deriv.fderiv.symm
    have hp : HasDerivAt (fun t ↦ (fun i j ↦ A t i j, v t)) (fun i j ↦ A₁ i j, v₁) t₀ := by
      simpa using (hA_full.hasFDerivAt.prodMk hv_full.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
        t₀ (hΦ0.comp_hasDerivAt t₀ hp)
  let B : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun t ↦ A₀ + (t : ℂ) • A₁
  let w : ℝ → Fin 4 → ℂ := fun t ↦ v₀ + (t : ℂ) • v₁
  have hB_entry (r c : Fin 4) : HasDerivAt (fun t ↦ B t r c) (A₁ r c) 0 := by
    simpa [B] using (hasDerivAt_const (0 : ℝ) (A₀ r c)).fun_add
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (A₁ r c))
  have hB_full : HasDerivAt (fun t i j ↦ B t i j) (fun i j ↦ A₁ i j) 0 := by
    simpa using
      (hasFDerivAt_pi.mpr fun r ↦ hasFDerivAt_pi.mpr fun c ↦
        (hB_entry r c).hasFDerivAt).hasDerivAt
  have hw_deriv : HasDerivAt w v₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) v₀).fun_add
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const v₁)).congr_deriv (by simp)
  have haff_L : HasDerivAt (fun t ↦ Φ (fun i j ↦ B t i j, w t) i)
      (fderiv ℝ Φ (fun i j ↦ A₀ i j, v₀) (fun i j ↦ A₁ i j, v₁) i) 0 := by
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (fun i j ↦ A₀ i j, v₀))
        (fun i j ↦ B 0 i j, w 0) := by
      simp only [B, w, Complex.ofReal_zero, zero_smul, add_zero]
      exact hΦ_deriv.congr_fderiv hΦ_deriv.fderiv.symm
    have hp : HasDerivAt (fun t ↦ (fun i j ↦ B t i j, w t)) (fun i j ↦ A₁ i j, v₁) 0 := by
      simpa using (hB_full.hasFDerivAt.prodMk hw_deriv.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
        0 (hΦ0.comp_hasDerivAt 0 hp)
  let z : ℝ → ℝ → Fin 4 → ℂ := fun t s ↦ Matrix.mulVec (NormedSpace.exp (s • B t)) (w t)
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞ω) B := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).smul contDiff_const)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞ω) w := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).smul contDiff_const)
  have hz_cd : ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry z) :=
    isBoundedBilinearMap_mulVec.contDiff.comp
      (((NormedSpace.contDiff_exp ℝ).comp (contDiff_snd.smul (hB_cd.comp contDiff_fst))).prodMk
        (hw_cd.comp contDiff_fst))
  have hExp_sub : @Continuous ℝ (Matrix (Fin 4) (Fin 4) ℂ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun s ↦ NormedSpace.exp ((u - s) • A₀)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  let K : ℝ × ℝ → ℂ := fun p ↦
    Matrix.mulVec (NormedSpace.exp ((u - p.2) • A₀)) (Matrix.mulVec A₁ (z p.1 p.2)) i
  have hK_cont : Continuous K := (continuous_apply i).comp <| continuous_mulVec
    (hExp_sub.comp continuous_snd) ((mulVecCLM A₁).continuous.comp hz_cd.continuous)
  have hftc (t : ℝ) : z t u i - Matrix.mulVec (NormedSpace.exp (u • A₀)) (w t) i =
      (t : ℂ) * ∫ s in (0 : ℝ)..u, K (t, s) := by
    have hg_deriv (s : ℝ) : HasDerivAt
        (fun r ↦ Matrix.mulVec (NormedSpace.exp ((u - r) • A₀)) (z t r) i)
        (Matrix.mulVec (NormedSpace.exp ((u - s) • A₀))
          (Matrix.mulVec (B t - A₀) (z t s)) i) s := by
      have h1 (r c : Fin 4) : HasDerivAt (fun q : ℝ ↦ NormedSpace.exp ((u - q) • A₀) r c)
          (-((NormedSpace.exp ((u - s) • A₀) * A₀) r c)) s :=
        ((hasDerivAt_exp_smul_entry_right A₀ (u - s) r c).scomp s
          (by simpa using (hasDerivAt_const s u).fun_sub (hasDerivAt_id s))).congr_deriv (by simp)
      refine (hasDerivAt_mulVec_entry rfl h1 rfl
        (fun j ↦ hasDerivAt_exp_smul_mulVec_entry (B t) (w t) s j) i).congr_deriv ?_
      change Matrix.mulVec (-(NormedSpace.exp ((u - s) • A₀) * A₀)) (z t s) i +
        Matrix.mulVec (NormedSpace.exp ((u - s) • A₀)) (Matrix.mulVec (B t) (z t s)) i = _
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply, neg_add_eq_sub, ← Pi.sub_apply,
        ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
    have hg_cont : Continuous (fun s : ℝ ↦
        Matrix.mulVec (NormedSpace.exp ((u - s) • A₀)) (Matrix.mulVec (B t - A₀) (z t s)) i) :=
      (continuous_apply i).comp <| continuous_mulVec hExp_sub
        (continuous_mulVec continuous_const (hz_cd.continuous.comp (continuous_const.prodMk
          continuous_id)))
    have hint := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hg_cont.intervalIntegrable 0 u)).symm
    have hmul : (∫ s in (0 : ℝ)..u,
        Matrix.mulVec (NormedSpace.exp ((u - s) • A₀)) (Matrix.mulVec (B t - A₀) (z t s)) i) =
        (t : ℂ) * ∫ s in (0 : ℝ)..u, K (t, s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [B, add_sub_cancel_left, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, K]
    have hu_eq : Matrix.mulVec (NormedSpace.exp ((u - u) • A₀)) (z t u) i = z t u i := by simp
    have h0_eq : Matrix.mulVec (NormedSpace.exp ((u - 0) • A₀)) (z t 0) i =
        Matrix.mulVec (NormedSpace.exp (u • A₀)) (w t) i := by simp [z]
    rw [← hu_eq, ← h0_eq, hint, hmul]
  let G : ℝ → ℂ := fun t ↦
    Matrix.mulVec (NormedSpace.exp (u • A₀)) v₁ i + ∫ s in (0 : ℝ)..u, K (t, s)
  have hG_cont : Continuous G := continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hK_cont continuous_const)
  have hslope_G : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun r ↦ Φ (fun j k ↦ B r j k, w r) i) 0 t = G t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hΦB (r : ℝ) : Φ (fun j k ↦ B r j k, w r) i = z r u i := by
      simp [Φ, toMatrixCLM, z]; rfl
    have hdiff : Φ (fun j k ↦ B t j k, w t) i - Φ (fun j k ↦ B 0 j k, w 0) i =
        (t : ℂ) * G t := by
      have hwdiff : Matrix.mulVec (NormedSpace.exp (u • A₀)) (w t - w 0) i =
          (t : ℂ) * Matrix.mulVec (NormedSpace.exp (u • A₀)) v₁ i := by
        simp [w, Matrix.mulVec_smul]
      rw [hΦB t, hΦB 0]
      rw [show z t u i - z 0 u i = (z t u i - Matrix.mulVec (NormedSpace.exp (u • A₀)) (w t) i) +
          Matrix.mulVec (NormedSpace.exp (u • A₀)) (w t - w 0) i by
        simp only [z, B, Complex.ofReal_zero, zero_smul, add_zero]
        rw [Matrix.mulVec_sub, Pi.sub_apply]; ring]
      rw [hftc t, hwdiff, ← mul_add]; simp [G, add_comm]
    rw [slope_def_module, sub_zero, hdiff, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht)]
  have haff_G : HasDerivAt (fun t ↦ Φ (fun j k ↦ B t j k, w t) i) (G 0) 0 :=
    hasDerivAt_iff_tendsto_slope.mpr
      ((hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hslope_G.mono fun t ht ↦ ht.symm))
  have hG0_eq : G 0 = duhamelSol A₀
      (fun s ↦ Matrix.mulVec A₁ (Matrix.mulVec (NormedSpace.exp (s • A₀)) v₀)) v₁ u i := by
    rw [duhamelSol_def, Matrix.mulVec_add, Pi.add_apply]; dsimp only [G]; congr 1
    let L : (Fin 4 → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i).comp
        (mulVecCLM (NormedSpace.exp (u • A₀)))
    have hneg_cont : Continuous (fun s : ℝ ↦
        Matrix.mulVec (NormedSpace.exp ((-s) • A₀)) (Matrix.mulVec A₁ (z 0 s))) :=
      continuous_mulVec
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const))
        ((mulVecCLM A₁).continuous.comp (hz_cd.continuous.comp (continuous_const.prodMk
          continuous_id)))
    have hL := (L.intervalIntegral_comp_comm
      (hneg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)).symm
    change ∫ s in (0 : ℝ)..u, K (0, s) = L (∫ s in (0 : ℝ)..u, Matrix.mulVec
      (NormedSpace.exp ((-s) • A₀))
      (Matrix.mulVec A₁ (Matrix.mulVec (NormedSpace.exp (s • A₀)) v₀)))
    simp_rw [show (fun s ↦ z 0 s) = fun s ↦ Matrix.mulVec (NormedSpace.exp (s • A₀)) v₀ from
      funext fun s ↦ by simp [z, B, w]] at hL ⊢
    rw [hL]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change K (0, s) = Matrix.mulVec (NormedSpace.exp (u • A₀))
      (Matrix.mulVec (NormedSpace.exp ((-s) • A₀))
        (Matrix.mulVec A₁ (Matrix.mulVec (NormedSpace.exp (s • A₀)) v₀))) i
    rw [Matrix.mulVec_mulVec, exp_mul_exp_neg]; simp only [K, z, B, w]; simp
  have hfin := hgen.congr_deriv (by rw [haff_L.unique haff_G, hG0_eq])
  rwa [show (fun t ↦ Φ (fun j k ↦ A t j k, v t) i) =
      fun t ↦ Matrix.mulVec (NormedSpace.exp (u • A t)) (v t) i from
    funext fun t ↦ by simp [Φ, toMatrixCLM]; rfl] at hfin

/-! ### Section 3: Eigenmode Representation and Shooting-Determinant Nondegeneracy -/

private theorem primalEigenmode_eq_exp_mulVec {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) {Y Θ : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ) :
    let A₀ := transverseMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ))
    let z0 : Fin 4 → ℂ := ![0, deriv Y 0, 0, deriv Θ 0]
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (![Y u, deriv Y u, Θ u, deriv Θ u] : Fin 4 → ℂ) =
        Matrix.mulVec (NormedSpace.exp (u • A₀)) z0 := by
  intro A₀ z0 u hu
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨hY_c2, hΘ_c2, hY0, hΘ0, _, _, hode⟩
  have hY_d := hY_c2.differentiable (by decide)
  have hΘ_d := hΘ_c2.differentiable (by decide)
  have hdY_d := ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hY_c2).2.2.differentiable (by decide)
  have hdΘ_d := ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hΘ_c2).2.2.differentiable (by decide)
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  let zY : ℝ → Fin 4 → ℂ := fun s ↦ ![Y s, deriv Y s, Θ s, deriv Θ s]
  let w : ℝ → Fin 4 → ℂ := fun s ↦ Matrix.mulVec (NormedSpace.exp ((-s) • A₀)) (zY s)
  have hzY_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : Fin 4) :
      HasDerivAt (fun r ↦ zY r j) (Matrix.mulVec A₀ (zY s) j) s := by
    obtain ⟨hode1, hode2⟩ := hode s hs; fin_cases j
    · simpa [zY, A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        (hY_d s).hasDerivAt
    · have hd := (hdY_d s).hasDerivAt
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ, show iteratedDeriv 2 Y s =
        (Complex.I * (ωc : ℂ) / (kt2 : ℂ)) * Y s +
          ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)) * deriv Θ s by
        field_simp [hkt2_c]; linear_combination hode1] at hd
      simpa [zY, A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hd
    · simpa [zY, A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        (hΘ_d s).hasDerivAt
    · have hd := (hdΘ_d s).hasDerivAt
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ, show iteratedDeriv 2 Θ s =
        -((anisoMu kt2 nu Fc : ℂ) * deriv Y s) +
          ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + (gt3 : ℂ) * (Complex.I * (ωc : ℂ))) * Θ s by
        linear_combination hode2] at hd
      simpa [zY, A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hd
  have hw_deriv (i : Fin 4) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun r ↦ w r i) 0 s := by
    have hE (r c : Fin 4) : HasDerivAt (fun q : ℝ ↦ NormedSpace.exp ((-q) • A₀) r c)
        (-((NormedSpace.exp ((-s) • A₀) * A₀) r c)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_entry_right A₀ (-s) r c).scomp s (hasDerivAt_neg s)
    refine (hasDerivAt_mulVec_entry rfl hE rfl (hzY_deriv s hs) i).congr_deriv ?_
    change Matrix.mulVec (-(NormedSpace.exp ((-s) • A₀) * A₀)) (zY s) i +
      Matrix.mulVec (NormedSpace.exp ((-s) • A₀)) (Matrix.mulVec A₀ (zY s)) i = 0
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply, neg_add_cancel]
  have hw_const : w u = w 0 := by
    ext i
    simpa [zero_mul, norm_le_zero_iff, sub_eq_zero] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun s hs ↦ (hw_deriv i s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
        ⟨le_rfl, zero_le_one⟩ hu
  rw [show w 0 = z0 by simp [w, zY, z0, hY0, hΘ0]] at hw_const
  calc zY u = Matrix.mulVec (NormedSpace.exp (u • A₀) * NormedSpace.exp ((-u) • A₀)) (zY u) := by
        rw [exp_mul_exp_neg, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    _ = Matrix.mulVec (NormedSpace.exp (u • A₀)) (w u) := by rw [← Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (NormedSpace.exp (u • A₀)) z0 := by rw [hw_const]

private theorem primalEigenmode_shooting_nondeg {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) {ΨY ΨΘ Y Θ : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (hS10 : shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0) :
    let μ₀ : ℂ := Complex.I * (ωc : ℂ)
    let A₀ := transverseMatrix kt2 gt3 nu Fc μ₀
    let S₀ := shootingMatrix kt2 gt3 nu Fc μ₀
    let c : ℂ := -(S₀ 1 0) / deriv Θ 0
    deriv Θ 0 ≠ 0 ∧ S₀.det = 0 ∧ c ≠ 0 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Matrix.mulVec (NormedSpace.exp (u • A₀)) ![0, S₀ 1 1, 0, -S₀ 1 0] =
          c • ![Y u, deriv Y u, Θ u, deriv Θ u] := by
  intro μ₀ A₀ S₀
  have hrep := primalEigenmode_eq_exp_mulVec hkt2 hgt3 hm
  have h1j (j : Fin 4) : (![Y 1, deriv Y 1, Θ 1, deriv Θ 1] : Fin 4 → ℂ) j =
      (Matrix.mulVec (NormedSpace.exp A₀) ![0, deriv Y 0, 0, deriv Θ 0]) j := by
    simpa [one_smul] using congrFun (hrep 1 ⟨zero_le_one, le_rfl⟩) j
  rcases (isPrimalEigenmode_iff hgt3 Y Θ).mp hm with ⟨_, _, _, _, hdY1, hdΘ1, _⟩
  have hlin0 : S₀ 0 0 * deriv Y 0 + S₀ 0 1 * deriv Θ 0 = 0 := by
    rw [← hdY1]
    simp [S₀, shootingMatrix_def, A₀, show deriv Y 1 = _ from h1j 1, show Θ 1 = _ from h1j 2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hlin1 : S₀ 1 0 * deriv Y 0 + S₀ 1 1 * deriv Θ 0 = 0 := by
    rw [← hdΘ1]
    simp [S₀, shootingMatrix_def, A₀, show deriv Θ 1 = _ from h1j 3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  have hdΘ0_ne : deriv Θ 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero, add_zero] at hlin1
    have hdY0 : deriv Y 0 = 0 := (mul_eq_zero.mp hlin1).resolve_left hS10
    have hzero (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Y u = 0 ∧ Θ u = 0 := by
      have hu' := hrep u hu
      rw [h0, hdY0, show (![0, 0, 0, 0] : Fin 4 → ℂ) = 0 from funext fun i ↦ by fin_cases i <;> rfl,
        Matrix.mulVec_zero] at hu'
      exact ⟨by simpa using congrFun hu' 0, by simpa using congrFun hu' 2⟩
    apply hN_ne; rw [adjointNorm_def]
    refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at hu; simp [(hzero u hu).1, (hzero u hu).2]
  have hdet0 : S₀.det = 0 := by
    have hmul : S₀.det * deriv Θ 0 = 0 := by
      rw [Matrix.det_fin_two]; linear_combination S₀ 0 0 * hlin1 - S₀ 1 0 * hlin0
    exact (mul_eq_zero.mp hmul).resolve_right hdΘ0_ne
  let c : ℂ := -(S₀ 1 0) / deriv Θ 0
  have hv_eq : (![0, S₀ 1 1, 0, -S₀ 1 0] : Fin 4 → ℂ) = c • ![0, deriv Y 0, 0, deriv Θ 0] := by
    ext i; fin_cases i <;> simp [c]
    · field_simp [hdΘ0_ne]; linear_combination hlin1
    · field_simp [hdΘ0_ne]
  exact ⟨hdΘ0_ne, hdet0, div_ne_zero (neg_ne_zero.mpr hS10) hdΘ0_ne,
    fun u hu ↦ by rw [hv_eq, Matrix.mulVec_smul, ← hrep u hu]⟩

private theorem shootingMatrix_det_deriv_mu_ne_zero {kt1 kt2 gt1 gt3 Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) {ΨY ΨΘ Y Θ : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (hS10 : shootingMatrix kt2 gt3 (1 - Fc / kt1) Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0) :
    deriv (fun μ : ℂ ↦ (shootingMatrix kt2 gt3 (1 - Fc / kt1) Fc μ).det)
      (Complex.I * (ωc : ℂ)) ≠ 0 := by
  let νc : ℝ := 1 - Fc / kt1
  let μ₀ : ℂ := Complex.I * (ωc : ℂ)
  let A₀ := transverseMatrix kt2 gt3 νc Fc μ₀
  let S₀ := shootingMatrix kt2 gt3 νc Fc μ₀
  let g : ℂ → ℂ := fun μ ↦ (shootingMatrix kt2 gt3 νc Fc μ).det
  let dD_μ : ℂ := deriv g μ₀
  obtain ⟨_, _, hc_ne, hc_rep⟩ := primalEigenmode_shooting_nondeg hkt2 hgt3 hm hN_ne hS10
  let c : ℂ := -(S₀ 1 0) / deriv Θ 0
  have hg_cderiv : HasDerivAt g dD_μ μ₀ :=
    (differentiable_shootingDet_mu kt2 gt3 νc Fc μ₀).hasDerivAt
  have hg_cderiv0 : HasDerivAt g dD_μ (μ₀ + ((0 : ℝ) : ℂ)) := by simpa using hg_cderiv
  have hg_rderiv : HasDerivAt (fun t : ℝ ↦ g (μ₀ + (t : ℂ))) dD_μ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ μ₀ + (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) μ₀).fun_add (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa [Function.comp_def] using
      (hg_cderiv0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hline
  let A_t : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun t ↦ transverseMatrix kt2 gt3 νc Fc (μ₀ + (t : ℂ))
  let S_t : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ shootingMatrix kt2 gt3 νc Fc (μ₀ + (t : ℂ))
  let v_t : ℝ → (Fin 4 → ℂ) := fun t ↦ ![0, S_t t 1 1, 0, -(S_t t 1 0)]
  have hA_poly : A_t = fun t : ℝ ↦ A₀ + (t : ℂ) • transverseMatCmu kt2 gt3 := by
    ext t i j
    have h1 := transverseMatrix_mu_eq (kt2 := kt2) (gt3 := gt3) (nu := νc) (Fc := Fc) (μ₀ + (t : ℂ))
    have h0 := transverseMatrix_mu_eq (kt2 := kt2) (gt3 := gt3) (nu := νc) (Fc := Fc) μ₀
    simp only [A_t, A₀, h1, h0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hA_deriv (i j : Fin 4) :
      HasDerivAt (fun t : ℝ ↦ A_t t i j) (transverseMatCmu kt2 gt3 i j) 0 := by
    rw [hA_poly]; simpa using (hasDerivAt_const (0 : ℝ) (A₀ i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (transverseMatCmu kt2 gt3 i j))
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞ω) A_t := by
    rw [hA_poly]; exact contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_id).smul contDiff_const)
  have hE_diff (a b : Fin 4) : Differentiable ℝ (fun t : ℝ ↦ NormedSpace.exp (A_t t) a b) :=
    ((matEntryCLM ℝ a b).contDiff.comp ((NormedSpace.contDiff_exp ℝ).comp hA_cd)).differentiable
      (by decide)
  have hS10_diff : Differentiable ℝ (fun t ↦ S_t t 1 0) := by
    simpa [S_t, shootingMatrix_def, A_t] using hE_diff 3 1
  have hS11_diff : Differentiable ℝ (fun t ↦ S_t t 1 1) := by
    simpa [S_t, shootingMatrix_def, A_t] using hE_diff 3 3
  let v₁ : Fin 4 → ℂ := ![0, deriv (fun t ↦ S_t t 1 1) 0, 0, -deriv (fun t ↦ S_t t 1 0) 0]
  have hv_deriv (j : Fin 4) : HasDerivAt (fun t ↦ v_t t j) (v₁ j) 0 := by
    fin_cases j
    · simpa [v_t, v₁] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [v_t, v₁] using (hS11_diff 0).hasDerivAt
    · simpa [v_t, v₁] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [v_t, v₁] using (hS10_diff 0).hasDerivAt.fun_neg
  have hz_deriv (u : ℝ) (i : Fin 4) := hasDerivAt_exp_smul_mulVec_param
    (A₀ := A₀) (A₁ := transverseMatCmu kt2 gt3) (v₀ := v_t 0) (v₁ := v₁)
    (by simp [A_t, A₀]) hA_deriv rfl hv_deriv u i
  let z₀ : ℝ → Fin 4 → ℂ := fun s ↦ Matrix.mulVec (NormedSpace.exp (s • A₀)) (v_t 0)
  let rhs : ℝ → Fin 4 → ℂ := fun s ↦ Matrix.mulVec (transverseMatCmu kt2 gt3) (z₀ s)
  let w : ℝ → Fin 4 → ℂ := duhamelSol A₀ rhs v₁
  have hrhs_cont : Continuous rhs := continuous_mulVec continuous_const <|
    continuous_mulVec (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
      continuous_const
  obtain ⟨hΦY_c2, hΦΘ_c2, hΦY0, _, hΦΘ0, _, hd1, hd2⟩ :=
    duhamelSol_transverse_ode (kt2 := kt2) (gt3 := gt3) (nu := νc) (Fc := Fc) μ₀ hrhs_cont
      (fun s ↦ by simp [rhs, transverseMatCmu, dotProduct, Fin.sum_univ_four])
      (fun s ↦ by simp [rhs, transverseMatCmu, dotProduct, Fin.sum_univ_four]) v₁
  let ΦY : ℝ → ℂ := fun u ↦ w u 0
  let ΦΘ : ℝ → ℂ := fun u ↦ w u 2
  let Φ : RodProfile := mkProfile 0 ΦY ΦΘ
  have hΦ1_fun : (fun s ↦ Φ s 1) = ΦY := funext (mkProfile_one 0 ΦY ΦΘ)
  have hΦ2_fun : (fun s ↦ Φ s 2) = ΦΘ := funext (mkProfile_two 0 ΦY ΦΘ)
  have hΦ_c2 (i : Fin 3) : ContDiff ℝ 2 (fun u ↦ Φ u i) := by
    fin_cases i
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 ΦY ΦΘ u 0)
      simpa only [mkProfile_zero,
        Pi.zero_apply] using (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ (0 : ℂ))
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 ΦY ΦΘ u 1); simpa only [mkProfile_one] using hΦY_c2
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 ΦY ΦΘ u 2); simpa only [mkProfile_two] using hΦΘ_c2
  have hw13_zero : w 1 3 = 0 := by
    have hconst : (fun t : ℝ ↦ Matrix.mulVec (NormedSpace.exp ((1 : ℝ) • A_t t)) (v_t t) 3) =
        fun _ ↦ (0 : ℂ) := funext fun t ↦ by
      simpa [one_smul, A_t, v_t, S_t] using (shooting_cofactor_eval kt2 gt3 νc Fc (μ₀ + (t : ℂ))).2
    have hz13 := hz_deriv 1 3; rw [hconst] at hz13; exact hz13.unique (hasDerivAt_const 0 0)
  have hw1_det : w 1 1 - (νc : ℂ) * w 1 2 = dD_μ := by
    have hdet_eq : (fun t : ℝ ↦ Matrix.mulVec (NormedSpace.exp ((1 : ℝ) • A_t t)) (v_t t) 1 -
          (νc : ℂ) * Matrix.mulVec (NormedSpace.exp ((1 : ℝ) • A_t t)) (v_t t) 2) =
        fun t : ℝ ↦ g (μ₀ + (t : ℂ)) := funext fun t ↦ by
      simpa [one_smul, A_t, v_t, S_t, g] using (shooting_cofactor_eval kt2 gt3 νc Fc (μ₀ +
        (t : ℂ))).1
    have hd := (hz_deriv 1 1).fun_sub ((hz_deriv 1 2).const_mul (νc : ℂ))
    rw [hdet_eq] at hd; exact hd.unique hg_rderiv
  intro hd_zero
  have hbcΦ : SatisfiesPrimalBC νc Φ := by
    rw [SatisfiesPrimalBC_def]
    refine ⟨by simp [Φ], ?_, ?_, by simp [Φ], ?_, ?_⟩
    · dsimp only [Φ]; rw [mkProfile_one]; exact hΦY0
    · dsimp only [Φ]; rw [mkProfile_two]; exact hΦΘ0
    · rw [hΦ1_fun, show Φ 1 2 = ΦΘ 1 from mkProfile_two 0 ΦY ΦΘ 1]
      dsimp only [ΦY, ΦΘ]; rw [(hd1 1).1]; exact hw1_det.trans hd_zero
    · rw [hΦ2_fun]; dsimp only [ΦΘ]; rw [(hd1 1).2]; exact hw13_zero
  have hadj1 : IsAdjointEigenmode kt1 kt2 1 gt3 νc Fc ωc ΨY ΨΘ :=
    (isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mpr ((isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mp hadj)
  have hfred := fredholm_orthogonality_core one_ne_zero hgt3 hadj1 hΦ_c2 hbcΦ
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  have hLΦ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
      μ₀ * Φ u i - linearOpL kt1 kt2 1 gt3 νc Fc Φ u i = (-c) * mkProfile 0 Y Θ u i := by
    have hc_u := hc_rep u hu
    have hz₀_0 : z₀ u 0 = c * Y u := by simpa [z₀, v_t, S_t, S₀, A₀, μ₀] using congrFun hc_u 0
    have hz₀_2 : z₀ u 2 = c * Θ u := by simpa [z₀, v_t, S_t, S₀, A₀, μ₀] using congrFun hc_u 2
    fin_cases i
    · simp [Φ, mkProfile_zero]
    · change μ₀ * Φ u 1 - linearOpL kt1 kt2 1 gt3 νc Fc Φ u 1 = (-c) * mkProfile 0 Y Θ u 1
      rw [linearOpL_one, hΦ1_fun, hΦ2_fun]; dsimp only [Φ, ΦY, ΦΘ]
      rw [mkProfile_one, mkProfile_one, (hd2 u).1, (hd1 u).2, Pi.add_apply]
      have hrow1 : Matrix.mulVec A₀ (w u) 1 = (μ₀ / (kt2 : ℂ)) * w u 0 +
          ((anisoMu kt2 νc Fc : ℂ) / (kt2 : ℂ)) * w u 3 := by
        simp [A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hrhs1 : rhs u 1 = z₀ u 0 / (kt2 : ℂ) := by
        simp [rhs, transverseMatCmu, dotProduct, Fin.sum_univ_four]; ring
      dsimp only [w]; rw [hrow1, hrhs1, hz₀_0]; dsimp only [w]; field_simp [hkt2_c]; ring
    · change μ₀ * Φ u 2 - linearOpL kt1 kt2 1 gt3 νc Fc Φ u 2 = (-c) * mkProfile 0 Y Θ u 2
      rw [linearOpL_two, hΦ1_fun, hΦ2_fun]; dsimp only [Φ, ΦY, ΦΘ]
      rw [mkProfile_two, mkProfile_two, (hd2 u).2, (hd1 u).1, Pi.add_apply]
      have hrow3 : Matrix.mulVec A₀ (w u) 3 = -((anisoMu kt2 νc Fc : ℂ) * w u 1) +
          ((anisoMu kt2 νc Fc : ℂ) * (νc : ℂ) + (gt3 : ℂ) * μ₀) * w u 2 := by
        simp [A₀, transverseMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hrhs3 : rhs u 3 = (gt3 : ℂ) * z₀ u 2 := by
        simp [rhs, transverseMatCmu, dotProduct, Fin.sum_univ_four]
      dsimp only [w]; rw [hrow3, hrhs3, hz₀_2]; dsimp only [w]; field_simp [hgt3_c]; ring
  have hinner : gammaInner 1 gt3 (mkProfile 0 ΨY ΨΘ)
        (fun u i ↦ μ₀ * Φ u i - linearOpL kt1 kt2 1 gt3 νc Fc Φ u i) =
      (-c) * adjointNorm 1 gt3 ΨY ΨΘ Y Θ := by
    rw [adjointNorm_one_eq_gammaInner 1 gt3 ΨY ΨΘ Y Θ,
      ← gammaInner_smul_right 1 gt3 (-c) (mkProfile 0 ΨY ΨΘ) (mkProfile 0 Y Θ),
      gammaInner_def, gammaInner_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [gammaInnerIntegrand_def, hLΦ u hu 0, hLΦ u hu 1, hLΦ u hu 2,
      Pi.smul_apply, smul_eq_mul]
  rw [hinner] at hfred; exact mul_ne_zero (neg_ne_zero.mpr hc_ne) hN_ne hfred

/-! ### Section 4: Smooth Eigenbranch Existence and Appendix C Consistency -/

private theorem eq_zero_Icc_of_Ioo {g : ℝ → ℂ} (hg : Continuous g)
    (h0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g u = 0) : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u = 0 := fun u hu ↦ by
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ {u | g u = 0} := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact (isClosed_eq hg continuous_const).closure_subset_iff.mpr h0
  exact hcl hu

private theorem add_zero_on_Icc_derivatives {f δ : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hδ : ContDiff ℝ 2 δ) (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, δ u = 0) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, (f u + δ u = f u) ∧
      (deriv (fun s ↦ f s + δ s) u = deriv f u) ∧
      (iteratedDeriv 2 (fun s ↦ f s + δ s) u = iteratedDeriv 2 f u) := by
  have hd_oo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, deriv δ u = 0 := fun u hu ↦
    ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hu.1 hu.2)
        fun s hs ↦ h0 s ⟨hs.1.le, hs.2.le⟩)).deriv
  have hd_cc := eq_zero_Icc_of_Ioo (hδ.continuous_deriv (by decide)) hd_oo
  have hd2_cc := eq_zero_Icc_of_Ioo (hδ.continuous_iteratedDeriv 2 le_rfl) fun u hu ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun s hs ↦ hd_oo s hs)).deriv
  have hd1 : deriv (fun s ↦ f s + δ s) = deriv f + deriv δ := funext fun s ↦
    deriv_add (hf.differentiable (by decide) s) (hδ.differentiable (by decide) s)
  intro u hu
  refine ⟨by rw [h0 u hu, add_zero], by rw [hd1, Pi.add_apply, hd_cc u hu, add_zero], ?_⟩
  have hd2' := hd2_cc u hu
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hd2'
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd1,
    deriv_add
      (((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hf).2.2.differentiable (by decide) u)
      (((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hδ).2.2.differentiable (by decide) u),
    hd2', add_zero]

/-- Existence of a smooth primal eigenpair branch $(\lambda(\tilde{\mathcal{F}}), 0,
Y_{\tilde{\mathcal{F}}}, \Theta_{\tilde{\mathcal{F}}})$ through any critical Hopf eigenmode
with nonzero adjoint normalization $\mathcal{N} \neq 0$ and shooting nondegeneracy
$S_{1,0}(i\omega_c) \neq 0$, establishing the Appendix C consistency identity
$\left.\frac{\mathrm{d}\lambda}{\mathrm{d}\tilde{\mathcal{F}}}\right|_{\tilde{\mathcal{F}}_c}
= \beta$ unconditionally on the eigenmode hypotheses. -/
theorem exists_eigenbranch_deriv_eq_landauBeta
    {kt1 kt2 gt1 gt3 Fc ωc : ℝ} (hkt1 : kt1 ≠ 0) (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0)
    {ΨY ΨΘ Y Θ : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (hS10 : shootingMatrix kt2 gt3 (1 - Fc / kt1) Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0) :
    ∃ (lam : ℝ → ℂ) (Y_fam Θ_fam : ℝ → ℝ → ℂ) (dY dΘ : ℝ → ℂ),
      lam Fc = Complex.I * (ωc : ℂ) ∧ Y_fam Fc = Y ∧ Θ_fam Fc = Θ ∧
      HasDerivAt lam (landauBeta kt1 kt2 gt3 ωc (1 - Fc / kt1) Fc ΨY ΨΘ Y Θ) Fc ∧
      (∀ᶠ F in nhds Fc,
        SatisfiesPrimalBC (1 - F / kt1) (mkProfile 0 (Y_fam F) (Θ_fam F))) ∧
      (∀ᶠ F in nhds Fc, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
        linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_fam F) (Θ_fam F)) u i =
          lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u i) ∧
      ContDiff ℝ 2 dY ∧ ContDiff ℝ 2 dΘ ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun F ↦ Y_fam F u) (dY u) Fc ∧
          HasDerivAt (fun F ↦ Θ_fam F u) (dΘ u) Fc) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun F ↦ deriv (Y_fam F) u) (deriv dY u) Fc ∧
          HasDerivAt (fun F ↦ deriv (Θ_fam F) u) (deriv dΘ u) Fc) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun F ↦ iteratedDeriv 2 (Y_fam F) u) (iteratedDeriv 2 dY u) Fc ∧
          HasDerivAt (fun F ↦ iteratedDeriv 2 (Θ_fam F) u) (iteratedDeriv 2 dΘ u) Fc) := by
  let νc : ℝ := 1 - Fc / kt1
  let μ₀ : ℂ := Complex.I * (ωc : ℂ)
  let D : ℝ × ℂ → ℂ := fun p ↦ (shootingMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2).det
  let u₀ : ℝ × ℂ := (Fc, μ₀)
  have hD_strict : HasStrictFDerivAt D (fderiv ℝ D u₀) u₀ :=
    (contDiff_shootingDet (gt3 := gt3) hkt1 hkt2).contDiffAt.hasStrictFDerivAt_fderiv (by decide)
  let g : ℂ → ℂ := fun μ ↦ D (Fc, μ)
  let dD_μ : ℂ := deriv g μ₀
  have hdD_μ_ne : dD_μ ≠ 0 := shootingMatrix_det_deriv_mu_ne_zero hkt2 hgt3 hm hadj hN_ne hS10
  have hcomp_deriv : HasFDerivAt g (fderiv ℝ D u₀ ∘L .inr ℝ ℝ ℂ) μ₀ :=
    hD_strict.hasFDerivAt.comp μ₀
      (((hasFDerivAt_const Fc μ₀).prodMk (hasFDerivAt_id μ₀)).congr_fderiv (by ext z <;> simp))
  have hg_rderiv : HasFDerivAt g (((1 : ℂ →L[ℂ] ℂ).smulRight dD_μ).restrictScalars ℝ) μ₀ :=
    (differentiable_shootingDet_mu kt2 gt3 νc Fc μ₀).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hpartial_eq := hcomp_deriv.unique hg_rderiv
  have hinv_L : (fderiv ℝ D u₀ ∘L .inr ℝ ℝ ℂ).IsInvertible := by
    let invL : ℂ →L[ℝ] ℂ := ((1 : ℂ →L[ℂ] ℂ).smulRight dD_μ⁻¹).restrictScalars ℝ
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := invL) ?_ ?_
    · ext z; simp [hpartial_eq, invL, mul_assoc, inv_mul_cancel₀ hdD_μ_ne]
    · ext z; simp [hpartial_eq, invL, mul_assoc, mul_inv_cancel₀ hdD_μ_ne]
  let lam : ℝ → ℂ := hD_strict.implicitFunctionOfProdDomain hinv_L
  have hlam_Fc : lam Fc = μ₀ :=
    eq_of_tendsto_nhds (hD_strict.tendsto_implicitFunctionOfProdDomain hinv_L)
  let dlam : ℂ := (-(fderiv ℝ D u₀ ∘L .inr ℝ ℝ ℂ).inverse ∘L (fderiv ℝ D u₀ ∘L .inl ℝ ℝ ℂ)) 1
  have hlam_deriv : HasDerivAt lam dlam Fc :=
    (hD_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv_L).hasFDerivAt.hasDerivAt
  obtain ⟨_, hdet0, hc_ne, hc_rep⟩ := primalEigenmode_shooting_nondeg hkt2 hgt3 hm hN_ne hS10
  have hD_near : ∀ᶠ F in nhds Fc, D (F, lam F) = 0 :=
    (hD_strict.eventually_apply_implicitFunctionOfProdDomain hinv_L).mono fun F hF ↦ hF.trans hdet0
  let S₀ := shootingMatrix kt2 gt3 νc Fc μ₀
  let c : ℂ := -(S₀ 1 0) / deriv Θ 0
  let A_fam : ℝ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun F ↦ transverseMatrix kt2 gt3 (1 - F / kt1) F (lam F)
  let S_fam : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun F ↦ shootingMatrix kt2 gt3 (1 - F / kt1) F (lam F)
  let v_fam : ℝ → (Fin 4 → ℂ) := fun F ↦ c⁻¹ • ![0, S_fam F 1 1, 0, -(S_fam F 1 0)]
  let A₀ := transverseMatrix kt2 gt3 νc Fc μ₀
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ := (1 : ℂ) • transverseMatC1 kt1 kt2 +
    (2 * (Fc : ℂ)) • transverseMatC2 kt1 kt2 + dlam • transverseMatCmu kt2 gt3
  have hA_fam0 : A_fam Fc = A₀ := by simp [A_fam, hlam_Fc, A₀, νc, μ₀]
  have hA_entry_deriv (i j : Fin 4) : HasDerivAt (fun F ↦ A_fam F i j) (A₁ i j) Fc := by
    rw [show (fun F : ℝ ↦ A_fam F i j) = fun F : ℝ ↦
        transverseMatC0 kt2 i j + (F : ℂ) * transverseMatC1 kt1 kt2 i j +
          ((F ^ 2 : ℝ) : ℂ) * transverseMatC2 kt1 kt2 i j +
          lam F * transverseMatCmu kt2 gt3 i j from funext fun F ↦ by
      simpa [A_fam] using
        congrFun (congrFun (transverseMatrix_eq_poly (gt3 := gt3) hkt1 hkt2 F (lam F)) i) j]
    have hF_c : HasDerivAt (fun F : ℝ ↦ (F : ℂ)) (1 : ℂ) Fc := by
      simpa using (hasDerivAt_id Fc).ofReal_comp
    have hF2_c : HasDerivAt (fun F : ℝ ↦ ((F ^ 2 : ℝ) : ℂ)) (2 * (Fc : ℂ)) Fc := by
      simpa using (hasDerivAt_pow 2 Fc).ofReal_comp
    simpa [A₁] using (((hasDerivAt_const Fc (transverseMatC0 kt2 i j)).fun_add
      (hF_c.mul_const (transverseMatC1 kt1 kt2 i j))).fun_add
      (hF2_c.mul_const (transverseMatC2 kt1 kt2 i j))).fun_add
      (hlam_deriv.mul_const (transverseMatCmu kt2 gt3 i j))
  have hp_diff : DifferentiableAt ℝ (fun F : ℝ ↦ (F, lam F)) Fc :=
    differentiableAt_id.prodMk hlam_deriv.differentiableAt
  have hS_diff (a b : Fin 2) : DifferentiableAt ℝ (fun F ↦ S_fam F a b) Fc := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℂ ↦
      shootingMatrix kt2 gt3 (1 - p.1 / kt1) p.1 p.2 a b) ∘ (fun F ↦ (F, lam F))) Fc
    exact ((contDiff_shootingEntry (gt3 := gt3) hkt1 hkt2 a b).differentiable (by decide)
      (Fc, lam Fc)).comp Fc hp_diff
  let v₁ : Fin 4 → ℂ :=
    c⁻¹ • ![0, deriv (fun F ↦ S_fam F 1 1) Fc, 0, -deriv (fun F ↦ S_fam F 1 0) Fc]
  have hv_fam_deriv (j : Fin 4) : HasDerivAt (fun F ↦ v_fam F j) (v₁ j) Fc := by
    fin_cases j
    · simpa [v_fam, v₁] using hasDerivAt_const Fc (0 : ℂ)
    · simpa [v_fam, v₁] using (hS_diff 1 1).hasDerivAt.const_mul c⁻¹
    · simpa [v_fam, v₁] using hasDerivAt_const Fc (0 : ℂ)
    · simpa [v_fam, v₁] using (hS_diff 1 0).hasDerivAt.neg.const_mul c⁻¹
  let z_fam : ℝ → ℝ → Fin 4 → ℂ :=
    fun F u ↦ Matrix.mulVec (NormedSpace.exp (u • A_fam F)) (v_fam F)
  let Y_cof : ℝ → ℝ → ℂ := fun F u ↦ z_fam F u 0
  let Θ_cof : ℝ → ℝ → ℂ := fun F u ↦ z_fam F u 2
  have hz_Fc_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      z_fam Fc u = ![Y u, deriv Y u, Θ u, deriv Θ u] := fun u hu ↦ by
    have hvFc : v_fam Fc = c⁻¹ • ![0, S₀ 1 1, 0, -S₀ 1 0] := by
      simp [v_fam, S_fam, S₀, hlam_Fc, νc, μ₀]
    change Matrix.mulVec (NormedSpace.exp (u • A_fam Fc)) (v_fam Fc) = _
    rw [hA_fam0, hvFc, Matrix.mulVec_smul, hc_rep u hu, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  let δY : ℝ → ℂ := fun u ↦ Y u - Y_cof Fc u
  let δΘ : ℝ → ℂ := fun u ↦ Θ u - Θ_cof Fc u
  let Y_fam : ℝ → ℝ → ℂ := fun F u ↦ Y_cof F u + δY u
  let Θ_fam : ℝ → ℝ → ℂ := fun F u ↦ Θ_cof F u + δΘ u
  have hY_Fc : Y_fam Fc = Y := by ext u; simp [Y_fam, δY]
  have hΘ_Fc : Θ_fam Fc = Θ := by ext u; simp [Θ_fam, δΘ]
  have hode_cof (F : ℝ) :=
    transverse_homogeneous_ode_linearOpL (kt1 := kt1) (kt2 := kt2) (gt1 := gt1) (gt3 := gt3)
      (nu := 1 - F / kt1) (Fc := F) hkt2 hgt3 (lam F) (v_fam F)
  obtain ⟨hY_c2, hΘ_c2, _, _⟩ := (IsPrimalEigenmode_def ..).mp hm
  have hfam_Y (F u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Y_fam F u = Y_cof F u ∧
      deriv (Y_fam F) u = deriv (Y_cof F) u ∧
      iteratedDeriv 2 (Y_fam F) u = iteratedDeriv 2 (Y_cof F) u :=
    add_zero_on_Icc_derivatives (hode_cof F).1 (hY_c2.sub (hode_cof Fc).1)
      (fun v hv ↦ by change Y v - z_fam Fc v 0 = 0; rw [hz_Fc_Icc v hv]; simp) u hu
  have hfam_Θ (F u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Θ_fam F u = Θ_cof F u ∧
      deriv (Θ_fam F) u = deriv (Θ_cof F) u ∧
      iteratedDeriv 2 (Θ_fam F) u = iteratedDeriv 2 (Θ_cof F) u :=
    add_zero_on_Icc_derivatives (hode_cof F).2.1 (hΘ_c2.sub (hode_cof Fc).2.1)
      (fun v hv ↦ by change Θ v - z_fam Fc v 2 = 0; rw [hz_Fc_Icc v hv]; simp) u hu
  have hmk1 (y θ : ℝ → ℂ) : (fun s ↦ mkProfile 0 y θ s 1) = y := funext (mkProfile_one 0 y θ)
  have hmk2 (y θ : ℝ → ℂ) : (fun s ↦ mkProfile 0 y θ s 2) = θ := funext (mkProfile_two 0 y θ)
  have hbc_near : ∀ᶠ F in nhds Fc,
      SatisfiesPrimalBC (1 - F / kt1) (mkProfile 0 (Y_fam F) (Θ_fam F)) := by
    refine hD_near.mono fun F hDF ↦ ?_
    have h1Y := (hfam_Y F 1 ⟨zero_le_one, le_rfl⟩).2.1
    have h1Θ := hfam_Θ F 1 ⟨zero_le_one, le_rfl⟩
    have hodeF := hode_cof F
    rw [SatisfiesPrimalBC_def]
    refine ⟨by simp [mkProfile_zero], ?_, ?_, by simp [mkProfile_zero], ?_, ?_⟩
    · rw [mkProfile_one]; exact (hfam_Y F 0 ⟨le_rfl, zero_le_one⟩).1.trans
        (hodeF.2.2.1.trans (by simp [v_fam]))
    · rw [mkProfile_two]; exact (hfam_Θ F 0 ⟨le_rfl, zero_le_one⟩).1.trans
        (hodeF.2.2.2.2.1.trans (by simp [v_fam]))
    · rw [hmk1, mkProfile_two, h1Y, h1Θ.1]; dsimp only [Y_cof, Θ_cof, z_fam]
      rw [(hodeF.2.2.2.2.2.2.1 1).1]; dsimp only
      have hvF : v_fam F = c⁻¹ • ![0, S_fam F 1 1, 0, -(S_fam F 1 0)] := rfl
      rw [one_smul, hvF, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_left_comm (↑(1 - F / kt1)) c⁻¹, ← mul_sub,
        (shooting_cofactor_eval kt2 gt3 (1 - F / kt1) F (lam F)).1]
      change c⁻¹ * D (F, lam F) = 0; rw [hDF, mul_zero]
    · rw [hmk2, h1Θ.2.1]; dsimp only [Θ_cof, z_fam]
      rw [(hodeF.2.2.2.2.2.2.1 1).2]; dsimp only
      have hvF : v_fam F = c⁻¹ • ![0, S_fam F 1 1, 0, -(S_fam F 1 0)] := rfl
      rw [one_smul, hvF, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        (shooting_cofactor_eval kt2 gt3 (1 - F / kt1) F (lam F)).2, mul_zero]
  have hode_near : ∀ᶠ F in nhds Fc, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_fam F) (Θ_fam F)) u i =
        lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u i := by
    refine Filter.Eventually.of_forall fun F u hu i ↦ ?_
    have hL := (hode_cof F).2.2.2.2.2.2.2.2 u i
    fin_cases i
    · simp [mkProfile_zero]
    · change linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_fam F) (Θ_fam F)) u 1 =
        lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u 1
      change linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_cof F) (Θ_cof F)) u 1 =
        lam F * mkProfile 0 (Y_cof F) (Θ_cof F) u 1 at hL
      rw [linearOpL_one, hmk1, hmk2, mkProfile_one] at hL ⊢
      rw [(hfam_Y F u hu).2.2, (hfam_Θ F u hu).2.1, (hfam_Y F u hu).1]; exact hL
    · change linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_fam F) (Θ_fam F)) u 2 =
        lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u 2
      change linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_cof F) (Θ_cof F)) u 2 =
        lam F * mkProfile 0 (Y_cof F) (Θ_cof F) u 2 at hL
      rw [linearOpL_two, hmk1, hmk2, mkProfile_two] at hL ⊢
      rw [(hfam_Θ F u hu).2.2, (hfam_Y F u hu).2.1, (hfam_Θ F u hu).1]; exact hL
  let rhs_fam : ℝ → Fin 4 → ℂ := fun s ↦ Matrix.mulVec A₁ (z_fam Fc s)
  let w_fam : ℝ → Fin 4 → ℂ := duhamelSol A₀ rhs_fam v₁
  let dY : ℝ → ℂ := fun u ↦ w_fam u 0
  let dΘ : ℝ → ℂ := fun u ↦ w_fam u 2
  have hz_Fc_cont : Continuous (z_fam Fc) := by
    rw [show z_fam Fc = fun s ↦ Matrix.mulVec (NormedSpace.exp (s • A₀)) (v_fam Fc) from
      funext fun s ↦ by simp [z_fam, hA_fam0]]
    exact continuous_mulVec (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
      continuous_const
  have hrhs_fam_cont : Continuous rhs_fam := (mulVecCLM A₁).continuous.comp hz_Fc_cont
  obtain ⟨hdY_c2, hdΘ_c2, _, _, _, _, hdw1, hdw2⟩ :=
    duhamelSol_transverse_ode (kt2 := kt2) (gt3 := gt3) (nu := νc) (Fc := Fc) μ₀ hrhs_fam_cont
      (fun s ↦ by simp [rhs_fam, A₁, transverseMatC1, transverseMatC2, transverseMatCmu,
        dotProduct, Fin.sum_univ_four])
      (fun s ↦ by simp [rhs_fam, A₁, transverseMatC1, transverseMatC2, transverseMatCmu,
        dotProduct, Fin.sum_univ_four]) v₁
  have hw_deriv (u : ℝ) (i : Fin 4) : HasDerivAt (fun F ↦ z_fam F u i) (w_fam u i) Fc := by
    simpa [z_fam, w_fam, rhs_fam, hA_fam0] using
      hasDerivAt_exp_smul_mulVec_param (A := A_fam) (A₀ := A₀) (A₁ := A₁)
        (v := v_fam) (v₀ := v_fam Fc) (v₁ := v₁) hA_fam0 hA_entry_deriv rfl hv_fam_deriv u i
  have hderiv0 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun F ↦ Y_fam F u) (dY u) Fc ∧ HasDerivAt (fun F ↦ Θ_fam F u) (dΘ u) Fc :=
    fun u hu ↦
    ⟨(hw_deriv u 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦ (hfam_Y F u hu).1),
     (hw_deriv u 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦ (hfam_Θ F u hu).1)⟩
  have hderiv1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun F ↦ deriv (Y_fam F) u) (deriv dY u) Fc ∧
      HasDerivAt (fun F ↦ deriv (Θ_fam F) u) (deriv dΘ u) Fc := fun u hu ↦
    ⟨by rw [(hdw1 u).1]
        exact (hw_deriv u 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦
          (hfam_Y F u hu).2.1.trans ((hode_cof F).2.2.2.2.2.2.1 u).1),
     by rw [(hdw1 u).2]
        exact (hw_deriv u 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦
          (hfam_Θ F u hu).2.1.trans ((hode_cof F).2.2.2.2.2.2.1 u).2)⟩
  have hderiv2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun F ↦ iteratedDeriv 2 (Y_fam F) u) (iteratedDeriv 2 dY u) Fc ∧
        HasDerivAt (fun F ↦ iteratedDeriv 2 (Θ_fam F) u) (iteratedDeriv 2 dΘ u) Fc := fun u hu ↦ by
    have hmul (k : Fin 4) : HasDerivAt (fun F ↦ Matrix.mulVec (A_fam F) (z_fam F u) k)
        (Matrix.mulVec A₀ (w_fam u) k + Matrix.mulVec A₁ (z_fam Fc u) k) Fc :=
      (hasDerivAt_mulVec_entry hA_fam0 hA_entry_deriv rfl (hw_deriv u) k).congr_deriv (add_comm _ _)
    exact ⟨by rw [(hdw2 u).1, Pi.add_apply]
              exact (hmul 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦
                (hfam_Y F u hu).2.2.trans ((hode_cof F).2.2.2.2.2.2.2.1 u).1),
           by rw [(hdw2 u).2, Pi.add_apply]
              exact (hmul 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦
                (hfam_Θ F u hu).2.2.trans ((hode_cof F).2.2.2.2.2.2.2.1 u).2)⟩
  obtain ⟨_, hlam_beta⟩ := landauBeta_eq_deriv_eigenvalue hkt1 hgt3 hm hadj hN_ne hlam_Fc hY_Fc
    hΘ_Fc hlam_deriv hbc_near hode_near hdY_c2 hdΘ_c2 hderiv0 hderiv1 hderiv2
  exact ⟨lam, Y_fam, Θ_fam, dY, dΘ, hlam_Fc, hY_Fc, hΘ_Fc, hlam_beta, hbc_near, hode_near,
    hdY_c2, hdΘ_c2, hderiv0, hderiv1, hderiv2⟩

end Papers.arxiv_2605_14702
