module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Model Order Reduction for RBF Support Vector Machines

Formalization of Section 7.2 (§7.2, MOR on support vector machines) and Appendices A.4--A.5 of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`) under
standard Lean axioms.

## Main declarations

- **Gaussian RBF kernel & Kolmogorov RKHS (`§7.2`, `eq:svmFOM`)**: `svmDomain`, `complexToR2`,
  `norm_complexToR2_sub`, `rbfKernel`, `rbfKernel_eq_exp`, `rbfKernel_self`, `rbfKernel_posDef`,
  `rbfKernel_posSemidef`, `RbfRKHS`, `instRbfRKHS`, `scalarKer_rbfRKHS_apply`,
  `norm_scalarKer_rbfRKHS`, `scalarKer_rbfRKHS_linearIndependent`, `svmFomModel`.
- **Decision functions & error bounds (`§7.2`, `eq:relErr`, `eq:cond_agree_uniform`)**:
  `svmDecision`, `svmRelError`, `svmPointwiseMaxErr`, `svmPointwiseMaxErr_decision_eq`,
  `svmDecision_abs_sub_le_morError`, `svmPointwiseMaxErr_le_morError`.
- **Classification consistency certificates (`thm:svmRomMarginAgreement`,
  `cor:svmRomUniformMarginAgreement`, `thm:svmRomMarginAgreementV2`, Apps. A.4--A.5)**:
  `svmRomMarginAgreement`, `svmDecision_marginAgreement`, `svmRomUniformMarginAgreement`,
  `rbfSvm_uniformMarginAgreement`, `svmSubspace`, `svmError_eq_inner_orthogonal_projection`,
  `svmDecision_abs_sub_le_projError`, `svmRomMarginAgreementV2`,
  `orthProj_scalarKer_eq_zero_of_mem`, `uniformCert_implies_projCert`.
- **GMT orthogonal projection formula (`§7.2`, `eq:psumForRBF`)**: `svmGmtSystem`,
  `orthProj_scalarKer_eq_sub_sum_gmt`, `norm_sq_orthProj_scalarKer_eq`,
  `norm_orthProj_scalarKer_eq_sqrt`, `svmRomMarginAgreementV2_gmt`,
  `rbfSvm_marginAgreementV2_gmt`.

## Source correspondence

From `sections/experiments.tex` (`§7.2`, lines 164--440) and
`sections/appendix.tex` (`App. A.4--A.5`, lines 130--209):
- `eq:svmFOM`, `eq:relErr`, `eq:cond_agree_uniform`, `thm:svmRomMarginAgreement` (`app:svmMargin`),
  `cor:svmRomUniformMarginAgreement`, `thm:svmRomMarginAgreementV2` (`app:svmMarginV2`),
  `eq:psumForRBF`.
-/

public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section RbfKernelAndSpace

/-- Complex open unit disk `Ω = 𝔻` used as the normalized feature domain (`experiments.tex:189`). -/
def svmDomain : Set ℂ :=
  Metric.ball (0 : ℂ) 1

theorem svmDomain_def : svmDomain = Metric.ball (0 : ℂ) 1 := by rfl

@[simp, grind =]
theorem mem_svmDomain_iff {z : ℂ} : z ∈ svmDomain ↔ ‖z‖ < 1 := by
  rw [svmDomain_def, mem_ball_zero_iff]

/-- Linear isometric identification `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z` to
`![z.re, z.im]` (`experiments.tex:184-189`). -/
def complexToR2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]

@[simp, grind =]
theorem complexToR2_apply (z : ℂ) :
    complexToR2 z = WithLp.toLp 2 ![z.re, z.im] := by rfl

@[simp, grind =]
theorem complexToR2_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexToR2.symm v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  apply complexToR2.injective
  ext i
  fin_cases i <;> simp

theorem norm_complexToR2_sub (z w : ℂ) :
    ‖complexToR2 z - complexToR2 w‖ = ‖z - w‖ := by
  rw [← map_sub, complexToR2.norm_map]

/-- Gaussian RBF kernel `ξ(z, λ) = exp(-σ |z - λ|²)` on `ℂ` (`eq:svmFOM`). -/
def rbfKernel (σ : ℝ) (z w : ℂ) : ℝ :=
  RadialBasis.gaussianKernel σ (complexToR2 z) (complexToR2 w)

theorem rbfKernel_def (σ : ℝ) (z w : ℂ) :
    rbfKernel σ z w = RadialBasis.gaussianKernel σ (complexToR2 z) (complexToR2 w) := by rfl

/-- Closed-form exponential formula for `rbfKernel` (`eq:svmFOM`). -/
theorem rbfKernel_eq_exp (σ : ℝ) (z w : ℂ) :
    rbfKernel σ z w = Real.exp (-σ * ‖z - w‖ ^ 2) := by
  rw [rbfKernel_def, RadialBasis.gaussianKernel_def, norm_complexToR2_sub]

/-- Symmetry of the Gaussian RBF kernel. -/
theorem rbfKernel_symm (σ : ℝ) (z w : ℂ) :
    rbfKernel σ z w = rbfKernel σ w z := by
  rw [rbfKernel_def, rbfKernel_def, RadialBasis.gaussianKernel_symm]

/-- Diagonal normalization `ξ(z, z) = 1` (`experiments.tex:300`). -/
@[simp, grind =]
theorem rbfKernel_self (σ : ℝ) (z : ℂ) :
    rbfKernel σ z z = 1 := by
  rw [rbfKernel_def, RadialBasis.gaussianKernel_self]

theorem rbfKernel_pos (σ : ℝ) (z w : ℂ) :
    0 < rbfKernel σ z w := by
  rw [rbfKernel_eq_exp]
  exact Real.exp_pos _

/-- For `σ > 0` and any injective center tuple `lam : Fin r → ↥Ω`, the RBF Gram matrix is
strictly positive definite. -/
theorem rbfKernel_posDef {σ : ℝ} (hσ : 0 < σ) {Ω : Set ℂ} {r : ℕ} {lam : Fin r → ↥Ω}
    (hlam : Function.Injective lam) :
    Matrix.PosDef (fun i j : Fin r ↦ rbfKernel σ (lam i).1 (lam j).1) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    change star (rbfKernel σ (lam j).1 (lam i).1) = rbfKernel σ (lam i).1 (lam j).1
    rw [star_trivial, rbfKernel_symm]
  · cases r with
    | zero =>
      exact (hx (Subsingleton.elim x 0)).elim
    | succ N =>
      have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel
        (V := EuclideanSpace ℝ (Fin 2)) hσ
      have hpos := (Matrix.isStrictlyCPD_iff.mp hcpd).2 N
        (fun i ↦ complexToR2 (lam i).1)
        (complexToR2.injective.comp (Subtype.val_injective.comp hlam))
        (fun i ↦ x i)
        (fun h0 ↦ hx (Finsupp.ext fun i ↦ congrFun h0 i))
        (by simp)
      convert hpos using 1
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [rbfKernel_def]
      ring

/-- For `σ > 0` and any domain `Ω : Set ℂ`, the Gaussian RBF kernel is positive semidefinite on
`↥Ω`. -/
theorem rbfKernel_posSemidef {σ : ℝ} (hσ : 0 < σ) {Ω : Set ℂ} :
    Matrix.PosSemidef (fun z w : ↥Ω ↦ rbfKernel σ z.1 w.1) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · refine Matrix.ext fun z w ↦ ?_
    change star (rbfKernel σ w.1 z.1) = rbfKernel σ z.1 w.1
    rw [star_trivial, rbfKernel_symm]
  · let e : x.support ≃ Fin x.support.card := x.support.equivFin
    let lam : Fin x.support.card → ↥Ω := fun i ↦ (e.symm i).1
    have hpsd := (rbfKernel_posDef hσ (Subtype.val_injective.comp e.symm.injective)).posSemidef
    let c : Fin x.support.card →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ x (lam i))
    have hc : ∀ i, c i = x (lam i) := fun _ ↦ rfl
    have heq : (x.sum fun z xz ↦ x.sum fun w xw ↦ star xz * rbfKernel σ z.1 w.1 * xw) =
        c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * rbfKernel σ (lam i).1 (lam j).1 * cj := by
      have hc_sum : (c.sum fun i ci ↦ c.sum fun j cj ↦
            star ci * rbfKernel σ (lam i).1 (lam j).1 * cj) =
          ∑ i : Fin x.support.card, ∑ j : Fin x.support.card,
            star (c i) * rbfKernel σ (lam i).1 (lam j).1 * c j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [hc_sum]
      simp only [Finsupp.sum]
      rw [← Finset.sum_coe_sort x.support]
      have hsub : (∑ z : x.support, ∑ w ∈ x.support,
            star (x z.1) * rbfKernel σ z.1.1 w.1 * x w) =
          ∑ z : x.support, ∑ w : x.support,
            star (x z.1) * rbfKernel σ z.1.1 w.1.1 * x w.1 :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_coe_sort x.support _).symm
      rw [hsub, Fintype.sum_equiv e _ (fun i ↦ ∑ j : Fin x.support.card,
            star (c i) * rbfKernel σ (lam i).1 (lam j).1 * c j) fun z ↦
          Fintype.sum_equiv e _ _ fun w ↦ by simp [lam, hc]]
    exact heq ▸ hpsd.2 c

/-- Kolmogorov reproducing kernel Hilbert space on `↥Ω` generated by the Gaussian RBF kernel
`rbfKernel σ` (`§7.2`, `eq:svmFOM`). -/
abbrev RbfRKHS (σ : ℝ) (Ω : Set ℂ) (hσ : 0 < σ) :=
  (rbfKernel_posSemidef (Ω := Ω) hσ).KolmogorovSpace

/-- Canonical real RKHS instance on `RbfRKHS σ Ω hσ` from `Matrix.PosSemidef.rkhs`. -/
@[instance_reducible]
scoped instance instRbfRKHS (σ : ℝ) (Ω : Set ℂ) (hσ : 0 < σ) :
    RKHS ℝ (RbfRKHS σ Ω hσ) ↥Ω ℝ :=
  (rbfKernel_posSemidef (Ω := Ω) hσ).rkhs

/-- Reproducing kernel evaluation in `RbfRKHS` recovers `rbfKernel`. -/
theorem scalarKer_rbfRKHS_apply {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) (z w : ↥Ω) :
    RKHS.scalarKer (RbfRKHS σ Ω hσ) z w = rbfKernel σ z.1 w.1 := by
  rw [RKHS.scalarKer_apply]
  have h1 := Matrix.PosSemidef.rkhs_kernel_one (rbfKernel_posSemidef (Ω := Ω) hσ) w z
  exact h1.trans (rbfKernel_symm σ w.1 z.1)

/-- Every reproducing kernel slice in `RbfRKHS` has unit norm (`experiments.tex:300`). -/
theorem norm_scalarKer_rbfRKHS {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) (z : ↥Ω) :
    ‖RKHS.scalarKer (RbfRKHS σ Ω hσ) z‖ = 1 := by
  have hsq : ‖RKHS.scalarKer (RbfRKHS σ Ω hσ) z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.inner_scalarKer_left,
      scalarKer_rbfRKHS_apply, rbfKernel_self]
  nlinarith [norm_nonneg (RKHS.scalarKer (RbfRKHS σ Ω hσ) z)]

/-- Distinct centers `lam : Fin r → ↥Ω` yield linearly independent RBF kernel slices in
`RbfRKHS`. -/
theorem scalarKer_rbfRKHS_linearIndependent {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {r : ℕ}
    {lam : Fin r → ↥Ω} (hlam : Function.Injective lam) :
    LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer (RbfRKHS σ Ω hσ) (lam j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hc0
  let cf : Fin r →₀ ℝ := Finsupp.equivFunOnFinite.symm c
  have hcf : ∀ i, cf i = c i := fun _ ↦ rfl
  have hcne : cf ≠ 0 := by
    intro h
    apply hc0
    intro j
    simpa [hcf] using congrArg (fun f : Fin r →₀ ℝ ↦ f j) h
  have hpos := (rbfKernel_posDef hσ hlam).2 hcne
  have hzero : cf.sum (fun i ci ↦ cf.sum
      fun j cj ↦ star ci * rbfKernel σ (lam i).1 (lam j).1 * cj) = 0 := by
    have hsq : ⟪∑ i : Fin r, c i • RKHS.scalarKer (RbfRKHS σ Ω hσ) (lam i),
        ∑ j : Fin r, c j • RKHS.scalarKer (RbfRKHS σ Ω hσ) (lam j)⟫_ℝ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hsq
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RKHS.inner_scalarKer_left,
      scalarKer_rbfRKHS_apply] at hsq
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    convert hsq using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcf i, hcf j, star_trivial, conj_trivial, rbfKernel_symm σ (lam j).1 (lam i).1]
    ring
  exact hpos.ne' hzero

end RbfKernelAndSpace

section SvmDecisionAndErrors

/-- Nonconstant part `G = ∑ k, r_k ξ_{λ_k}` of the trained RBF--SVM in `RbfRKHS` (`eq:svmFOM`). -/
def svmFomModel {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {n : ℕ} (res : Fin n → ℝ) (lam : Fin n → ↥Ω) :
    RbfRKHS σ Ω hσ :=
  ∑ k : Fin n, res k • RKHS.scalarKer (RbfRKHS σ Ω hσ) (lam k)

theorem svmFomModel_def {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {n : ℕ} (res : Fin n → ℝ)
    (lam : Fin n → ↥Ω) :
    svmFomModel hσ res lam = ∑ k : Fin n, res k • RKHS.scalarKer (RbfRKHS σ Ω hσ) (lam k) := by
  rfl

theorem svmFomModel_apply {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {n : ℕ} (res : Fin n → ℝ)
    (lam : Fin n → ↥Ω) (z : ↥Ω) :
    svmFomModel hσ res lam z = ∑ k : Fin n, res k * rbfKernel σ z.1 (lam k).1 := by
  rw [svmFomModel_def, ← RKHS.inner_scalarKer_left, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, RKHS.inner_scalarKer_left, scalarKer_rbfRKHS_apply, rbfKernel_symm]

theorem svmFomModel_apply_exp {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {n : ℕ} (res : Fin n → ℝ)
    (lam : Fin n → ↥Ω) (z : ↥Ω) :
    svmFomModel hσ res lam z =
      ∑ k : Fin n, res k * Real.exp (-σ * ‖z.1 - (lam k).1‖ ^ 2) := by
  simp_rw [svmFomModel_apply, rbfKernel_eq_exp]

/-- SVM decision function `D(z) = G(z) + b` on an arbitrary real RKHS (`eq:svmFOM`). -/
def svmDecision {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (G : H) (b : ℝ) (z : X) : ℝ :=
  G z + b

theorem svmDecision_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (G : H) (b : ℝ) (z : X) :
    svmDecision G b z = G z + b := by rfl

@[simp, grind =]
theorem svmDecision_apply {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (G : H) (b : ℝ) (z : X) :
    svmDecision G b z = G z + b := by rfl

theorem svmDecision_sub {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (G Gr : H) (b : ℝ) (z : X) :
    svmDecision G b z - svmDecision Gr b z = (G - Gr) z := by
  simp [svmDecision_apply]

/-- Relative RKHS approximation error `‖G - G_r‖ / ‖G‖` (`eq:relErr`). -/
def svmRelError {H : Type*} [NormedAddCommGroup H] (G Gr : H) : ℝ :=
  morError G Gr / ‖G‖

theorem svmRelError_def {H : Type*} [NormedAddCommGroup H] (G Gr : H) :
    svmRelError G Gr = morError G Gr / ‖G‖ := by rfl

theorem svmRelError_nonneg {H : Type*} [NormedAddCommGroup H] (G Gr : H) :
    0 ≤ svmRelError G Gr := by
  rw [svmRelError_def]
  exact div_nonneg (morError_nonneg G Gr) (norm_nonneg G)

theorem morError_eq_svmRelError_mul_norm {H : Type*} [NormedAddCommGroup H] {G Gr : H}
    (hG : G ≠ 0) : morError G Gr = svmRelError G Gr * ‖G‖ := by
  rw [svmRelError_def, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hG)]

/-- Pointwise maximum decision error `\mathcal{E}_{\mathrm{pt}}(D_r; Z)` on a finite input
tuple `Z : Fin N → X` (`experiments.tex:244-255`). -/
def svmPointwiseMaxErr {X : Type*} {N : ℕ} (D Dr : X → ℝ) (Z : Fin N → X) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h fun m ↦ |D (Z m) - Dr (Z m)|
  else 0

theorem svmPointwiseMaxErr_def {X : Type*} {N : ℕ} (D Dr : X → ℝ) (Z : Fin N → X) :
    svmPointwiseMaxErr D Dr Z =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.sup' h fun m ↦ |D (Z m) - Dr (Z m)|
      else 0 := by rfl

theorem svmPointwiseMaxErr_nonneg {X : Type*} {N : ℕ} (D Dr : X → ℝ) (Z : Fin N → X) :
    0 ≤ svmPointwiseMaxErr D Dr Z := by
  rw [svmPointwiseMaxErr_def]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |D (Z m) - Dr (Z m)|) hm)
  · exact le_rfl

theorem abs_sub_le_svmPointwiseMaxErr {X : Type*} {N : ℕ} (D Dr : X → ℝ) (Z : Fin N → X)
    (m : Fin N) :
    |D (Z m) - Dr (Z m)| ≤ svmPointwiseMaxErr D Dr Z := by
  rw [svmPointwiseMaxErr_def]
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨m, Finset.mem_univ m⟩
  simp only [h, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ |D (Z k) - Dr (Z k)|) (Finset.mem_univ m)

/-- Shared-bias identity `\mathcal{E}_{\mathrm{pt}}(D_r; Z) = \mathcal{E}_{\mathrm{pt}}(G_r; Z)`
(`experiments.tex:244-255`). -/
theorem svmPointwiseMaxErr_decision_eq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {N : ℕ} (G Gr : H) (b : ℝ) (Z : Fin N → X) :
    svmPointwiseMaxErr (svmDecision G b) (svmDecision Gr b) Z =
      svmPointwiseMaxErr (fun z ↦ G z) (fun z ↦ Gr z) Z := by
  simp only [svmPointwiseMaxErr_def, svmDecision_apply]
  congr 1
  ext m
  ring_nf

/-- Unit-diagonal reproducing kernels yield unit-norm kernel slices (`experiments.tex:300`). -/
theorem norm_scalarKer_eq_one_of_diag_eq_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    ‖RKHS.scalarKer H z‖ = 1 := by
  have hsq : ‖RKHS.scalarKer H z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.inner_scalarKer_left, hz]
  nlinarith [norm_nonneg (RKHS.scalarKer H z)]

/-- Uniform pointwise RKHS error bound `|D(z) - D_r(z)| ≤ ‖G - G_r‖` when `ξ(z, z) = 1`
(`eq:cond_agree_uniform`). -/
theorem svmDecision_abs_sub_le_morError {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (G Gr : H) (b : ℝ) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    |svmDecision G b z - svmDecision Gr b z| ≤ morError G Gr := by
  rw [svmDecision_sub, ← RKHS.inner_scalarKer_left]
  calc |⟪RKHS.scalarKer H z, G - Gr⟫_ℝ|
      ≤ ‖RKHS.scalarKer H z‖ * ‖G - Gr‖ := abs_real_inner_le_norm _ _
    _ = morError G Gr := by
      rw [norm_scalarKer_eq_one_of_diag_eq_one hz, one_mul, morError_def]

/-- Pointwise decision error over any dataset `Z` is bounded by `morError G Gr` when the kernel
has unit diagonal on `Z` (`experiments.tex:256-260`, `eq:cond_agree_uniform`). -/
theorem svmPointwiseMaxErr_le_morError {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {N : ℕ} (G Gr : H) (b : ℝ)
    (Z : Fin N → X) (hZ : ∀ m : Fin N, RKHS.scalarKer H (Z m) (Z m) = 1) :
    svmPointwiseMaxErr (svmDecision G b) (svmDecision Gr b) Z ≤ morError G Gr := by
  rw [svmPointwiseMaxErr_def]
  split_ifs with h
  · exact Finset.sup'_le h _ fun m _ ↦ svmDecision_abs_sub_le_morError G Gr b (hZ m)
  · exact morError_nonneg G Gr

/-- RBF--RKHS specialization of `eq:cond_agree_uniform`. -/
theorem rbfSvm_decision_abs_sub_le_morError {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ)
    (G Gr : RbfRKHS σ Ω hσ) (b : ℝ) (z : ↥Ω) :
    |svmDecision G b z - svmDecision Gr b z| ≤ morError G Gr :=
  svmDecision_abs_sub_le_morError G Gr b (by rw [scalarKer_rbfRKHS_apply, rbfKernel_self])

/-- RBF--RKHS specialization of `svmPointwiseMaxErr_le_morError`. -/
theorem rbfSvm_pointwiseMaxErr_le_morError {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {N : ℕ}
    (G Gr : RbfRKHS σ Ω hσ) (b : ℝ) (Z : Fin N → ↥Ω) :
    svmPointwiseMaxErr (svmDecision G b) (svmDecision Gr b) Z ≤ morError G Gr :=
  svmPointwiseMaxErr_le_morError G Gr b Z fun _ ↦ by
    rw [scalarKer_rbfRKHS_apply, rbfKernel_self]

end SvmDecisionAndErrors

section MarginCertificates

/-- **Simple pointwise classification certificate** (`thm:svmRomMarginAgreement`, `App. A.4`):
if `|D_r(z)| > |D(z) - D_r(z)|`, then `sgn(D(z)) = sgn(D_r(z))`. -/
theorem svmRomMarginAgreement {X : Type*} (D Dr : X → ℝ) {z : X}
    (h : |D z - Dr z| < |Dr z|) :
    Real.sign (D z) = Real.sign (Dr z) := by
  rcases lt_trichotomy (Dr z) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg] at h
    have hD : D z < 0 := by linarith [(abs_lt.mp h).2]
    rw [Real.sign_of_neg hD, Real.sign_of_neg hneg]
  · simp only [hzero, abs_zero] at h
    exact absurd h (not_lt_of_ge (abs_nonneg _))
  · rw [abs_of_pos hpos] at h
    have hD : 0 < D z := by linarith [(abs_lt.mp h).1]
    rw [Real.sign_of_pos hD, Real.sign_of_pos hpos]

/-- RKHS decision-function form of `thm:svmRomMarginAgreement`. -/
theorem svmDecision_marginAgreement {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (G Gr : H) (b : ℝ) {z : X}
    (h : |svmDecision G b z - svmDecision Gr b z| < |svmDecision Gr b z|) :
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) :=
  svmRomMarginAgreement (svmDecision G b) (svmDecision Gr b) h

/-- **Uniform classification certificate** (`cor:svmRomUniformMarginAgreement`):
if `ξ(z, z) = 1` and `|D_r(z)| > ‖G - G_r‖`, then `sgn(D(z)) = sgn(D_r(z))`. -/
theorem svmRomUniformMarginAgreement {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (G Gr : H) (b : ℝ) {z : X}
    (hz : RKHS.scalarKer H z z = 1) (h : morError G Gr < |svmDecision Gr b z|) :
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) :=
  svmDecision_marginAgreement G Gr b
    ((svmDecision_abs_sub_le_morError G Gr b hz).trans_lt h)

/-- RBF--RKHS specialization of `cor:svmRomUniformMarginAgreement`. -/
theorem rbfSvm_uniformMarginAgreement {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ)
    (G Gr : RbfRKHS σ Ω hσ) (b : ℝ) (z : ↥Ω) (h : morError G Gr < |svmDecision Gr b z|) :
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) :=
  svmRomUniformMarginAgreement G Gr b (by rw [scalarKer_rbfRKHS_apply, rbfKernel_self]) h

/-- Reduced kernel-slice subspace `V_r^{\tilde{\lambda}} = span {ξ_{\tilde{\lambda}_0}, ...,
ξ_{\tilde{\lambda}_{r-1}}}` packaged as a `ClosedSubmodule ℝ H` (`experiments.tex:354-360`). -/
def svmSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) : ClosedSubmodule ℝ H :=
  ⟨Submodule.span ℝ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (lam j)), by
    have : FiniteDimensional ℝ
        (Submodule.span ℝ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (lam j))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact Submodule.isClosed_of_finiteDimensional _⟩

theorem svmSubspace_coe {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) :
    (svmSubspace H lam : Submodule ℝ H) =
      Submodule.span ℝ (Set.range fun j : Fin r ↦ RKHS.scalarKer H (lam j)) := by rfl

theorem scalarKer_mem_svmSubspace {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) (j : Fin r) :
    RKHS.scalarKer H (lam j) ∈ (svmSubspace H lam : Submodule ℝ H) := by
  rw [svmSubspace_coe]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- General closed-subspace projection error identity: when `G_r = P_V[G]`,
`(G - G_r)(z) = ⟪G - G_r, P_{Vᗮ}[ξ_z]⟫` (`App. A.5`, also covering the Remark after
`thm:svmRomMarginAgreementV2`). -/
theorem svmError_eq_inner_orthogonal_projection_of_submodule {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (G : H) (z : X) :
    let Gr : H := (V.starProjection G : H)
    (G - Gr) z = ⟪G - Gr, (Vᗮ.starProjection (RKHS.scalarKer H z) : H)⟫_ℝ := by
  intro Gr
  rw [← RKHS.inner_scalarKer_left, real_inner_comm]
  have hdecomp : RKHS.scalarKer H z =
      V.starProjection (RKHS.scalarKer H z) + Vᗮ.starProjection (RKHS.scalarKer H z) :=
    (Submodule.starProjection_add_starProjection_orthogonal (RKHS.scalarKer H z)).symm
  have horth : ⟪G - Gr, V.starProjection (RKHS.scalarKer H z)⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero G _ (Submodule.starProjection_apply_mem V _)
  conv_lhs => rw [hdecomp]
  rw [inner_add_right, horth, zero_add]

/-- Projection-based error identity on `V_r = svmSubspace H lam` (`App. A.5`). -/
theorem svmError_eq_inner_orthogonal_projection {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X)
    (G : H) (z : X) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    (G - Gr) z = ⟪G - Gr, (V_rᗮ.starProjection (RKHS.scalarKer H z) : H)⟫_ℝ :=
  svmError_eq_inner_orthogonal_projection_of_submodule (svmSubspace H lam : Submodule ℝ H) G z

/-- Projection-based pointwise decision error bound
`|D(z) - D_r(z)| ≤ ‖G - G_r‖ ‖P_{V_r^⊥}[ξ_z]‖` (`eq:csbound` in `App. A.5`). -/
theorem svmDecision_abs_sub_le_projError {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X)
    (G : H) (b : ℝ) (z : X) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    |svmDecision G b z - svmDecision Gr b z| ≤
      morError G Gr * ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ := by
  intro V_r Gr
  rw [svmDecision_sub, svmError_eq_inner_orthogonal_projection lam G z, morError_def]
  exact abs_real_inner_le_norm _ _

/-- **Projection-based classification certificate** (`thm:svmRomMarginAgreementV2`, `App. A.5`):
for `G_r = P_{V_r}[G]`, if `|D_r(z)| > ‖G - G_r‖ ‖P_{V_r^⊥}[ξ_z]‖`, then
`sgn(D(z)) = sgn(D_r(z))`. -/
theorem svmRomMarginAgreementV2 {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) (G : H) (b : ℝ) {z : X}
    (h : let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
      let Gr : H := (V_r.starProjection G : H)
      morError G Gr * ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ < |svmDecision Gr b z|) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) := by
  intro V_r Gr
  exact svmDecision_marginAgreement G Gr b
    ((svmDecision_abs_sub_le_projError lam G b z).trans_lt h)

/-- Vanishing of the orthogonal projection factor whenever `ξ_z ∈ V_r`
(`experiments.tex:377-379`). -/
theorem orthProj_scalarKer_eq_zero_of_mem {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) {z : X}
    (hz : RKHS.scalarKer H z ∈ (svmSubspace H lam : Submodule ℝ H)) :
    (svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H z) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero hz

theorem norm_orthProj_scalarKer_eq_zero_of_mem {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) {z : X}
    (hz : RKHS.scalarKer H z ∈ (svmSubspace H lam : Submodule ℝ H)) :
    ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H z)‖ = 0 := by
  rw [orthProj_scalarKer_eq_zero_of_mem lam hz, norm_zero]

/-- At every reduced kernel center `z = lam j`, the orthogonal projection factor vanishes and the
projected ROM interpolates the FOM decision value (`experiments.tex:377-379`). -/
theorem orthProj_scalarKer_apply_node_eq_zero {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X)
    (j : Fin r) :
    ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H (lam j))‖ = 0 :=
  norm_orthProj_scalarKer_eq_zero_of_mem lam (scalarKer_mem_svmSubspace lam j)

theorem svmDecision_eq_at_node {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) (G : H) (b : ℝ) (j : Fin r) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    svmDecision Gr b (lam j) = svmDecision G b (lam j) := by
  intro V_r Gr
  have hle := svmDecision_abs_sub_le_projError lam G b (lam j)
  dsimp only at hle
  rw [orthProj_scalarKer_apply_node_eq_zero lam j, mul_zero] at hle
  have hsub : svmDecision G b (lam j) - svmDecision Gr b (lam j) = 0 :=
    abs_nonpos_iff.mp hle
  linarith

/-- The projection factor is bounded above by `1` whenever `ξ(z, z) = 1`, so the projection-based
certificate is tighter than the uniform certificate (`experiments.tex:380-382, 425-431`). -/
theorem norm_orthProj_scalarKer_le_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H z)‖ ≤ 1 := by
  let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
  calc ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖
      ≤ ‖RKHS.scalarKer H z‖ := V_rᗮ.norm_starProjection_apply_le _
    _ = 1 := norm_scalarKer_eq_one_of_diag_eq_one hz

theorem projErr_le_morError {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) (G Gr : H) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    morError G Gr *
        ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H z)‖ ≤
      morError G Gr := by
  calc morError G Gr *
        ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection (RKHS.scalarKer H z)‖
      ≤ morError G Gr * 1 :=
        mul_le_mul_of_nonneg_left (norm_orthProj_scalarKer_le_one lam hz) (morError_nonneg G Gr)
    _ = morError G Gr := mul_one _

/-- Hierarchical certification: any point certified by `cor:svmRomUniformMarginAgreement` is
automatically certified by `thm:svmRomMarginAgreementV2` (`experiments.tex:425-431`). -/
theorem uniformCert_implies_projCert {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X)
    (G : H) (b : ℝ) {z : X} (hz : RKHS.scalarKer H z z = 1) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    morError G Gr < |svmDecision Gr b z| →
      morError G Gr * ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ < |svmDecision Gr b z| :=
  fun h ↦ (projErr_le_morError lam G _ hz).trans_lt h

end MarginCertificates

section GmtOrthogonalProjection

/-- Real GMT orthonormal system `φ_j = gramSchmidtNormed ℝ (fun j ↦ RKHS.scalarKer H (lam j))`
(`experiments.tex:385`). -/
def svmGmtSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) : Fin r → H :=
  gramSchmidtNormed ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))

theorem svmGmtSystem_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) :
    svmGmtSystem H lam =
      gramSchmidtNormed ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j)) := by rfl

theorem svmGmtSystem_orthonormal {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) :
    Orthonormal ℝ (svmGmtSystem H lam) := by
  rw [svmGmtSystem_def]
  exact gramSchmidtNormed_orthonormal hli

theorem span_svmGmtSystem_eq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} (lam : Fin r → X) :
    Submodule.span ℝ (Set.range (svmGmtSystem H lam)) =
      (svmSubspace H lam : Submodule ℝ H) := by
  rw [svmGmtSystem_def, span_gramSchmidtNormed_range, span_gramSchmidt, svmSubspace_coe]

/-- GMT orthogonal projection expansion (`eq:psumForRBF`, `experiments.tex:386-393`):
`P_{V_r^⊥}[ξ_z] = ξ_z - ∑ j, φ_j(z) • φ_j`. -/
theorem orthProj_scalarKer_eq_sub_sum_gmt {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) (z : X) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let φ : Fin r → H := svmGmtSystem H lam
    V_rᗮ.starProjection (RKHS.scalarKer H z) =
      RKHS.scalarKer H z - ∑ j : Fin r, (φ j z) • φ j := by
  intro V_r φ
  have hon : Orthonormal ℝ φ := svmGmtSystem_orthonormal hli
  have hspan : Submodule.span ℝ (Set.range φ) = V_r := span_svmGmtSystem_eq lam
  rw [Submodule.starProjection_orthogonal_val, hon.starProjection_apply_eq_sum hspan]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, RKHS.inner_scalarKer_left]

/-- Exact squared-norm formula for the GMT orthogonal projection factor (`experiments.tex:394-398`):
`‖P_{V_r^⊥}[ξ_z]‖² = 1 - ∑ j, φ_j(z)²` when `ξ(z, z) = 1`. -/
theorem norm_sq_orthProj_scalarKer_eq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let φ : Fin r → H := svmGmtSystem H lam
    ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ ^ 2 = 1 - ∑ j : Fin r, (φ j z) ^ 2 := by
  intro V_r φ
  have hon : Orthonormal ℝ φ := svmGmtSystem_orthonormal hli
  have hspan : Submodule.span ℝ (Set.range φ) = V_r := span_svmGmtSystem_eq lam
  have horth : ⟪V_r.starProjection (RKHS.scalarKer H z),
      V_rᗮ.starProjection (RKHS.scalarKer H z)⟫_ℝ = 0 := by
    have hmem : V_rᗮ.starProjection (RKHS.scalarKer H z) ∈ V_rᗮ :=
      Submodule.starProjection_apply_mem V_rᗮ _
    exact (Submodule.mem_orthogonal V_r _).mp hmem _ (Submodule.starProjection_apply_mem V_r _)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [Submodule.starProjection_add_starProjection_orthogonal] at hpyth
  simp_rw [← sq] at hpyth
  have hnorm_ker : ‖RKHS.scalarKer H z‖ ^ 2 = 1 := by
    rw [norm_scalarKer_eq_one_of_diag_eq_one hz, one_pow]
  have hproj_norm : ‖V_r.starProjection (RKHS.scalarKer H z)‖ ^ 2 =
      ∑ j : Fin r, (φ j z) ^ 2 := by
    rw [hon.norm_starProjection_sq_eq_sum hspan]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, RKHS.inner_scalarKer_left, Real.norm_eq_abs, sq_abs]
  linarith

theorem sum_sq_svmGmtSystem_le_one {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    ∑ j : Fin r, (svmGmtSystem H lam j z) ^ 2 ≤ 1 := by
  have hsq := norm_sq_orthProj_scalarKer_eq hli hz
  have hnonneg : 0 ≤ ‖(svmSubspace H lam : Submodule ℝ H)ᗮ.starProjection
      (RKHS.scalarKer H z)‖ ^ 2 := sq_nonneg _
  linarith

/-- Square-root GMT formula `‖P_{V_r^⊥}[ξ_z]‖ = √(1 - ∑ j, φ_j(z)²)`
(`experiments.tex:401-407`). -/
theorem norm_orthProj_scalarKer_eq_sqrt {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) {z : X}
    (hz : RKHS.scalarKer H z z = 1) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let φ : Fin r → H := svmGmtSystem H lam
    ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ =
      Real.sqrt (1 - ∑ j : Fin r, (φ j z) ^ 2) := by
  intro V_r φ
  rw [← Real.sqrt_sq (norm_nonneg (V_rᗮ.starProjection (RKHS.scalarKer H z))),
    norm_sq_orthProj_scalarKer_eq hli hz]

/-- Evaluable GMT projection-based classification certificate (`experiments.tex:401-408`):
`|D_r(z)| > ‖G - G_r‖ √(1 - ∑ j, φ_j(z)²) → sgn(D(z)) = sgn(D_r(z))`. -/
theorem svmRomMarginAgreementV2_gmt {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {r : ℕ} {lam : Fin r → X}
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ RKHS.scalarKer H (lam j))) (G : H) (b : ℝ)
    {z : X} (hz : RKHS.scalarKer H z z = 1)
    (h : let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
      let Gr : H := (V_r.starProjection G : H)
      let φ : Fin r → H := svmGmtSystem H lam
      morError G Gr * Real.sqrt (1 - ∑ j : Fin r, (φ j z) ^ 2) < |svmDecision Gr b z|) :
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) := by
  intro V_r Gr
  apply svmRomMarginAgreementV2 lam G b
  dsimp only
  rw [norm_orthProj_scalarKer_eq_sqrt hli hz]
  exact h

/-- RBF--RKHS specialization of the GMT orthogonal projection formula (`eq:psumForRBF`). -/
theorem rbfSvm_orthProj_scalarKer_eq_sub_sum_gmt {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {r : ℕ}
    {lam : Fin r → ↥Ω} (hlam : Function.Injective lam) (z : ↥Ω) :
    let H := RbfRKHS σ Ω hσ
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let φ : Fin r → H := svmGmtSystem H lam
    V_rᗮ.starProjection (RKHS.scalarKer H z) =
      RKHS.scalarKer H z - ∑ j : Fin r, (φ j z) • φ j :=
  orthProj_scalarKer_eq_sub_sum_gmt (scalarKer_rbfRKHS_linearIndependent hσ hlam) z

/-- RBF--RKHS specialization of the GMT projection-norm square-root formula. -/
theorem rbfSvm_norm_orthProj_scalarKer_eq_sqrt {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {r : ℕ}
    {lam : Fin r → ↥Ω} (hlam : Function.Injective lam) (z : ↥Ω) :
    let H := RbfRKHS σ Ω hσ
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let φ : Fin r → H := svmGmtSystem H lam
    ‖V_rᗮ.starProjection (RKHS.scalarKer H z)‖ =
      Real.sqrt (1 - ∑ j : Fin r, (φ j z) ^ 2) :=
  norm_orthProj_scalarKer_eq_sqrt (scalarKer_rbfRKHS_linearIndependent hσ hlam)
    (by rw [scalarKer_rbfRKHS_apply, rbfKernel_self])

/-- RBF--RKHS specialization of the GMT projection-based classification certificate on `Ω`
(e.g. `Ω = svmDomain = Metric.ball (0 : ℂ) 1`). -/
theorem rbfSvm_marginAgreementV2_gmt {σ : ℝ} {Ω : Set ℂ} (hσ : 0 < σ) {r : ℕ} {lam : Fin r → ↥Ω}
    (hlam : Function.Injective lam) (G : RbfRKHS σ Ω hσ) (b : ℝ) (z : ↥Ω)
    (h : let H := RbfRKHS σ Ω hσ
      let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
      let Gr : H := (V_r.starProjection G : H)
      let φ : Fin r → H := svmGmtSystem H lam
      morError G Gr * Real.sqrt (1 - ∑ j : Fin r, (φ j z) ^ 2) < |svmDecision Gr b z|) :
    let H := RbfRKHS σ Ω hσ
    let V_r : Submodule ℝ H := (svmSubspace H lam : Submodule ℝ H)
    let Gr : H := (V_r.starProjection G : H)
    Real.sign (svmDecision G b z) = Real.sign (svmDecision Gr b z) :=
  svmRomMarginAgreementV2_gmt (scalarKer_rbfRKHS_linearIndependent hσ hlam) G b
    (by rw [scalarKer_rbfRKHS_apply, rbfKernel_self]) h

end GmtOrthogonalProjection

section NonVacuityWitness

/-- Non-vacuity witness on `svmDomain = Metric.ball (0 : ℂ) 1`: two distinct centers `0` and
`1/2` in `svmDomain` generate linearly independent kernel slices in
`RbfRKHS 1 svmDomain one_pos`. -/
theorem rbfRKHS_svmDomain_two_centers_linearIndependent :
    let lam : Fin 2 → ↥svmDomain :=
      ![⟨0, by simp⟩, ⟨(1 / 2 : ℂ), by simp; norm_num⟩]
    LinearIndependent ℝ (fun j : Fin 2 ↦ RKHS.scalarKer (RbfRKHS 1 svmDomain one_pos) (lam j)) :=
  scalarKer_rbfRKHS_linearIndependent one_pos fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Non-vacuity witness for `rbfSvm_marginAgreementV2_gmt` on `svmDomain`: for `G = ξ_{1/2}`,
`V_r = span {ξ_0}`, and `z = 0`, the GMT projection-based certificate certifies sign agreement. -/
theorem rbfSvm_svmDomain_marginAgreementV2_witness :
    let H := RbfRKHS 1 svmDomain one_pos
    let lam : Fin 1 → ↥svmDomain := ![⟨0, by simp⟩]
    let z0 : ↥svmDomain := ⟨0, by simp⟩
    let G : H := svmFomModel one_pos ![1] ![⟨(1 / 2 : ℂ), by simp; norm_num⟩]
    let Gr : H := ((svmSubspace H lam : Submodule ℝ H).starProjection G : H)
    Real.sign (svmDecision G 0 z0) = Real.sign (svmDecision Gr 0 z0) := by
  intro H lam z0 G Gr
  have hlam : Function.Injective lam := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  refine rbfSvm_marginAgreementV2_gmt one_pos hlam G 0 z0 ?_
  dsimp only
  have hsqrt : Real.sqrt (1 - ∑ j : Fin 1, (svmGmtSystem H lam j z0) ^ 2) = 0 := by
    rw [← rbfSvm_norm_orthProj_scalarKer_eq_sqrt one_pos hlam z0]
    exact orthProj_scalarKer_apply_node_eq_zero lam 0
  have hGz : 0 < G z0 := by
    dsimp only [G]
    rw [svmFomModel_apply]
    simp [rbfKernel_pos]
  have hGrz : svmDecision Gr 0 z0 = G z0 := by
    have heq := svmDecision_eq_at_node lam G 0 0
    simpa [lam, z0, svmDecision_apply] using heq
  rw [hsqrt, mul_zero, hGrz, abs_of_pos hGz]
  exact hGz

end NonVacuityWitness

end Papers.arxiv_2610_28224
