module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20109.QAP
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.GroupTheory.Perm.Fin

/-!
# Lawler vs Koopmans–Beckmann QAP, IPFP Line Search, and Autoregressive AR-Seq

Formalization under standard Lean axioms of the baseline formulations and Appendix B.2
constructions:

1. **Lawler QAP vs. Koopmans–Beckmann QAP (including erratum and sharp repair)**:
   Canonical vectorizations `Matrix.vecCol`, `Matrix.vecRow`, and `Matrix.vec`,
   `lawlerQapCost`, explicit `Fin 2` counterexamples
   (`erratum_lawler_koopmans_beckmann_counterexample` and
   `erratum_lawler_koopmans_beckmann_row_counterexample`) showing that $K = D^\top \otimes F$ does
   not match Koopmans–Beckmann QAP in general, together with the exact identities
   `lawlerQapCost_kronecker_eq_qapFrobeniusCost` ($K = D \otimes F$ for `Matrix.vecCol`),
   `lawlerQapCost_kronecker_vec_eq_qapFrobeniusCost` (for Mathlib `Matrix.vec`),
   `lawlerQapCost_kronecker_row_eq_qapFrobeniusCost` ($K = F \otimes D$ for `Matrix.vecRow`),
   `lawlerQapCost_transpose_kronecker_eq`, and `lawlerQapCost_transpose_kronecker_eq_of_isSymm`.
2. **IPFP for Koopmans–Beckmann QAP**:
   Matrix gradient `ipfpGrad`, Fréchet/gradient theorem `hasGradientAt_qapFrobeniusCost`,
   exact line-search quadratic expansion (`ipfpQuadA`, `ipfpQuadB`, `qapFrobeniusCost_line_eq`,
   `ipfpQuadB_eq_inner`), exact step-size optimality (`ipfpStepSize`, `ipfpStepSize_mem_Icc`,
   `ipfpStepSize_minimizes`, `ipfpStep_cost_le`), and Birkhoff-polytope convex-hull invariance,
   `doublyStochastic` bridge, and Hungarian descent (`permMatrix_mem_convexHull`,
   `isBinaryDoublyStochastic_mem_convexHull`, `ipfp_convexHull_mem_step`,
   `ipfp_hungarian_quadB_nonpos`, `ipfp_hungarian_step_descent`,
   `convexHull_permMatrix_eq_doublyStochastic`, `ipfp_doublyStochastic_mem_step`,
   `ipfp_hungarian_step_descent_doublyStochastic`).
3. **Autoregressive AR-Seq permutation distribution**:
   Definition `arSeqProb`, positivity (`arSeqProb_pos`), normalization (`sum_arSeqProb_eq_one`),
   `isProbDist_arSeqProb`, and `arSeqPMF`.
4. **Concrete `Fin 2` witnesses**:
   Explicit `Fin 2` verifications of `ipfpStepSize_minimizes`, `ipfp_hungarian_step_descent`, and
   `arSeqProb` normalization.
-/

public section

namespace Papers.arxiv_2604_20109

open Finset
open scoped Matrix Kronecker Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### Lawler QAP vs. Koopmans–Beckmann QAP -/

section LawlerVsKoopmansBeckmann

/-- Lawler's quadratic assignment objective $v^\top K v$. -/
def lawlerQapCost {α : Type*} [Fintype α] (K : Matrix α α ℝ) (v : α → ℝ) : ℝ :=
  v ⬝ᵥ (K *ᵥ v)

/-- Function-level definition of `lawlerQapCost`. -/
theorem lawlerQapCost_def {α : Type*} [Fintype α] (K : Matrix α α ℝ) :
    lawlerQapCost K = fun v ↦ v ⬝ᵥ (K *ᵥ v) := by rfl

/-- Evaluation formula for `lawlerQapCost`. -/
@[simp, grind =]
theorem lawlerQapCost_apply {α : Type*} [Fintype α] (K : Matrix α α ℝ) (v : α → ℝ) :
    lawlerQapCost K v = v ⬝ᵥ (K *ᵥ v) := by rfl

/-- Exact Lawler representation of Koopmans–Beckmann QAP under column-major vectorization:
$K = D \otimes F$. -/
theorem lawlerQapCost_kronecker_eq_qapFrobeniusCost {ι : Type*} [Fintype ι]
    (F D X : Matrix ι ι ℝ) :
    lawlerQapCost (D ⊗ₖ F) (Matrix.vecCol X) = qapFrobeniusCost F D X := by
  rw [lawlerQapCost_apply, qapFrobeniusCost_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.vecCol_apply,
    Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact Lawler representation of Koopmans–Beckmann QAP using Mathlib's `Matrix.vec`:
$K = D \otimes F$. -/
theorem lawlerQapCost_kronecker_vec_eq_qapFrobeniusCost {ι : Type*} [Fintype ι]
    (F D X : Matrix ι ι ℝ) :
    lawlerQapCost (D ⊗ₖ F) X.vec = qapFrobeniusCost F D X := by
  rw [← Matrix.vecCol_eq_vec]
  exact lawlerQapCost_kronecker_eq_qapFrobeniusCost F D X

/-- Exact Lawler representation of Koopmans–Beckmann QAP under row-major vectorization:
$K = F \otimes D$. -/
theorem lawlerQapCost_kronecker_row_eq_qapFrobeniusCost {ι : Type*} [Fintype ι]
    (F D X : Matrix ι ι ℝ) :
    lawlerQapCost (F ⊗ₖ D) (Matrix.vecRow X) = qapFrobeniusCost F D X := by
  rw [lawlerQapCost_apply, qapFrobeniusCost_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.vecRow_apply,
    Matrix.kronecker_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- With $K = D^\top \otimes F$ and column-major vectorization, Lawler's QAP equals
`qapFrobeniusCost F Dᵀ X`. -/
theorem lawlerQapCost_transpose_kronecker_eq {ι : Type*} [Fintype ι] (F D X : Matrix ι ι ℝ) :
    lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecCol X) = qapFrobeniusCost F Dᵀ X :=
  lawlerQapCost_kronecker_eq_qapFrobeniusCost F Dᵀ X

private lemma qapFrobeniusCost_transpose_middle {ι : Type*} [Fintype ι]
    (F D X : Matrix ι ι ℝ) :
    qapFrobeniusCost F Dᵀ X = qapFrobeniusCost Fᵀ D X := by
  rw [qapFrobeniusCost_eq_trace, qapFrobeniusCost_eq_trace, Matrix.transpose_transpose,
    ← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc X D Xᵀ]

/-- Under symmetry `D.IsSymm ∨ F.IsSymm`, $K = D^\top \otimes F$ with column-major vectorization
recovers `qapFrobeniusCost F D X`. -/
theorem lawlerQapCost_transpose_kronecker_eq_of_isSymm {ι : Type*} [Fintype ι]
    {F D : Matrix ι ι ℝ} (h : D.IsSymm ∨ F.IsSymm) (X : Matrix ι ι ℝ) :
    lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecCol X) = qapFrobeniusCost F D X := by
  rw [lawlerQapCost_transpose_kronecker_eq]
  rcases h with hD | hF
  · rw [hD.eq]
  · rw [qapFrobeniusCost_transpose_middle, hF.eq]

/-- Counterexample showing `lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecCol X) ≠ qapFrobeniusCost F D X`
for general asymmetric `F` and `D`. -/
theorem erratum_lawler_koopmans_beckmann_counterexample :
    ∃ F D X : Matrix (Fin 2) (Fin 2) ℝ,
      IsBinaryDoublyStochastic X ∧
        lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecCol X) ≠ qapFrobeniusCost F D X := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨M, M, 1, (isBinaryDoublyStochastic_iff_exists_permMatrix _).mpr
    ⟨1, Matrix.permMatrix_one.symm⟩, ?_⟩
  rw [lawlerQapCost_transpose_kronecker_eq, qapFrobeniusCost_apply, qapFrobeniusCost_apply]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Fin.sum_univ_two,
    Matrix.transpose_apply, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample showing `lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecRow X) ≠ qapFrobeniusCost F D X`
for general asymmetric `F` and `D`. -/
theorem erratum_lawler_koopmans_beckmann_row_counterexample :
    ∃ F D X : Matrix (Fin 2) (Fin 2) ℝ,
      IsBinaryDoublyStochastic X ∧
        lawlerQapCost (Dᵀ ⊗ₖ F) (Matrix.vecRow X) ≠ qapFrobeniusCost F D X := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨M, M, 1, (isBinaryDoublyStochastic_iff_exists_permMatrix _).mpr
    ⟨1, Matrix.permMatrix_one.symm⟩, ?_⟩
  rw [lawlerQapCost_apply, qapFrobeniusCost_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.vecRow_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Fin.sum_univ_two, M, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num [Matrix.one_apply]

end LawlerVsKoopmansBeckmann

/-! ### IPFP gradient and exact line search -/

section IPFP

variable {ι : Type*} [Fintype ι]

/-- Matrix gradient $\nabla f(X) = F X D^\top + F^\top X D$ of `qapFrobeniusCost F D`. -/
def ipfpGrad (F D X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  F * X * Dᵀ + Fᵀ * X * D

/-- Function-level definition of `ipfpGrad`. -/
theorem ipfpGrad_def (F D : Matrix ι ι ℝ) :
    ipfpGrad F D = fun X ↦ F * X * Dᵀ + Fᵀ * X * D := by rfl

/-- Evaluation formula for `ipfpGrad`. -/
@[simp, grind =]
theorem ipfpGrad_apply (F D X : Matrix ι ι ℝ) :
    ipfpGrad F D X = F * X * Dᵀ + Fᵀ * X * D := by rfl

/-- Quadratic coefficient $a = \langle F, (B - X) D (B^\top - X^\top) \rangle$ in IPFP line
search. -/
noncomputable def ipfpQuadA (F D X B : Matrix ι ι ℝ) : ℝ :=
  qapFrobeniusCost F D (B - X)

/-- Function-level definition of `ipfpQuadA`. -/
theorem ipfpQuadA_def (F D X : Matrix ι ι ℝ) :
    ipfpQuadA F D X = fun B ↦ qapFrobeniusCost F D (B - X) := by rfl

/-- Evaluation formula for `ipfpQuadA`. -/
@[simp, grind =]
theorem ipfpQuadA_apply (F D X B : Matrix ι ι ℝ) :
    ipfpQuadA F D X B = qapFrobeniusCost F D (B - X) := by rfl

/-- Linear coefficient $b = \langle F, (B - X) D X^\top + X D (B^\top - X^\top) \rangle$ in
IPFP line search. -/
noncomputable def ipfpQuadB (F D X B : Matrix ι ι ℝ) : ℝ :=
  ⟪F, (B - X) * D * Xᵀ + X * D * (Bᵀ - Xᵀ)⟫_ℝ

/-- Function-level definition of `ipfpQuadB`. -/
theorem ipfpQuadB_def (F D X : Matrix ι ι ℝ) :
    ipfpQuadB F D X = fun B ↦ ⟪F, (B - X) * D * Xᵀ + X * D * (Bᵀ - Xᵀ)⟫_ℝ := by rfl

/-- Evaluation formula for `ipfpQuadB`. -/
@[simp, grind =]
theorem ipfpQuadB_apply (F D X B : Matrix ι ι ℝ) :
    ipfpQuadB F D X B = ⟪F, (B - X) * D * Xᵀ + X * D * (Bᵀ - Xᵀ)⟫_ℝ := by rfl

private lemma inner_first_order_eq (F D X H : Matrix ι ι ℝ) :
    ⟪F, H * D * Xᵀ + X * D * Hᵀ⟫_ℝ = ⟪ipfpGrad F D X, H⟫_ℝ := by
  have h1 : ⟪F, H * D * Xᵀ⟫_ℝ = ⟪F * X * Dᵀ, H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm Fᵀ, Matrix.trace_mul_comm (D * (Xᵀ * Fᵀ))]
    simp only [Matrix.mul_assoc]
  have h2 : ⟪F, X * D * Hᵀ⟫_ℝ = ⟪Fᵀ * X * D, H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← Matrix.trace_transpose]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm (Dᵀ * (Xᵀ * F))]
    simp only [Matrix.mul_assoc]
  rw [inner_add_right, ipfpGrad_apply, inner_add_left, h1, h2]

/-- The linear line-search coefficient equals the directional derivative
`⟪ipfpGrad F D X, B - X⟫_ℝ`. -/
theorem ipfpQuadB_eq_inner (F D X B : Matrix ι ι ℝ) :
    ipfpQuadB F D X B = ⟪ipfpGrad F D X, B - X⟫_ℝ := by
  rw [ipfpQuadB_apply, ← Matrix.transpose_sub]
  exact inner_first_order_eq F D X (B - X)

private lemma qapFrobeniusCost_add (F D X H : Matrix ι ι ℝ) :
    qapFrobeniusCost F D (X + H) =
      qapFrobeniusCost F D X + ⟪ipfpGrad F D X, H⟫_ℝ + qapFrobeniusCost F D H := by
  have hmat : (X + H) * D * (X + H)ᵀ =
      X * D * Xᵀ + (H * D * Xᵀ + X * D * Hᵀ) + H * D * Hᵀ := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [qapFrobeniusCost_def]
  dsimp only
  rw [hmat, inner_add_right, inner_add_right, inner_first_order_eq]

/-- Exact quadratic expansion of `qapFrobeniusCost` along the segment `t ↦ X + t • (B - X)`. -/
theorem qapFrobeniusCost_line_eq (F D X B : Matrix ι ι ℝ) (t : ℝ) :
    qapFrobeniusCost F D (X + t • (B - X)) =
      ipfpQuadA F D X B * t ^ 2 + ipfpQuadB F D X B * t + qapFrobeniusCost F D X := by
  rw [qapFrobeniusCost_add, qapFrobeniusCost_def]
  dsimp only
  have hmul : (t • (B - X)) * D * (t • (B - X))ᵀ =
      (t ^ 2) • ((B - X) * D * (B - X)ᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
  have h1 : ⟪ipfpGrad F D X, t • (B - X)⟫_ℝ = t * ipfpQuadB F D X B := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm, ipfpQuadB_eq_inner]
  have h2 : ⟪F, t ^ 2 • ((B - X) * D * (B - X)ᵀ)⟫_ℝ = t ^ 2 * ipfpQuadA F D X B := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm, ipfpQuadA_apply, qapFrobeniusCost_def]
  rw [hmul, h1, h2]
  ring

/-- The Frobenius gradient of `qapFrobeniusCost F D` at `X` is `ipfpGrad F D X`. -/
theorem hasGradientAt_qapFrobeniusCost (F D X : Matrix ι ι ℝ) :
    HasGradientAt (fun X' : Matrix ι ι ℝ ↦ qapFrobeniusCost F D X') (ipfpGrad F D X) X := by
  rw [hasGradientAt_iff_isLittleO]
  have hdiff : (fun X' : Matrix ι ι ℝ ↦
      qapFrobeniusCost F D X' - qapFrobeniusCost F D X - ⟪ipfpGrad F D X, X' - X⟫_ℝ) =
      fun X' ↦ qapFrobeniusCost F D (X' - X) := by
    ext X'
    have hadd : qapFrobeniusCost F D X' =
        qapFrobeniusCost F D X + ⟪ipfpGrad F D X, X' - X⟫_ℝ +
          qapFrobeniusCost F D (X' - X) := by
      conv_lhs => rw [show X' = X + (X' - X) by abel]
      exact qapFrobeniusCost_add F D X (X' - X)
    rw [hadd]
    ring
  rw [hdiff]
  have hbound : (fun X' : Matrix ι ι ℝ ↦ qapFrobeniusCost F D (X' - X)) =O[𝓝 X]
      fun X' ↦ ‖X' - X‖ * ‖X' - X‖ := by
    refine Asymptotics.IsBigO.of_bound (‖F‖ * ‖D‖) (Filter.Eventually.of_forall fun X' ↦ ?_)
    have hq : ‖qapFrobeniusCost F D (X' - X)‖ ≤ ‖F‖ * ‖(X' - X) * D * (X' - X)ᵀ‖ := by
      rw [qapFrobeniusCost_def]
      exact norm_inner_le_norm F _
    have hm1 : ‖(X' - X) * D * (X' - X)ᵀ‖ ≤ ‖(X' - X) * D‖ * ‖(X' - X)ᵀ‖ :=
      Matrix.frobenius_norm_mul _ _
    have hm2 : ‖(X' - X) * D‖ ≤ ‖X' - X‖ * ‖D‖ :=
      Matrix.frobenius_norm_mul _ _
    have ht : ‖(X' - X)ᵀ‖ = ‖X' - X‖ := Matrix.frobenius_norm_transpose _
    have hm : ‖(X' - X) * D * (X' - X)ᵀ‖ ≤ ‖X' - X‖ * ‖D‖ * ‖X' - X‖ :=
      hm1.trans (by rw [ht]; exact mul_le_mul_of_nonneg_right hm2 (norm_nonneg _))
    have hle : ‖qapFrobeniusCost F D (X' - X)‖ ≤ ‖F‖ * (‖X' - X‖ * ‖D‖ * ‖X' - X‖) :=
      hq.trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    calc ‖qapFrobeniusCost F D (X' - X)‖
        ≤ ‖F‖ * ‖D‖ * (‖X' - X‖ * ‖X' - X‖) := by linarith
      _ ≤ ‖F‖ * ‖D‖ * ‖‖X' - X‖ * ‖X' - X‖‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine hbound.trans_isLittleO ?_
  suffices (fun X' : Matrix ι ι ℝ ↦ ‖X' - X‖ * ‖X' - X‖) =o[𝓝 X] fun X' ↦ ‖X' - X‖ * (1 : ℝ) by
    simpa only [mul_one, Asymptotics.isLittleO_norm_right] using this
  refine (Asymptotics.isBigO_refl _ _).mul_isLittleO ((Asymptotics.isLittleO_one_iff _).2 ?_)
  exact (continuous_id.sub continuous_const).norm.tendsto' X 0 (by simp)

/-- Clamped exact line-search step size $t_k \in [0, 1]$ for IPFP. -/
noncomputable def ipfpStepSize (a b : ℝ) : ℝ :=
  if 0 < a then min (-b / (2 * a)) 1 else 1

/-- Function-level definition of `ipfpStepSize`. -/
theorem ipfpStepSize_def :
    ipfpStepSize = fun a b ↦ if 0 < a then min (-b / (2 * a)) 1 else 1 := by rfl

/-- Evaluation formula for `ipfpStepSize`. -/
@[simp, grind =]
theorem ipfpStepSize_apply (a b : ℝ) :
    ipfpStepSize a b = if 0 < a then min (-b / (2 * a)) 1 else 1 := by rfl

/-- Whenever `b ≤ 0`, the IPFP line-search step size lies in `[0, 1]`. -/
theorem ipfpStepSize_mem_Icc {a b : ℝ} (hb : b ≤ 0) : ipfpStepSize a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ipfpStepSize_apply]
  split_ifs with ha
  · refine ⟨le_min (div_nonneg (neg_nonneg.mpr hb) (by linarith)) zero_le_one, min_le_right _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma quad_ipfpStepSize_le {a b c t : ℝ} (hb : b ≤ 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a * ipfpStepSize a b ^ 2 + b * ipfpStepSize a b + c ≤ a * t ^ 2 + b * t + c := by
  rw [ipfpStepSize_apply]
  rcases ht with ⟨ht0, ht1⟩
  split_ifs with ha
  · by_cases hle : -b / (2 * a) ≤ 1
    · rw [min_eq_left hle]
      have hsq : a * t ^ 2 + b * t + c -
          (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
          a * (t - -b / (2 * a)) ^ 2 := by
        field_simp
        ring
      have hpos : 0 ≤ a * (t - -b / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]
      have hlin : 2 * a + b < 0 := by
        have hlt : 2 * a < -b := (one_lt_div (by linarith)).mp hle
        linarith
      have hfact : a * t ^ 2 + b * t + c - (a * 1 ^ 2 + b * 1 + c) =
          (t - 1) * (a * (t + 1) + b) := by ring
      have h1 : t - 1 ≤ 0 := sub_nonpos.mpr ht1
      have h2 : a * (t + 1) + b ≤ 0 := by nlinarith
      linarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
  · have ha' : a ≤ 0 := not_lt.mp ha
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ha_le : a * 1 ^ 2 ≤ a * t ^ 2 := by nlinarith
    have hb_le : b * 1 ≤ b * t := by nlinarith
    linarith

/-- For `ipfpQuadB F D X B ≤ 0`, `ipfpStepSize` minimizes `qapFrobeniusCost` along the segment
from `X` to `B` over `t ∈ [0, 1]`. -/
theorem ipfpStepSize_minimizes (F D X B : Matrix ι ι ℝ)
    (hb : ipfpQuadB F D X B ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    qapFrobeniusCost F D (X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X)) ≤
      qapFrobeniusCost F D (X + t • (B - X)) := by
  rw [qapFrobeniusCost_line_eq, qapFrobeniusCost_line_eq]
  exact quad_ipfpStepSize_le hb ht

/-- Evaluating at `t = 0`: whenever `⟪ipfpGrad F D X, B - X⟫_ℝ ≤ 0`, an IPFP step does not
increase `qapFrobeniusCost`. -/
theorem ipfpStep_cost_le (F D X B : Matrix ι ι ℝ)
    (hgrad : ⟪ipfpGrad F D X, B - X⟫_ℝ ≤ 0) :
    qapFrobeniusCost F D (X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X)) ≤
      qapFrobeniusCost F D X := by
  rw [← ipfpQuadB_eq_inner] at hgrad
  simpa using ipfpStepSize_minimizes F D X B hgrad ⟨le_rfl, zero_le_one⟩

omit [Fintype ι] in
/-- Every permutation matrix belongs to the Birkhoff polytope, i.e., the convex hull of all
permutation matrices. -/
theorem permMatrix_mem_convexHull [DecidableEq ι] (π : Equiv.Perm ι) :
    π.permMatrix ℝ ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ σ.permMatrix ℝ) :=
  subset_convexHull ℝ _ ⟨π, rfl⟩

/-- Every binary doubly stochastic matrix belongs to the convex hull of permutation matrices. -/
theorem isBinaryDoublyStochastic_mem_convexHull [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : IsBinaryDoublyStochastic X) :
    X ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ σ.permMatrix ℝ) := by
  obtain ⟨π, rfl⟩ := (isBinaryDoublyStochastic_iff_exists_permMatrix X).mp hX
  exact permMatrix_mem_convexHull π

omit [Fintype ι] in
/-- The convex hull of permutation matrices is invariant under an IPFP line-search step
`X + t • (B - X)` for `t ∈ [0, 1]`. -/
theorem ipfp_convexHull_mem_step [DecidableEq ι] {X B : Matrix ι ι ℝ}
    (hX : X ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ))
    (hB : B ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    X + t • (B - X) ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ) := by
  have hlin : X + t • (B - X) = (1 - t) • X + t • B := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hlin]
  exact convex_iff_add_mem.mp (convex_convexHull ℝ _) hX hB
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- If `X` lies in the Birkhoff polytope and `B` minimizes `⟪·, ipfpGrad F D X⟫_ℝ` over all
permutation matrices (Hungarian linear assignment step), then `B - X` is a descent direction
with `⟪ipfpGrad F D X, B - X⟫_ℝ ≤ 0` and `ipfpQuadB F D X B ≤ 0`. -/
theorem ipfp_hungarian_quadB_nonpos [DecidableEq ι] (F D X B : Matrix ι ι ℝ)
    (hX : X ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ))
    (hBmin : ∀ π : Equiv.Perm ι, ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪π.permMatrix ℝ, ipfpGrad F D X⟫_ℝ) :
    ⟪ipfpGrad F D X, B - X⟫_ℝ ≤ 0 ∧ ipfpQuadB F D X B ≤ 0 := by
  have hf : IsLinearMap ℝ (fun Y : Matrix ι ι ℝ ↦ ⟪Y, ipfpGrad F D X⟫_ℝ) :=
    ⟨fun Y₁ Y₂ ↦ inner_add_left Y₁ Y₂ _,
      fun c Y ↦ by rw [Matrix.frobenius_inner_smul_left]; simp [smul_eq_mul]⟩
  have hconv : Convex ℝ {Y : Matrix ι ι ℝ | ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪Y, ipfpGrad F D X⟫_ℝ} :=
    convex_halfSpace_ge hf ⟪B, ipfpGrad F D X⟫_ℝ
  have hsub : (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ) ⊆
      {Y : Matrix ι ι ℝ | ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪Y, ipfpGrad F D X⟫_ℝ} :=
    Set.range_subset_iff.mpr hBmin
  have hBX : ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪X, ipfpGrad F D X⟫_ℝ := convexHull_min hsub hconv hX
  have hgrad : ⟪ipfpGrad F D X, B - X⟫_ℝ ≤ 0 := by
    rw [inner_sub_right]
    linarith [hBX, real_inner_comm (ipfpGrad F D X) B, real_inner_comm (ipfpGrad F D X) X]
  exact ⟨hgrad, (ipfpQuadB_eq_inner F D X B).symm ▸ hgrad⟩

/-- One step of Hungarian-selected IPFP (`alg:ipfp`) from any iterate `X` in the Birkhoff
polytope both decreases (non-increases) `qapFrobeniusCost` and preserves membership in the
convex hull of permutation matrices. -/
theorem ipfp_hungarian_step_descent [DecidableEq ι] (F D X B : Matrix ι ι ℝ)
    (hX : X ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ))
    (hB : B ∈ convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ))
    (hBmin : ∀ π : Equiv.Perm ι, ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪π.permMatrix ℝ, ipfpGrad F D X⟫_ℝ) :
    qapFrobeniusCost F D
        (X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X)) ≤
      qapFrobeniusCost F D X ∧
      X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X) ∈
        convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ) := by
  obtain ⟨hgrad, hquadB⟩ := ipfp_hungarian_quadB_nonpos F D X B hX hBmin
  exact ⟨ipfpStep_cost_le F D X B hgrad,
    ipfp_convexHull_mem_step hX hB (ipfpStepSize_mem_Icc hquadB)⟩

/-- Birkhoff–von Neumann identification: the convex hull of permutation matrices equals Mathlib's
Birkhoff polytope `doublyStochastic ℝ ι`. -/
theorem convexHull_permMatrix_eq_doublyStochastic [DecidableEq ι] :
    convexHull ℝ (Set.range fun π : Equiv.Perm ι ↦ π.permMatrix ℝ) = doublyStochastic ℝ ι :=
  doublyStochastic_eq_convexHull_permMatrix.symm

/-- `doublyStochastic ℝ ι` is invariant under an IPFP line-search step `X + t • (B - X)` for
`t ∈ [0, 1]`. -/
theorem ipfp_doublyStochastic_mem_step [DecidableEq ι] {X B : Matrix ι ι ℝ}
    (hX : X ∈ doublyStochastic ℝ ι) (hB : B ∈ doublyStochastic ℝ ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    X + t • (B - X) ∈ doublyStochastic ℝ ι := by
  have hlin : X + t • (B - X) = (1 - t) • X + t • B := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hlin, ← SetLike.mem_coe]
  exact convex_iff_add_mem.mp convex_doublyStochastic hX hB
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- One step of Hungarian-selected IPFP (`alg:ipfp`) from any iterate `X ∈ doublyStochastic ℝ ι`
decreases (non-increases) `qapFrobeniusCost` and preserves membership in `doublyStochastic ℝ ι`. -/
theorem ipfp_hungarian_step_descent_doublyStochastic [DecidableEq ι] (F D X B : Matrix ι ι ℝ)
    (hX : X ∈ doublyStochastic ℝ ι) (hB : B ∈ doublyStochastic ℝ ι)
    (hBmin : ∀ π : Equiv.Perm ι, ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪π.permMatrix ℝ, ipfpGrad F D X⟫_ℝ) :
    qapFrobeniusCost F D
        (X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X)) ≤
      qapFrobeniusCost F D X ∧
      X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X) ∈
        doublyStochastic ℝ ι := by
  rw [← SetLike.mem_coe, ← convexHull_permMatrix_eq_doublyStochastic] at hX hB ⊢
  exact ipfp_hungarian_step_descent F D X B hX hB hBmin

end IPFP

/-! ### Autoregressive AR-Seq permutation distribution -/

section ARSeq

/-- Sequential autoregressive permutation distribution `AR-Seq`. -/
noncomputable def arSeqProb {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, Real.exp (φ i (π i)) /
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), Real.exp (φ i (π j))

/-- Function-level definition of `arSeqProb`. -/
theorem arSeqProb_def {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) :
    arSeqProb φ = fun π ↦ ∏ i : Fin n, Real.exp (φ i (π i)) /
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), Real.exp (φ i (π j)) := by rfl

/-- Evaluation formula for `arSeqProb`. -/
@[simp, grind =]
theorem arSeqProb_apply {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    arSeqProb φ π = ∏ i : Fin n, Real.exp (φ i (π i)) /
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), Real.exp (φ i (π j)) := by rfl

/-- Every permutation receives strictly positive probability under `arSeqProb`. -/
theorem arSeqProb_pos {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    0 < arSeqProb φ π := by
  rw [arSeqProb_apply]
  refine Finset.prod_pos fun i _ ↦ div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

private lemma filter_succ_le_eq_map {n : ℕ} (r : Fin n) :
    Finset.univ.filter (fun j : Fin (n + 1) ↦ r.succ ≤ j) =
      (Finset.univ.filter (fun k : Fin n ↦ r ≤ k)).map (Fin.succEmb n) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hr
    refine Fin.cases ?_ (fun k hk ↦ ⟨k, Fin.succ_le_succ_iff.mp hk, rfl⟩) j hr
    intro h0
    exact absurd h0 (not_le_of_gt (Fin.succ_pos r))
  · rintro ⟨k, hk, rfl⟩
    exact Fin.succ_le_succ_iff.mpr hk

private lemma arSeqProb_decomposeFin_symm {n : ℕ} (φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    arSeqProb φ (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (Real.exp (φ 0 p) / ∑ m : Fin (n + 1), Real.exp (φ 0 m)) *
        arSeqProb (Matrix.of fun r c ↦ φ r.succ (Equiv.swap 0 p c.succ)) σ := by
  rw [arSeqProb_apply, Fin.prod_univ_succ]
  congr 1
  · have h0 : Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j) = Finset.univ := by
      ext j; simp
    rw [h0, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (p, σ)) (fun m ↦ Real.exp (φ 0 m))]
  · rw [arSeqProb_apply]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, filter_succ_le_eq_map, Finset.sum_map]
    simp only [Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.coe_succEmb, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- The `arSeqProb` probabilities sum to `1` over all permutations of `Fin n`. -/
theorem sum_arSeqProb_eq_one :
    ∀ {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ), ∑ π : Equiv.Perm (Fin n), arSeqProb φ π = 1
  | 0, φ => by
    simp [arSeqProb_apply]
  | n + 1, φ => by
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type]
    have hZ : ∑ m : Fin (n + 1), Real.exp (φ 0 m) ≠ 0 :=
      (Finset.sum_pos (fun m _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    let φ' : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ := fun p ↦
      Matrix.of fun r c ↦ φ r.succ (Equiv.swap 0 p c.succ)
    calc ∑ p : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
          arSeqProb φ (Equiv.Perm.decomposeFin.symm (p, σ))
        = ∑ p : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
            (Real.exp (φ 0 p) / ∑ m : Fin (n + 1), Real.exp (φ 0 m)) *
              arSeqProb (φ' p) σ := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          exact arSeqProb_decomposeFin_symm φ p σ
      _ = ∑ p : Fin (n + 1),
            (Real.exp (φ 0 p) / ∑ m : Fin (n + 1), Real.exp (φ 0 m)) *
              ∑ σ : Equiv.Perm (Fin n), arSeqProb (φ' p) σ := by
          refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ p : Fin (n + 1), Real.exp (φ 0 p) / ∑ m : Fin (n + 1), Real.exp (φ 0 m) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [sum_arSeqProb_eq_one (φ' p), mul_one]
      _ = (∑ p : Fin (n + 1), Real.exp (φ 0 p)) / ∑ m : Fin (n + 1), Real.exp (φ 0 m) := by
          rw [← Finset.sum_div]
      _ = 1 := div_self hZ

/-- `arSeqProb φ` is a real-valued probability distribution on `Equiv.Perm (Fin n)`. -/
theorem isProbDist_arSeqProb {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) :
    ProbabilityTheory.IsProbDist (arSeqProb φ) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun π ↦ (arSeqProb_pos φ π).le, sum_arSeqProb_eq_one φ⟩

/-- The `AR-Seq` distribution packaged as a `PMF (Equiv.Perm (Fin n))`. -/
noncomputable def arSeqPMF {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) : PMF (Equiv.Perm (Fin n)) :=
  (isProbDist_arSeqProb φ).toPMF

/-- Function-level definition of `arSeqPMF`. -/
theorem arSeqPMF_def {n : ℕ} :
    arSeqPMF (n := n) = fun φ ↦ (isProbDist_arSeqProb φ).toPMF := by rfl

/-- Evaluation formula for `arSeqPMF`. -/
@[simp, grind =]
theorem arSeqPMF_apply {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    arSeqPMF φ π = ENNReal.ofReal (arSeqProb φ π) := by rfl

/-- Converting `arSeqPMF φ` back to a real-valued probability distribution recovers
`arSeqProb`. -/
theorem arSeqPMF_toProbDist {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) :
    (arSeqPMF φ).toProbDist = arSeqProb φ :=
  (isProbDist_arSeqProb φ).toProbDist_toPMF

end ARSeq

/-! ### Concrete Fin 2 witnesses -/

section Witnesses

/-- Concrete `Fin 2` verification of `ipfpStepSize_minimizes` and `ipfpStep_cost_le` on
asymmetric matrices with an interior step size $t^* = 3/4 \in (0, 1)$. -/
theorem ipfpStepSize_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let tStar := ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B)
    tStar = 3 / 4 ∧ tStar ∈ Set.Icc (0 : ℝ) 1 ∧
      qapFrobeniusCost F D (X + tStar • (B - X)) < qapFrobeniusCost F D X ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        qapFrobeniusCost F D (X + tStar • (B - X)) ≤ qapFrobeniusCost F D (X + t • (B - X)) := by
  intro F D X B tStar
  have ha : ipfpQuadA F D X B = 2 := by
    rw [ipfpQuadA_apply, qapFrobeniusCost_apply]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply,
      F, D, X, B]
    norm_num [Matrix.one_apply]
  have hb : ipfpQuadB F D X B = -3 := by
    rw [ipfpQuadB_eq_inner, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [ipfpGrad_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, F, D, X, B]
    norm_num [Matrix.one_apply]
  have ht : tStar = 3 / 4 := by
    change ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) = 3 / 4
    rw [ha, hb, ipfpStepSize_apply]
    norm_num
  have hcost : qapFrobeniusCost F D X = 2 := by
    rw [qapFrobeniusCost_apply]
    simp only [X, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Fin.sum_univ_two, F, D]
    norm_num
  have hnew : qapFrobeniusCost F D (X + tStar • (B - X)) = 7 / 8 := by
    rw [qapFrobeniusCost_line_eq, ht, ha, hb, hcost]
    norm_num
  refine ⟨ht, ipfpStepSize_mem_Icc (by linarith), by linarith,
    fun t hmem ↦ ipfpStepSize_minimizes F D X B (by linarith) hmem⟩

/-- Concrete `Fin 2` verification of `ipfp_hungarian_step_descent` on the witness from
`ipfpStepSize_fin_two_witness`, showing `B = ![![0, 1], ![1, 0]]` minimizes the Hungarian
objective over `Equiv.Perm (Fin 2)` and the update decreases cost within the Birkhoff polytope. -/
theorem ipfp_hungarian_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let X_next := X + ipfpStepSize (ipfpQuadA F D X B) (ipfpQuadB F D X B) • (B - X)
    (∀ π : Equiv.Perm (Fin 2), ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪π.permMatrix ℝ, ipfpGrad F D X⟫_ℝ) ∧
      qapFrobeniusCost F D X_next ≤ qapFrobeniusCost F D X ∧
      X_next ∈ convexHull ℝ (Set.range fun π : Equiv.Perm (Fin 2) ↦ π.permMatrix ℝ) ∧
      X_next ∈ doublyStochastic ℝ (Fin 2) := by
  intro F D X B X_next
  have hX1 : X = (1 : Equiv.Perm (Fin 2)).permMatrix ℝ := by simp [X]
  have hBswap : B = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hX : X ∈ convexHull ℝ (Set.range fun π : Equiv.Perm (Fin 2) ↦ π.permMatrix ℝ) :=
    hX1 ▸ permMatrix_mem_convexHull 1
  have hB : B ∈ convexHull ℝ (Set.range fun π : Equiv.Perm (Fin 2) ↦ π.permMatrix ℝ) :=
    hBswap ▸ permMatrix_mem_convexHull (Equiv.swap 0 1)
  have hBval : ⟪B, ipfpGrad F D X⟫_ℝ = 1 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [ipfpGrad_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, F, D, X, B]
    norm_num [Matrix.one_apply]
  have h1val : ⟪(1 : Equiv.Perm (Fin 2)).permMatrix ℝ, ipfpGrad F D X⟫_ℝ = 4 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [ipfpGrad_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.permMatrix_one, F, D, X]
    norm_num [Matrix.one_apply]
  have hperm : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := fun π ↦ by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h01 (π 0) with h0 | h0
    · left; refine Equiv.ext fun i ↦ ?_; rcases h01 i with rfl | rfl
      · exact h0
      · rcases h01 (π 1) with h1 | h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
        · exact h1
    · right; refine Equiv.ext fun i ↦ ?_; rcases h01 i with rfl | rfl
      · exact h0
      · rcases h01 (π 1) with h1 | h1
        · exact h1
        · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
  have hBmin : ∀ π : Equiv.Perm (Fin 2),
      ⟪B, ipfpGrad F D X⟫_ℝ ≤ ⟪π.permMatrix ℝ, ipfpGrad F D X⟫_ℝ := fun π ↦ by
    rcases hperm π with rfl | rfl
    · linarith
    · rw [← hBswap]
  have hdesc := ipfp_hungarian_step_descent F D X B hX hB hBmin
  refine ⟨hBmin, hdesc.1, hdesc.2, ?_⟩
  rw [← SetLike.mem_coe, ← convexHull_permMatrix_eq_doublyStochastic]
  exact hdesc.2

/-- Concrete `Fin 2` verification that `arSeqProb` assigns strictly positive weights summing to
`1` for an asymmetric score matrix. -/
theorem arSeqProb_fin_two_witness :
    let φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
    0 < arSeqProb φ 1 ∧ 0 < arSeqProb φ (Equiv.swap 0 1) ∧
      arSeqProb φ 1 = 1 / (1 + Real.exp 1) ∧
      arSeqProb φ 1 + arSeqProb φ (Equiv.swap 0 1) = 1 ∧
      ∑ π : Equiv.Perm (Fin 2), arSeqProb φ π = 1 := by
  intro φ
  have hfilter0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) ≤ j) = {0, 1} := by decide
  have hfilter1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) ≤ j) = {1} := by decide
  have hone : arSeqProb φ 1 = 1 / (1 + Real.exp 1) := by
    rw [arSeqProb_apply, Fin.prod_univ_two, hfilter0, hfilter1]
    simp [φ]
  refine ⟨arSeqProb_pos φ 1, arSeqProb_pos φ (Equiv.swap 0 1), hone, ?_, sum_arSeqProb_eq_one φ⟩
  have hswap : arSeqProb φ (Equiv.swap 0 1) = Real.exp 1 / (1 + Real.exp 1) := by
    rw [arSeqProb_apply, Fin.prod_univ_two, hfilter0, hfilter1]
    simp [φ, add_comm]
  rw [hone, hswap, ← add_div, div_self]
  positivity

end Witnesses

end Papers.arxiv_2604_20109
