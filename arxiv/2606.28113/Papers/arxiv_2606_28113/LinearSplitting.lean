module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricGaussSeidel.DiagDominance

/-!
# Additive Splittings, Gauss–Seidel and Symmetric Gauss–Seidel Iterations (`arXiv:2606.28113` §3)

Formalization of the linear-algebraic Gauss–Seidel (GS) and symmetric Gauss–Seidel (SGS)
framework from Section 3 of Yingxi Miao and Changjian Xie,
*Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics Simulations*
(`arXiv:2606.28113v1`).

## Main declarations

- **Matrix splitting & componentwise sweeps**:
  `Papers.arxiv_2606_28113.matrix_diag_lower_upper_split`,
  `Papers.arxiv_2606_28113.scalar_eq_rearrangement`, `Papers.arxiv_2606_28113.gsStep`,
  `Papers.arxiv_2606_28113.gsStep_apply`, `Papers.arxiv_2606_28113.gsIterMatrix`,
  `Papers.arxiv_2606_28113.gsShiftRhs`, `Papers.arxiv_2606_28113.gsStep_eq_affine`,
  `Papers.arxiv_2606_28113.gsStep_eq_matrix_relation`,
  `Papers.arxiv_2606_28113.gsIter_fixed_iff`, `Papers.arxiv_2606_28113.bgsStep`,
  `Papers.arxiv_2606_28113.bgsStep_apply`, `Papers.arxiv_2606_28113.bgsStep_eq_affine`,
  `Papers.arxiv_2606_28113.sgsStep`, `Papers.arxiv_2606_28113.sgsStep_eq_comp`,
  `Papers.arxiv_2606_28113.sgsIterMatrix`, `Papers.arxiv_2606_28113.sgsShiftRhs`,
  `Papers.arxiv_2606_28113.sgsStep_eq_affine`, `Papers.arxiv_2606_28113.sgsIter_fixed_iff`.
- **Convergence definition & error recurrence**:
  `Papers.arxiv_2606_28113.LinearIterConverges`,
  `Papers.arxiv_2606_28113.linearIterConverges_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2606_28113.linearIterConverges_of_linfty_opNorm_lt_one`,
  `Papers.arxiv_2606_28113.linearIterConverges_of_consistent_matrix_norm`,
  `Papers.arxiv_2606_28113.linearIterConverges_of_compatible_vector_norm`,
  `Papers.arxiv_2606_28113.linearIterConverges_weighted_norm_witness`,
  `Papers.arxiv_2606_28113.linearIterConverges_of_l2_opNorm_lt_one`,
  `Papers.arxiv_2606_28113.linearIterConverges_of_frobenius_norm_lt_one`,
  `Papers.arxiv_2606_28113.affine_error_recur_step`,
  `Papers.arxiv_2606_28113.affine_error_recur_pow`.
- **Diagonal-dominance theorems, sharp repairs, and `Fin 3` counterexample**:
  `Papers.arxiv_2606_28113.thm_gs_diagdom`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_row`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_col`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_linfty_opNorm_repair`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_fin_two_repair`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_tridiag_witness`,
  `Papers.arxiv_2606_28113.thm_sgs_diagdom_counterexample`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`, Section 3:
- Additive splitting $A = D - L - U$ (`lines 213–217`): `matrix_diag_lower_upper_split`.
- Componentwise & matrix GS update (`\eqref{eq:gs-component}`, `\eqref{eq:gs-matrix}`,
  `lines 222–246`): `scalar_eq_rearrangement`, `gsStep`, `gsStep_apply`, `gsIterMatrix`,
  `gsShiftRhs`, `gsStep_eq_affine`, `gsStep_eq_matrix_relation`, `gsIter_fixed_iff`.
- Two-sweep SGS update & iteration matrix (`\eqref{eq:sgs-matrix}`, `lines 249–276`):
  `bgsStep`, `sgsStep`, `sgsStep_eq_comp`, `sgsIterMatrix`, `sgsShiftRhs`, `sgsStep_eq_affine`,
  `sgsIter_fixed_iff`.
- Convergence definition & error propagation (`\eqref{eq:error-recur}`, `lines 279–285`):
  `LinearIterConverges`, `linearIterConverges_iff_spectralRadius_lt_one`,
  `linearIterConverges_of_linfty_opNorm_lt_one`,
  `linearIterConverges_of_consistent_matrix_norm`,
  `linearIterConverges_of_compatible_vector_norm`,
  `linearIterConverges_weighted_norm_witness`,
  `linearIterConverges_of_l2_opNorm_lt_one`,
  `linearIterConverges_of_frobenius_norm_lt_one`,
  `affine_error_recur_step`, `affine_error_recur_pow`.
- GS convergence under strict row diagonal dominance (, `lines 288–290`):
  `thm_gs_diagdom`.
- SGS convergence under strict diagonal dominance (, `lines 307–309`):
  `thm_sgs_diagdom_row`, `thm_sgs_diagdom_col`, `thm_sgs_diagdom_linfty_opNorm_repair`,
  `thm_sgs_diagdom_fin_two_repair`, `thm_sgs_diagdom_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3, ): the convergence
conclusion $\rho(G_{\mathrm{SGS}}) < 1$ holds for both strictly row and strictly column
diagonally dominant matrices, whereas $\rho(G_{\mathrm{SGS}}) \le \rho(G_{\mathrm{GS}})$ fails for
general $n \ge 3$ matrices that are both strictly row and strictly column diagonally dominant
(`Papers.arxiv_2606_28113.thm_sgs_diagdom_counterexample`), and is replaced by the true
$\ell_\infty$ operator-norm bound $\Vert G_{\mathrm{SGS}}\Vert_\infty \le
\Vert G_{\mathrm{GS}}\Vert_\infty < 1$ (`thm_sgs_diagdom_linfty_opNorm_repair`) and exact
$2 \times 2$ spectral equality (`thm_sgs_diagdom_fin_two_repair`).
-/

@[expose] public section

open Filter Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2606_28113

/-! ### 1. Additive `D - L - U` Splitting and GS / BGS / SGS Updates -/

section SplittingAndSweeps

variable {I : Type*} [Fintype I] [LinearOrder I]

omit [Fintype I] in
/-- Additive matrix decomposition `A = D - L - U` with diagonal `D = A.diagPart`, negated
strictly lower part `L = A.strictLowerNegPart`, and negated strictly upper part
`U = A.strictUpperNegPart`. -/
theorem matrix_diag_lower_upper_split (A : Matrix I I ℝ) :
    A = A.diagPart - A.strictLowerNegPart - A.strictUpperNegPart :=
  eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A

/-- Componentwise rearrangement of the `i`-th scalar equation of `A *ᵥ x = b` when `A i i ≠ 0`. -/
theorem scalar_eq_rearrangement {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0)
    {b x : I → ℝ} (hAx : A *ᵥ x = b) (i : I) :
    x i = (A i i)⁻¹ *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
  have hi : (A *ᵥ x) i = b i := congrFun hAx i
  rw [mulVec, dotProduct] at hi
  have hpart : ∑ j : I, A i j * x j =
      A i i * x i + ∑ j ∈ Finset.univ.filter (· < i), A i j * x j +
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j := by
    have hsplit : ∑ j ∈ Finset.univ.erase i, A i j * x j =
        ∑ j ∈ Finset.univ.filter (· < i), A i j * x j +
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact lt_asymm hj1 hj2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hsplit, add_assoc]
  rw [hpart] at hi
  have hAii : A i i * x i =
      b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j := by
    linarith
  calc
    x i = (A i i)⁻¹ * (A i i * x i) := by rw [← mul_assoc, inv_mul_cancel₀ (hdiag i), one_mul]
    _ = (A i i)⁻¹ *
        (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
          ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by rw [hAii]

/-- Forward Gauss–Seidel componentwise step `x^(k+1) = gsStep A b x^(k)`. -/
noncomputable def gsStep (A : Matrix I I ℝ) (b x : I → ℝ) : I → ℝ :=
  A.forwardGaussSeidelStep b x

theorem gsStep_def (A : Matrix I I ℝ) (b x : I → ℝ) :
    gsStep A b x = A.forwardGaussSeidelStep b x :=
  rfl

/-- Componentwise forward Gauss–Seidel recurrence formula. -/
theorem gsStep_apply (A : Matrix I I ℝ) (b x : I → ℝ) (i : I) :
    gsStep A b x i = (A i i)⁻¹ *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * gsStep A b x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) :=
  A.forwardGaussSeidelStep_apply b x i

/-- Gauss–Seidel iteration matrix `G_GS = (D - L)⁻¹ * U`. -/
noncomputable def gsIterMatrix (A : Matrix I I ℝ) : Matrix I I ℝ :=
  A.gaussSeidelMatrix

theorem gsIterMatrix_def (A : Matrix I I ℝ) :
    gsIterMatrix A = (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart :=
  A.gaussSeidelMatrix_def

/-- Gauss–Seidel constant shift vector `f_GS = (D - L)⁻¹ *ᵥ b`. -/
noncomputable def gsShiftRhs (A : Matrix I I ℝ) (b : I → ℝ) : I → ℝ :=
  (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ b

theorem gsShiftRhs_def (A : Matrix I I ℝ) (b : I → ℝ) :
    gsShiftRhs A b = (A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ b :=
  rfl

/-- Matrix affine form of the forward Gauss–Seidel step. -/
theorem gsStep_eq_affine {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    gsStep A b x = gsIterMatrix A *ᵥ x + gsShiftRhs A b := by
  rw [gsStep_def, A.forwardGaussSeidelStep_eq_splittingStep hdiag,
    splittingStep_eq_splittingIterMatrix_mulVec_add, ← gaussSeidelMatrix_eq_splittingIterMatrix]
  rfl

/-- Equivalent triangular rearrangement `(D - L) *ᵥ y - U *ᵥ x = b`. -/
theorem gsStep_eq_matrix_relation {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0)
    (b x y : I → ℝ) :
    (A.diagPart - A.strictLowerNegPart) *ᵥ y - A.strictUpperNegPart *ᵥ x = b ↔
      y = gsIterMatrix A *ᵥ x + gsShiftRhs A b := by
  have hU : IsUnit (A.diagPart - A.strictLowerNegPart) :=
    (isMatrixSplitting_gaussSeidel hdiag).isUnit
  have hdet : IsUnit (A.diagPart - A.strictLowerNegPart).det :=
    (A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mp hU
  constructor
  · intro h
    have h1 : (A.diagPart - A.strictLowerNegPart) *ᵥ y = A.strictUpperNegPart *ᵥ x + b := by
      rw [sub_eq_iff_eq_add.mp h, add_comm]
    have h2 := congrArg ((A.diagPart - A.strictLowerNegPart)⁻¹ *ᵥ ·) h1
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_add, mulVec_mulVec] at h2
    simpa only [gsIterMatrix, gaussSeidelMatrix_def, gsShiftRhs_def] using h2
  · intro hy
    rw [hy, sub_eq_iff_eq_add, mulVec_add, gsIterMatrix, gaussSeidelMatrix_def, gsShiftRhs_def,
      mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      one_mulVec, add_comm]

/-- Fixed points of the GS affine iteration coincide with solutions of `A *ᵥ x = b`. -/
theorem gsIter_fixed_iff {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    gsIterMatrix A *ᵥ x + gsShiftRhs A b = x ↔ A *ᵥ x = b := by
  have heq : gsIterMatrix A *ᵥ x + gsShiftRhs A b =
      splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x := by
    rw [splittingStep_eq_splittingIterMatrix_mulVec_add, ← gaussSeidelMatrix_eq_splittingIterMatrix]
    rfl
  rw [heq]
  exact splittingStep_fixed_iff (isMatrixSplitting_gaussSeidel hdiag) b x

/-- Backward Gauss–Seidel componentwise sweep. -/
noncomputable def bgsStep (A : Matrix I I ℝ) (b x : I → ℝ) : I → ℝ :=
  A.backwardGaussSeidelStep b x

theorem bgsStep_def (A : Matrix I I ℝ) (b x : I → ℝ) :
    bgsStep A b x = A.backwardGaussSeidelStep b x :=
  rfl

/-- Componentwise backward Gauss–Seidel formula. -/
theorem bgsStep_apply (A : Matrix I I ℝ) (b x : I → ℝ) (i : I) :
    bgsStep A b x i = (A i i)⁻¹ *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * bgsStep A b x j) :=
  A.backwardGaussSeidelStep_apply b x i

/-- Matrix affine form of backward Gauss–Seidel. -/
theorem bgsStep_eq_affine {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    bgsStep A b x =
      A.backwardGaussSeidelMatrix *ᵥ x + (A.diagPart - A.strictUpperNegPart)⁻¹ *ᵥ b := by
  rw [bgsStep_def, A.backwardGaussSeidelStep_eq_splittingStep hdiag,
    splittingStep_eq_splittingIterMatrix_mulVec_add,
    ← backwardGaussSeidelMatrix_eq_splittingIterMatrix]

/-- Symmetric Gauss–Seidel step: forward GS sweep followed by backward GS sweep. -/
noncomputable def sgsStep (A : Matrix I I ℝ) (b x : I → ℝ) : I → ℝ :=
  A.symmetricGaussSeidelStep b x

theorem sgsStep_def (A : Matrix I I ℝ) (b x : I → ℝ) :
    sgsStep A b x = A.symmetricGaussSeidelStep b x :=
  rfl

/-- Coordinate evaluation of `sgsStep`. -/
theorem sgsStep_apply (A : Matrix I I ℝ) (b x : I → ℝ) (i : I) :
    sgsStep A b x i = bgsStep A b (gsStep A b x) i :=
  rfl

/-- Composition of forward and backward GS sweeps in SGS. -/
theorem sgsStep_eq_comp (A : Matrix I I ℝ) (b x : I → ℝ) :
    sgsStep A b x = bgsStep A b (gsStep A b x) := by
  rw [sgsStep_def, bgsStep_def, gsStep_def, Matrix.symmetricGaussSeidelStep_def]

/-- Symmetric Gauss–Seidel iteration matrix `G_SGS = (D - U)⁻¹ * L * (D - L)⁻¹ * U`. -/
noncomputable def sgsIterMatrix (A : Matrix I I ℝ) : Matrix I I ℝ :=
  A.symmetricGaussSeidelMatrix

theorem sgsIterMatrix_def (A : Matrix I I ℝ) :
    sgsIterMatrix A =
      (A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
        (A.diagPart - A.strictLowerNegPart)⁻¹ * A.strictUpperNegPart :=
  A.symmetricGaussSeidelMatrix_eq_mul_inv

/-- Symmetric Gauss–Seidel constant shift vector
`f_SGS = ((D - U)⁻¹ * L * (D - L)⁻¹ + (D - U)⁻¹) *ᵥ b`. -/
noncomputable def sgsShiftRhs (A : Matrix I I ℝ) (b : I → ℝ) : I → ℝ :=
  ((A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
    (A.diagPart - A.strictLowerNegPart)⁻¹ + (A.diagPart - A.strictUpperNegPart)⁻¹) *ᵥ b

theorem sgsShiftRhs_def (A : Matrix I I ℝ) (b : I → ℝ) :
    sgsShiftRhs A b =
      ((A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart *
        (A.diagPart - A.strictLowerNegPart)⁻¹ +
          (A.diagPart - A.strictUpperNegPart)⁻¹) *ᵥ b :=
  rfl

/-- Matrix affine form of the two-sweep symmetric Gauss–Seidel step. -/
theorem sgsStep_eq_affine {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    sgsStep A b x = sgsIterMatrix A *ᵥ x + sgsShiftRhs A b := by
  rw [sgsStep_def, A.symmetricGaussSeidelStep_eq_splittingStep hdiag,
    splittingStep_eq_splittingIterMatrix_mulVec_add,
    splittingIterMatrix_symmetricGaussSeidel hdiag, sgsM_inv_mulVec]
  rfl

/-- Fixed points of the SGS affine iteration coincide with solutions of `A *ᵥ x = b`. -/
theorem sgsIter_fixed_iff {A : Matrix I I ℝ} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → ℝ) :
    sgsIterMatrix A *ᵥ x + sgsShiftRhs A b = x ↔ A *ᵥ x = b := by
  have heq : sgsIterMatrix A *ᵥ x + sgsShiftRhs A b = splittingStep A.sgsM A.sgsN b x := by
    rw [splittingStep_eq_splittingIterMatrix_mulVec_add,
      splittingIterMatrix_symmetricGaussSeidel hdiag, sgsM_inv_mulVec]
    rfl
  rw [heq]
  exact splittingStep_fixed_iff (isMatrixSplitting_symmetricGaussSeidel hdiag) b x

end SplittingAndSweeps

/-! ### 2. Convergence Definition and Error Propagation Law -/

section ConvergenceAndError

variable {I : Type*} [Fintype I]

/-- Global convergence of the affine linear iteration `x^(k+1) = G *ᵥ x^(k) + f` to `xStar`
for every initial iterate `x₀`. -/
def LinearIterConverges (G : Matrix I I ℝ) (f xStar : I → ℝ) : Prop :=
  ∀ x₀ : I → ℝ, Tendsto (fun k : ℕ ↦ (fun x ↦ G *ᵥ x + f)^[k] x₀) atTop (nhds xStar)

theorem linearIterConverges_iff (G : Matrix I I ℝ) (f xStar : I → ℝ) :
    LinearIterConverges G f xStar ↔
      ∀ x₀ : I → ℝ, Tendsto (fun k : ℕ ↦ (fun x ↦ G *ᵥ x + f)^[k] x₀) atTop (nhds xStar) :=
  Iff.rfl

/-- One-step error propagation recurrence `e^(k+1) = G *ᵥ e^(k)` around a fixed point `xStar`. -/
theorem affine_error_recur_step {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (x₀ : I → ℝ) (k : ℕ) :
    (fun x ↦ G *ᵥ x + f)^[k + 1] x₀ - xStar =
      G *ᵥ ((fun x ↦ G *ᵥ x + f)^[k] x₀ - xStar) := by
  rw [Function.iterate_succ_apply']
  conv_lhs => rw [← hfix]
  rw [add_sub_add_right_eq_sub, mulVec_sub]

/-- Explicit matrix-power error propagation `e^(k) = G^k *ᵥ e^(0)` around a fixed point
`xStar`. -/
theorem affine_error_recur_pow [DecidableEq I] {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (x₀ : I → ℝ) (k : ℕ) :
    (fun x ↦ G *ᵥ x + f)^[k] x₀ - xStar = (G ^ k) *ᵥ (x₀ - xStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affine_error_recur_step hfix, ih, mulVec_mulVec, ← pow_succ']

/-- Equivalence between global linear iteration convergence and `ρ(G) < 1`. -/
theorem linearIterConverges_iff_spectralRadius_lt_one {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) :
    LinearIterConverges G f xStar ↔ spectralRadius ℂ (G.map Complex.ofReal) < 1 :=
  forall_tendsto_affine_iterate_iff_spectralRadius_lt_one_real hfix

/-- Sufficient condition in the `ℓ_∞` operator norm: `‖G‖ < 1` implies convergence. -/
theorem linearIterConverges_of_linfty_opNorm_lt_one [DecidableEq I] {G : Matrix I I ℝ}
    {f xStar : I → ℝ} (hfix : G *ᵥ xStar + f = xStar) (hG : ‖G‖ < 1) :
    LinearIterConverges G f xStar :=
  (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
    (spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one hG)

/-- Sufficient condition for any consistent (submultiplicative) real matrix norm `nrm`:
`nrm G < 1` implies global convergence of `x^(k+1) = G *ᵥ x^(k) + f`. -/
theorem linearIterConverges_of_consistent_matrix_norm
    (nrm : Matrix I I ℝ → ℝ) (hn0 : ∀ A, nrm A = 0 → A = 0)
    (hn_smul : ∀ (r : ℝ) A, nrm (r • A) = |r| * nrm A)
    (hn_add : ∀ A B, nrm (A + B) ≤ nrm A + nrm B)
    (hn_mul : ∀ A B, nrm (A * B) ≤ nrm A * nrm B)
    {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (hG : nrm G < 1) :
    LinearIterConverges G f xStar :=
  (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
    (spectralRadius_map_ofReal_lt_one_of_submultiplicative_norm
      nrm hn0 hn_smul hn_add hn_mul hG)

/-- Sufficient condition for any real vector norm `vNorm` compatible with contraction factor
`0 ≤ c < 1` (`vNorm (G *ᵥ v) ≤ c * vNorm v`): global convergence of `x^(k+1) = G *ᵥ x^(k) + f`.
For any matrix norm `mNorm` consistent with `vNorm` (`vNorm (G *ᵥ v) ≤ mNorm G * vNorm v`) and
satisfying `0 ≤ mNorm G < 1`, taking `c = mNorm G` yields convergence. -/
theorem linearIterConverges_of_compatible_vector_norm
    (vNorm : (I → ℝ) → ℝ) (hv0 : ∀ x, vNorm x = 0 → x = 0)
    (hv_smul : ∀ (r : ℝ) x, vNorm (r • x) = |r| * vNorm x)
    (hv_add : ∀ x y, vNorm (x + y) ≤ vNorm x + vNorm y)
    {G : Matrix I I ℝ} {f xStar : I → ℝ} {c : ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcompat : ∀ v : I → ℝ, vNorm (G *ᵥ v) ≤ c * vNorm v) :
    LinearIterConverges G f xStar :=
  (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
    (spectralRadius_map_ofReal_lt_one_of_compatible_vector_norm
      vNorm hv0 hv_smul hv_add hc0 hc1 hcompat)

/-- Weighted consistent-norm convergence witness on `Fin 2`: for
`G = Matrix.of ![![0, 3 / 2], ![1 / 3, 0]]`, `f = ![0, 1]`, and `xStar = ![3, 2]`, the unweighted
`ℓ_∞` norm exceeds `1` (`1 < ‖G‖`), whereas the diagonally weighted consistent matrix norm
`nrm A = ‖W⁻¹ * A * W‖` (`W = diag(2, 1)`) satisfies `nrm G = 3 / 4 < 1`, certifying global
convergence `LinearIterConverges G f xStar`. -/
theorem linearIterConverges_weighted_norm_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3 / 2], ![1 / 3, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let f : Fin 2 → ℝ := ![0, 1]
    let xStar : Fin 2 → ℝ := ![3, 2]
    let nrm : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦ ‖W⁻¹ * A * W‖
    1 < ‖G‖ ∧ nrm G = 3 / 4 ∧ G *ᵥ xStar + f = xStar ∧ LinearIterConverges G f xStar := by
  intro G W f xStar nrm
  obtain ⟨hG_norm, hn0, hn_smul, hn_add, hn_mul, hnG, _⟩ :=
    spectralRadius_weighted_linfty_norm_witness
  have hfix : G *ᵥ xStar + f = xStar := by
    ext i; fin_cases i <;> simp [G, f, xStar] <;> norm_num
  refine ⟨hG_norm, hnG, hfix, ?_⟩
  exact linearIterConverges_of_consistent_matrix_norm
    _ hn0 hn_smul hn_add hn_mul hfix (lt_of_eq_of_lt (show _ = (3 / 4 : ℝ) from hnG) (by norm_num))

end ConvergenceAndError

section L2AndFrobeniusBridges

variable {I : Type*} [Fintype I] [DecidableEq I]

section L2
open scoped Matrix.Norms.L2Operator

/-- Sufficient condition in the complex `ℓ_2` operator norm: `‖G.map Complex.ofReal‖ < 1`
implies convergence. -/
theorem linearIterConverges_of_l2_opNorm_lt_one {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (hG : ‖G.map Complex.ofReal‖ < 1) :
    LinearIterConverges G f xStar :=
  (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
    (spectralRadius_lt_one_of_l2_opNorm_lt_one hG)

end L2

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Sufficient condition in the complex Frobenius norm: `‖G.map Complex.ofReal‖ < 1` implies
convergence. -/
theorem linearIterConverges_of_frobenius_norm_lt_one {G : Matrix I I ℝ} {f xStar : I → ℝ}
    (hfix : G *ᵥ xStar + f = xStar) (hG : ‖G.map Complex.ofReal‖ < 1) :
    LinearIterConverges G f xStar :=
  (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
    (spectralRadius_lt_one_of_frobenius_norm_lt_one hG)

end Frobenius

end L2AndFrobeniusBridges

/-! ### 3. Diagonal-Dominance Convergence, Sharp Repairs, and `Fin 3` Counterexample -/

section DiagDominantTheorems

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Gauss–Seidel convergence under strict row diagonal dominance**:
`A` is invertible, `ρ(G_GS) < 1`, and the GS iteration converges globally to `A⁻¹ *ᵥ b`. -/
theorem thm_gs_diagdom {A : Matrix I I ℝ} (hA : A.IsStrictlyRowDiagDominant) (b : I → ℝ) :
    IsUnit A ∧
      spectralRadius ℂ ((gsIterMatrix A).map Complex.ofReal) < 1 ∧
      LinearIterConverges (gsIterMatrix A) (gsShiftRhs A b) (A⁻¹ *ᵥ b) ∧
      ∀ x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (gsStep A b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  refine ⟨hA.isUnit, hA.spectralRadius_ofReal_gaussSeidel_lt_one, ?_, ?_⟩
  · have hfix : gsIterMatrix A *ᵥ (A⁻¹ *ᵥ b) + gsShiftRhs A b = A⁻¹ *ᵥ b :=
      (gsIter_fixed_iff hA.diag_ne_zero b (A⁻¹ *ᵥ b)).mpr
        (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
          one_mulVec])
    exact (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
      hA.spectralRadius_ofReal_gaussSeidel_lt_one
  · exact fun x₀ ↦ hA.tendsto_forwardGaussSeidelStep_real b x₀

/-- **SGS convergence under strict row diagonal dominance**:
`A` is invertible, `ρ(G_SGS) < 1`, and the SGS iteration converges globally to `A⁻¹ *ᵥ b`. -/
theorem thm_sgs_diagdom_row {A : Matrix I I ℝ} (hA : A.IsStrictlyRowDiagDominant) (b : I → ℝ) :
    IsUnit A ∧
      spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) < 1 ∧
      LinearIterConverges (sgsIterMatrix A) (sgsShiftRhs A b) (A⁻¹ *ᵥ b) ∧
      ∀ x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (sgsStep A b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  refine ⟨hA.isUnit, hA.spectralRadius_ofReal_sgs_lt_one, ?_, ?_⟩
  · have hfix : sgsIterMatrix A *ᵥ (A⁻¹ *ᵥ b) + sgsShiftRhs A b = A⁻¹ *ᵥ b :=
      (sgsIter_fixed_iff hA.diag_ne_zero b (A⁻¹ *ᵥ b)).mpr
        (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
          one_mulVec])
    exact (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
      hA.spectralRadius_ofReal_sgs_lt_one
  · exact fun x₀ ↦ hA.tendsto_symmetricGaussSeidelStep_real b x₀

/-- **SGS convergence under strict column diagonal dominance**:
`A` is invertible, `ρ(G_SGS) < 1`, and global SGS convergence holds. -/
theorem thm_sgs_diagdom_col {A : Matrix I I ℝ} (hA : A.IsStrictlyColDiagDominant) (b : I → ℝ) :
    IsUnit A ∧
      spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) < 1 ∧
      LinearIterConverges (sgsIterMatrix A) (sgsShiftRhs A b) (A⁻¹ *ᵥ b) ∧
      ∀ x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (sgsStep A b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  refine ⟨hA.isUnit, hA.spectralRadius_ofReal_sgs_lt_one, ?_, ?_⟩
  · have hfix : sgsIterMatrix A *ᵥ (A⁻¹ *ᵥ b) + sgsShiftRhs A b = A⁻¹ *ᵥ b :=
      (sgsIter_fixed_iff hA.diag_ne_zero b (A⁻¹ *ᵥ b)).mpr
        (by rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
          one_mulVec])
    exact (linearIterConverges_iff_spectralRadius_lt_one hfix).mpr
      hA.spectralRadius_ofReal_sgs_lt_one
  · exact fun x₀ ↦ hA.tendsto_symmetricGaussSeidelStep_real b x₀

/-- For a nonempty strictly row diagonally dominant matrix `A`, the `ℓ_∞` operator norm
satisfies `‖G_SGS‖ ≤ ‖G_GS‖ < 1`. -/
theorem thm_sgs_diagdom_linfty_opNorm_repair [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    ‖sgsIterMatrix A‖ ≤ ‖gsIterMatrix A‖ ∧ ‖gsIterMatrix A‖ < 1 :=
  ⟨hA.linfty_opNorm_symmetricGaussSeidelMatrix_le, hA.linfty_opNorm_gaussSeidelMatrix_lt_one⟩

/-- For any `2 × 2` real matrix with nonzero diagonal (in particular any strictly row or column
diagonally dominant `2 × 2` matrix), `ρ(G_SGS) = ρ(G_GS)`. -/
theorem thm_sgs_diagdom_fin_two_repair {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : A 0 0 ≠ 0) (h1 : A 1 1 ≠ 0) :
    spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) =
      spectralRadius ℂ ((gsIterMatrix A).map Complex.ofReal) :=
  spectralRadius_ofReal_symmetricGaussSeidelMatrix_fin_two h0 h1

/-- **Non-vacuity positive `Fin 3` witness**: the symmetric tridiagonal matrix
`![![3, -1, 0], ![-1, 3, -1], ![0, -1, 3]]` is strictly row and strictly column diagonally
dominant, with both `ρ(G_GS) < 1` and `ρ(G_SGS) < 1`. -/
theorem thm_sgs_diagdom_tridiag_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(3 : ℝ), -1, 0], ![-1, 3, -1], ![0, -1, 3]]
    A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧
      spectralRadius ℂ ((gsIterMatrix A).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) < 1 := by
  obtain ⟨hrow, hcol, _, hgs, hsgs⟩ := isStrictlyDiagDominant_and_posDef_sgs_threeByThree
  exact ⟨hrow, hcol, hgs, hsgs⟩

/-- **Counterexample to `ρ(G_SGS) ≤ ρ(G_GS)`**: the `3 × 3` matrix
`![![4, 2, 0], ![1, 4, 2], ![0, -1, 4]]` is both strictly row and strictly column diagonally
dominant, satisfies `ρ(G_SGS) < 1` and `ρ(G_GS) = 0`, yet `0 < ρ(G_SGS)` so
`¬ (ρ(G_SGS) ≤ ρ(G_GS))`. -/
theorem thm_sgs_diagdom_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(4 : ℝ), 2, 0], ![1, 4, 2], ![0, -1, 4]]
    A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧
      spectralRadius ℂ ((gsIterMatrix A).map Complex.ofReal) = 0 ∧
      0 < spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) ∧
      spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) < 1 ∧
      ¬ (spectralRadius ℂ ((sgsIterMatrix A).map Complex.ofReal) ≤
        spectralRadius ℂ ((gsIterMatrix A).map Complex.ofReal)) := by
  intro A
  obtain ⟨hrow, hcol, _, hGS0, _, hSGSpos, hnot⟩ :=
    isStrictlyDiagDominant_gaussSeidel_lt_sgs_threeByThree
  exact ⟨hrow, hcol, hGS0, hSGSpos, hrow.spectralRadius_ofReal_sgs_lt_one, hnot⟩

end DiagDominantTheorems

end Papers.arxiv_2606_28113
