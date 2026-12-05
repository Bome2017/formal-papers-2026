module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Group.AddCircle
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.Topology.Algebra.Module.Matrix
public import Papers.arxiv_2609_35722.CochainComplex
public import Papers.arxiv_2609_35722.Refinement
public import Papers.arxiv_2609_35722.TreeReconstruction

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Solve Support, Non-Abelian Conditioning Invariance, and Exact Refinement Conditioning

This module formalizes row solve support and error propagation, Lie-algebra Kronecker conditioning
invariance, exact single-level 2D conditioning $\kappa(\mathbf{I} + \Gamma^\top \Gamma) = V$, the
four-class linear $U(1)$ refinement completion with supports $1, 1, 0, \le 4$, exact
extent-independent refinement conditioning $\kappa = 1$ ($d = 2$) and $\kappa = 2d - 1$ ($d \ge 3$
on even transverse extents), and unimodular torus Haar measure preservation from
`arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.solveSupport`,
  `Papers.arxiv_2609_35722.abs_mulVec_sub_le_solveSupport`,
  `Papers.arxiv_2609_35722.integral_sq_mulVec_sub_eq_solveSupport_mul`: row solve support $k_j$
  and worst-case / uncorrelated error propagation.
- `Papers.arxiv_2609_35722.lieTensoredMatrix`,
  `Papers.arxiv_2609_35722.condNum_one_add_lieTensoredMatrix`: Lie-algebra Kronecker tensoring
  and exact condition-number invariance.
- `Papers.arxiv_2609_35722.singleLevelSolveMatrix2D`,
  `Papers.arxiv_2609_35722.condNum_singleLevel2D_eq_volume`: exact 2D single-level condition
  number $\kappa = V$.
- `Papers.arxiv_2609_35722.u1RefinementCompletion`,
  `Papers.arxiv_2609_35722.refinementSolveMatrix`,
  `Papers.arxiv_2609_35722.condNum_refinementSolveMatrix_two`,
  `Papers.arxiv_2609_35722.condNum_refinementSolveMatrix_eq`: four-class $U(1)$ refinement
  supports $(1, 1, 0, \le 4)$ and exact condition numbers $1$ ($d = 2$) and $2d - 1$ ($d \ge 3$).
- `Papers.arxiv_2609_35722.torusLinearEquiv`,
  `Papers.arxiv_2609_35722.measurePreserving_torusLinearEquiv`: unimodular integer coordinate
  changes on $\mathbb{T}^n$ and Haar measure preservation.

## Source correspondence

- `appendix/03_single_level.tex` (`sec:m.vars`, `sec:m.global`, `tab:conditioning`)
- `appendix/04_refinement.tex` (`app:refine.classes`, `app:blocking`)
- `appendix/05_solve_support.tex` (`app:support`, `app:solve_size`, `tab:support`, `tab:dimscan`)
- `appendix/06_verification.tex` (`app:verify`, `tab:verify`), `appendix/13_two_dimensions.tex`

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Kronecker

private lemma sum_sq_ofLp_eq_norm_sq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    (∑ i : ι, (u.ofLp i) ^ 2) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
private lemma inner_toEuclideanLin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M x y
private lemma isHermitian_one_add_gram {D F : Type*} [Fintype D] [DecidableEq F]
    (Γ : Matrix D F ℝ) : (1 + Γᵀ * Γ : Matrix F F ℝ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]
private lemma posSemidef_one_add_gram {D F : Type*} [Fintype D] [Finite F] [DecidableEq F]
    (Γ : Matrix D F ℝ) : (1 + Γᵀ * Γ : Matrix F F ℝ).PosSemidef := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Γ)).posSemidef
private lemma inner_one_add_gram {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) (x : EuclideanSpace ℝ F) :
    ⟪x, (1 + Γᵀ * Γ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 + ∑ j : D, ((Γ *ᵥ x.ofLp) j) ^ 2 := by
  rw [map_add, LinearMap.add_apply, inner_add_right, show (1 : Matrix F F ℝ).toEuclideanLin x = x by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_dot, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
  exact congrArg (‖x‖ ^ 2 + ·) (Finset.sum_congr rfl fun j _ ↦ (sq ((Γ *ᵥ x.ofLp) j)).symm)
private lemma inner_le_opNorm_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖M‖ * ‖x‖ ^ 2 := by
  simpa only [Matrix.weightedNorm_sq_of_posSemidef hM] using
    Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM x
private lemma l2_opNorm_le_of_forall_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ ι, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2) : ‖M‖ ≤ c := by
  have hle : M ≤ c • (1 : Matrix ι ι ℝ) :=
    (Matrix.le_smul_one_iff_forall_weightedNorm_sq_le hM).mpr fun x ↦ by
      rw [Matrix.weightedNorm_sq_of_posSemidef hM]; exact h x
  calc ‖M‖ ≤ ‖c • (1 : Matrix ι ι ℝ)‖ := Matrix.l2_opNorm_le_of_le hM hle
    _ = c * ‖(1 : Matrix ι ι ℝ)‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hc
    _ = c := mul_one c
private lemma le_l2_opNorm_of_inner_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) {c : ℝ}
    (h : c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ) : c ≤ ‖M‖ :=
  le_of_mul_le_mul_right (h.trans (inner_le_opNorm_mul_norm_sq hM v))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))
private lemma minEig_le_of_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) {c : ℝ}
    (h : ⟪v, M.toEuclideanLin v⟫_ℝ ≤ c * ‖v‖ ^ 2) : Matrix.minEig M ≤ c :=
  le_of_mul_le_mul_right ((Matrix.minEig_mul_norm_sq_le_inner hM v).trans h)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))
private lemma le_minEig_of_forall_inner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ}
    (h : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) :
    c ≤ Matrix.minEig M := by
  rw [Matrix.le_minEig_iff_smul_one_le hM, Matrix.le_iff_forall_inner_toEuclideanLin_le
    (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
          Matrix.transpose_one]) hM]
  intro x; rw [map_smul, LinearMap.smul_apply, inner_smul_right,
    show (1 : Matrix ι ι ℝ).toEuclideanLin x = x by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq]; exact h x

/-! ### 1. Row Solve Support and Error Propagation -/

/-- Row solve support $k_j = |\{i \in F : \Gamma_{j i} \neq 0\}|$ (`app:support`). -/
noncomputable def solveSupport {D F : Type*} [Fintype F] (Γ : Matrix D F ℝ) (j : D) : ℕ :=
  (Finset.univ.filter fun i : F ↦ Γ j i ≠ 0).card
theorem solveSupport_def {D F : Type*} [Fintype F] (Γ : Matrix D F ℝ) (j : D) :
    solveSupport Γ j = (Finset.univ.filter fun i : F ↦ Γ j i ≠ 0).card := by rfl

/-- `solveSupport Γ j = 0` (copied plaquette) iff every entry in row `j` vanishes. -/
theorem solveSupport_eq_zero_iff {D F : Type*} [Fintype F] {Γ : Matrix D F ℝ} {j : D} :
    solveSupport Γ j = 0 ↔ ∀ i : F, Γ j i = 0 := by
  rw [solveSupport_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Correlated error propagation: `|Γ j i| ≤ 1` and `|δ i| ≤ ε` imply `|(Γ *ᵥ δ) j| ≤ k_j * ε`. -/
theorem abs_mulVec_le_solveSupport_mul {D F : Type*} [Fintype F] {Γ : Matrix D F ℝ} {j : D}
    (hΓ : ∀ i : F, |Γ j i| ≤ 1) {δ : F → ℝ} {ε : ℝ} (hδ : ∀ i : F, |δ i| ≤ ε) :
    |(Γ.mulVec δ) j| ≤ (solveSupport Γ j : ℝ) * ε := by
  let S := Finset.univ.filter fun i : F ↦ Γ j i ≠ 0
  have hz : (∑ i ∈ Finset.univ.filter (fun i : F ↦ ¬ Γ j i ≠ 0), Γ j i * δ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [not_not.mp (Finset.mem_filter.mp hi).2, zero_mul]
  rw [show (Γ.mulVec δ) j = ∑ i ∈ S, Γ j i * δ i by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : F ↦ Γ j i ≠ 0), hz, add_zero],
    solveSupport_def]
  calc |∑ i ∈ S, Γ j i * δ i| ≤ ∑ i ∈ S, |Γ j i * δ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, ε := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hΓ i) (abs_nonneg _)).trans (by simpa using hδ i)
    _ = (S.card : ℝ) * ε := by simp

/-- Correlated error propagation for `-Γ.mulVec δ`. -/
theorem abs_neg_mulVec_le_solveSupport_mul {D F : Type*} [Fintype F] {Γ : Matrix D F ℝ} {j : D}
    (hΓ : ∀ i : F, |Γ j i| ≤ 1) {δ : F → ℝ} {ε : ℝ} (hδ : ∀ i : F, |δ i| ≤ ε) :
    |(-Γ.mulVec δ) j| ≤ (solveSupport Γ j : ℝ) * ε := by
  simpa only [Pi.neg_apply, abs_neg] using abs_mulVec_le_solveSupport_mul hΓ hδ

/-- Uncorrelated variance propagation for `{-1, 0, 1}` rows: `∑ i, (Γ j i)^2 * ε^2 = k_j * ε^2`. -/
theorem sum_sq_mul_eq_solveSupport_mul_sq {D F : Type*} [Fintype F] {Γ : Matrix D F ℝ} {j : D}
    (hΓ : ∀ i : F, Γ j i = -1 ∨ Γ j i = 0 ∨ Γ j i = 1) (ε : ℝ) :
    (∑ i : F, (Γ j i) ^ 2 * ε ^ 2) = (solveSupport Γ j : ℝ) * ε ^ 2 := by
  rw [← Finset.sum_mul, solveSupport_def]; congr 1
  have heq : ∀ i ∈ Finset.univ.filter (fun i : F ↦ Γ j i ≠ 0), (Γ j i) ^ 2 = (1 : ℝ) := by
    intro i hi; rcases hΓ i with h | h | h
    · rw [h]; norm_num
    · exact absurd h (Finset.mem_filter.mp hi).2
    · rw [h]; norm_num
  have h0 : (∑ i ∈ Finset.univ.filter (fun i : F ↦ ¬ Γ j i ≠ 0), (Γ j i) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [not_not.mp (Finset.mem_filter.mp hi).2]; norm_num
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : F ↦ Γ j i ≠ 0),
    Finset.sum_congr rfl heq, h0, add_zero]; simp

/-- Uncorrelated RMS error scaling for `0 ≤ ε` and `Γ j i ∈ {-1, 0, 1}`. -/
theorem sqrt_sum_sq_mul_eq_sqrt_solveSupport {D F : Type*} [Fintype F] {Γ : Matrix D F ℝ} {j : D}
    (hΓ : ∀ i : F, Γ j i = -1 ∨ Γ j i = 0 ∨ Γ j i = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (∑ i : F, (Γ j i) ^ 2 * ε ^ 2) = Real.sqrt (solveSupport Γ j) * ε := by
  rw [sum_sq_mul_eq_solveSupport_mul_sq hΓ ε, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]

/-! ### 2. Non-Abelian Lie-Algebra Tensoring and Conditioning Invariance -/

/-- Lie-algebra tensored constraint matrix $\Gamma \otimes \mathbf{I}_g$ (`app:solve_size`). -/
def lieTensoredMatrix {D F : Type*} (Γ : Matrix D F ℝ) (g : ℕ) :
    Matrix (D × Fin g) (F × Fin g) ℝ :=
  Matrix.kroneckerMap (· * ·) Γ (1 : Matrix (Fin g) (Fin g) ℝ)
theorem lieTensoredMatrix_apply {D F : Type*} (Γ : Matrix D F ℝ) (g : ℕ)
    (ja : D × Fin g) (ib : F × Fin g) :
    lieTensoredMatrix Γ g ja ib = if ja.2 = ib.2 then Γ ja.1 ib.1 else 0 := by
  simp [lieTensoredMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Tensoring $\Gamma$ with $\mathbf{I}_g$ preserves every row solve support `solveSupport`. -/
@[simp, grind =] theorem solveSupport_lieTensoredMatrix {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (g : ℕ) (j : D) (a : Fin g) :
    solveSupport (lieTensoredMatrix Γ g) (j, a) = solveSupport Γ j := by
  classical
  have hbij : (Finset.univ.filter fun ib : F × Fin g ↦ lieTensoredMatrix Γ g (j, a) ib ≠ 0) =
      (Finset.univ.filter fun i : F ↦ Γ j i ≠ 0) ×ˢ ({a} : Finset (Fin g)) := by
    ext ⟨i, b⟩; by_cases hab : a = b <;> simp [lieTensoredMatrix_apply, hab, eq_comm]
  rw [solveSupport_def, solveSupport_def, hbij, Finset.card_product, Finset.card_singleton, mul_one]

/-- Algebraic identity $\mathbf{I} + (\Gamma \otimes \mathbf{I}_g)^\top (\Gamma \otimes
\mathbf{I}_g) = (\mathbf{I} + \Gamma^\top \Gamma) \otimes \mathbf{I}_g$. -/
theorem one_add_transpose_mul_self_lieTensoredMatrix {D F : Type*} [Fintype D] [DecidableEq F]
    (Γ : Matrix D F ℝ) (g : ℕ) :
    (1 : Matrix (F × Fin g) (F × Fin g) ℝ) +
        (lieTensoredMatrix Γ g)ᵀ * lieTensoredMatrix Γ g =
      Matrix.kroneckerMap (· * ·) ((1 : Matrix F F ℝ) + Γᵀ * Γ)
        (1 : Matrix (Fin g) (Fin g) ℝ) := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, lieTensoredMatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha; simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq']
    by_cases hi : i₁ = i₂ <;> simp [hi]
  · have h0 : (∑ j : D, ∑ b : Fin g,
        (if b = a₁ then Γ j i₁ else 0) * (if b = a₂ then Γ j i₂ else 0)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        by_cases hb : b = a₁ <;> simp [hb, ha]
    rw [h0]; simp [ha]

section KroneckerSliceHelpers
private def sliceVec {F : Type*} {g : ℕ} (w : EuclideanSpace ℝ (F × Fin g)) (a : Fin g) :
    EuclideanSpace ℝ F := WithLp.toLp 2 (fun i : F ↦ w.ofLp (i, a))
private def embedSlice {F : Type*} {g : ℕ} (a₀ : Fin g) (v : EuclideanSpace ℝ F) :
    EuclideanSpace ℝ (F × Fin g) :=
  WithLp.toLp 2 (fun p : F × Fin g ↦ if p.2 = a₀ then v.ofLp p.1 else 0)
private lemma norm_sq_eq_sum_sliceVec {F : Type*} [Fintype F] {g : ℕ}
    (w : EuclideanSpace ℝ (F × Fin g)) : ‖w‖ ^ 2 = ∑ a : Fin g, ‖sliceVec w a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, sliceVec, Fintype.sum_prod_type]; exact Finset.sum_comm
private lemma norm_embedSlice {F : Type*} [Fintype F] {g : ℕ} (a₀ : Fin g)
    (v : EuclideanSpace ℝ F) : ‖embedSlice a₀ v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, embedSlice, Fintype.sum_prod_type])
private lemma sliceVec_embedSlice {F : Type*} {g : ℕ} (a₀ a : Fin g) (v : EuclideanSpace ℝ F) :
    sliceVec (embedSlice a₀ v) a = if a = a₀ then v else 0 := by
  ext i; by_cases ha : a = a₀ <;> simp [sliceVec, embedSlice, ha]
private lemma inner_kronecker_one_toEuclideanLin {F : Type*} [Fintype F] [DecidableEq F]
    (M : Matrix F F ℝ) {g : ℕ} (w : EuclideanSpace ℝ (F × Fin g)) :
    ⟪w, (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin g) (Fin g) ℝ)).toEuclideanLin w⟫_ℝ =
      ∑ a : Fin g, ⟪sliceVec w a, M.toEuclideanLin (sliceVec w a)⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot]; simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_toEuclideanLin_eq_dot]; simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w.ofLp (i, a) * ·) ?_
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, sliceVec, ite_mul, mul_ite]
private lemma minEig_kronecker_one {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    {M : Matrix F F ℝ} (hM : M.IsHermitian) (g : ℕ) [NeZero g] :
    Matrix.minEig (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin g) (Fin g) ℝ)) =
      Matrix.minEig M := by
  let a₀ : Fin g := ⟨0, NeZero.pos g⟩
  have : Nonempty (F × Fin g) := ⟨(Classical.arbitrary F, a₀)⟩
  let Mg := Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin g) (Fin g) ℝ)
  have hMg : Mg.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm] at hM ⊢
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩; simp [Mg, Matrix.kroneckerMap_apply, Matrix.one_apply, hM.apply, eq_comm]
  apply le_antisymm
  · refine le_minEig_of_forall_inner hM fun v ↦ ?_
    simpa [Mg, inner_kronecker_one_toEuclideanLin, sliceVec_embedSlice, norm_embedSlice,
      apply_ite (fun u : EuclideanSpace ℝ F ↦ ⟪u, M.toEuclideanLin u⟫_ℝ)] using
      Matrix.minEig_mul_norm_sq_le_inner hMg (embedSlice a₀ v)
  · refine le_minEig_of_forall_inner hMg fun w ↦ ?_
    rw [norm_sq_eq_sum_sliceVec, Finset.mul_sum, inner_kronecker_one_toEuclideanLin]
    exact Finset.sum_le_sum fun a _ ↦ Matrix.minEig_mul_norm_sq_le_inner hM (sliceVec w a)
end KroneckerSliceHelpers

/-- Exact spectral-norm invariance under Lie-algebra tensoring. -/
theorem norm_one_add_lieTensoredMatrix {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) (g : ℕ) [NeZero g] :
    ‖(1 : Matrix (F × Fin g) (F × Fin g) ℝ) +
        (lieTensoredMatrix Γ g)ᵀ * lieTensoredMatrix Γ g‖ = ‖(1 : Matrix F F ℝ) + Γᵀ * Γ‖ := by
  have hM := posSemidef_one_add_gram Γ
  have hMg := posSemidef_one_add_gram (lieTensoredMatrix Γ g)
  apply le_antisymm
  · refine l2_opNorm_le_of_forall_inner_le hMg (norm_nonneg _) fun w ↦ ?_
    rw [one_add_transpose_mul_self_lieTensoredMatrix, inner_kronecker_one_toEuclideanLin,
      norm_sq_eq_sum_sliceVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ inner_le_opNorm_mul_norm_sq hM (sliceVec w a)
  · let a₀ : Fin g := ⟨0, NeZero.pos g⟩
    refine l2_opNorm_le_of_forall_inner_le hM (norm_nonneg _) fun v ↦ ?_
    have h := inner_le_opNorm_mul_norm_sq hMg (embedSlice a₀ v)
    conv at h =>
      lhs; rw [one_add_transpose_mul_self_lieTensoredMatrix, inner_kronecker_one_toEuclideanLin]
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [sliceVec_embedSlice, ha])
      (fun h0 ↦ absurd (Finset.mem_univ a₀) h0)] at h
    simpa only [sliceVec_embedSlice, ↓reduceIte, norm_embedSlice] using h

/-- Exact minimum-eigenvalue invariance under Lie-algebra tensoring. -/
theorem minEig_one_add_lieTensoredMatrix {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    [Nonempty F] (Γ : Matrix D F ℝ) (g : ℕ) [NeZero g] :
    Matrix.minEig ((1 : Matrix (F × Fin g) (F × Fin g) ℝ) +
        (lieTensoredMatrix Γ g)ᵀ * lieTensoredMatrix Γ g) =
      Matrix.minEig ((1 : Matrix F F ℝ) + Γᵀ * Γ) := by
  rw [one_add_transpose_mul_self_lieTensoredMatrix]
  exact minEig_kronecker_one (isHermitian_one_add_gram Γ) g

/-- Exact condition-number invariance under Lie-algebra tensoring (`app:solve_size`, `app:twod`). -/
theorem condNum_one_add_lieTensoredMatrix {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    [Nonempty F] (Γ : Matrix D F ℝ) (g : ℕ) [NeZero g] :
    Matrix.condNum ((1 : Matrix (F × Fin g) (F × Fin g) ℝ) +
        (lieTensoredMatrix Γ g)ᵀ * lieTensoredMatrix Γ g) =
      Matrix.condNum ((1 : Matrix F F ℝ) + Γᵀ * Γ) := by
  rw [Matrix.condNum_def, Matrix.condNum_def, norm_one_add_lieTensoredMatrix,
    minEig_one_add_lieTensoredMatrix]

/-! ### 3. Exact Single-Level 2D Conditioning $\kappa = V$ -/

/-- The single global-closure row $\mathbf{1}^\top \in \mathbb{R}^{1 \times F}$ of all ones. -/
def onesRow (F : Type*) : Matrix (Fin 1) F ℝ := Matrix.of fun _ _ ↦ 1
private lemma inner_one_add_onesRow {F : Type*} [Fintype F] [DecidableEq F]
    (v : EuclideanSpace ℝ F) :
    ⟪v, ((1 : Matrix F F ℝ) + (onesRow F)ᵀ * onesRow F).toEuclideanLin v⟫_ℝ =
      ‖v‖ ^ 2 + (∑ i : F, v.ofLp i) ^ 2 := by
  rw [inner_one_add_gram, Fin.sum_univ_one]; simp [onesRow, Matrix.mulVec, dotProduct]

/-- Exact spectral norm `‖1 + (onesRow F)ᵀ * onesRow F‖ = Fintype.card F + 1`. -/
theorem norm_one_add_onesRow (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F] :
    ‖(1 : Matrix F F ℝ) + (onesRow F)ᵀ * onesRow F‖ = (Fintype.card F : ℝ) + 1 := by
  have hM := posSemidef_one_add_gram (onesRow F)
  apply le_antisymm
  · refine l2_opNorm_le_of_forall_inner_le hM (by positivity) fun v ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : F ↦ (1 : ℝ)) (fun i ↦ v.ofLp i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sum_sq_ofLp_eq_norm_sq] at hcs
    rw [inner_one_add_onesRow]; linarith
  · let u : EuclideanSpace ℝ F := WithLp.toLp 2 (fun _ : F ↦ (1 : ℝ))
    have hu_sq : ‖u‖ ^ 2 = (Fintype.card F : ℝ) := by simp [EuclideanSpace.norm_sq_eq, u]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
      rw [h0, norm_zero, sq, mul_zero] at hu_sq; linarith
    refine le_l2_opNorm_of_inner_ge hM hu_ne ?_
    rw [inner_one_add_onesRow, hu_sq]
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring_nf; exact le_rfl

/-- When `2 ≤ Fintype.card F`, `Matrix.minEig (1 + (onesRow F)ᵀ * onesRow F) = 1`. -/
theorem minEig_one_add_onesRow {F : Type*} [Fintype F] [DecidableEq F]
    (hcard : 2 ≤ Fintype.card F) :
    Matrix.minEig ((1 : Matrix F F ℝ) + (onesRow F)ᵀ * onesRow F) = 1 := by
  have : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  have hM := isHermitian_one_add_gram (onesRow F)
  apply le_antisymm
  · obtain ⟨i₁, i₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card F by omega)
    let v : EuclideanSpace ℝ F :=
      EuclideanSpace.single i₁ (1 : ℝ) - EuclideanSpace.single i₂ (1 : ℝ)
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hv1 : v.ofLp i₁ = 0 := congrFun (congrArg WithLp.ofLp h0) i₁; simp [v, hne] at hv1
    refine minEig_le_of_inner_le hM hv_ne ?_
    rw [inner_one_add_onesRow, show (∑ i : F, v.ofLp i) = 0 by simp [v, Finset.sum_sub_distrib]]
    linarith
  · refine le_minEig_of_forall_inner hM fun v ↦ ?_
    rw [inner_one_add_onesRow]; linarith [sq_nonneg (∑ i : F, v.ofLp i)]

/-- Exact condition number `Matrix.condNum (1 + (onesRow F)ᵀ * onesRow F) = Fintype.card F + 1`. -/
theorem condNum_one_add_onesRow {F : Type*} [Fintype F] [DecidableEq F]
    (hcard : 2 ≤ Fintype.card F) :
    Matrix.condNum ((1 : Matrix F F ℝ) + (onesRow F)ᵀ * onesRow F) = (Fintype.card F : ℝ) + 1 := by
  have : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  rw [Matrix.condNum_def, norm_one_add_onesRow, minEig_one_add_onesRow hcard, div_one]

/-- Exact cardinality $|F| = V - 1$ of `FreePlaquetteIdx2D L` on any 2D periodic torus. -/
theorem card_freePlaquetteIdx2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (FreePlaquetteIdx2D L) = latticeVolume 2 L - 1 := by
  have hlink := Fintype.card_congr (freePlaqHolonomyEquivNonTreeIdx2D L)
  rw [Fintype.card_sum, Fintype.card_fin] at hlink
  have hcompl := Fintype.card_subtype_compl (fun e : TorusSite 2 L × Fin 2 ↦ isCombTreeLink e.1 e.2)
  have hle := Fintype.card_subtype_le (fun e : TorusSite 2 L × Fin 2 ↦ isCombTreeLink e.1 e.2)
  rw [card_combTreeLinks, Fintype.card_prod, card_torusSite, Fintype.card_fin] at hcompl hle
  have hpos := latticeVolume_pos 2 L
  change Fintype.card (NonTreeLinkIdx2D L) = _ at hcompl; omega

/-- Exact 2D single-level conditioning $\kappa = V$ (`app:solve_size`, `tab:dimscan`) for `U(1)`
and any Lie-algebra dimension `g` (`SU(N)`) whenever `3 ≤ V`. -/
theorem condNum_singleLevel2D_eq_volume (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (hV : 3 ≤ latticeVolume 2 L) (g : ℕ) [NeZero g] :
    Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D L) (FreePlaquetteIdx2D L) ℝ) +
        (onesRow (FreePlaquetteIdx2D L))ᵀ * onesRow (FreePlaquetteIdx2D L)) =
      (latticeVolume 2 L : ℝ) ∧
    Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D L × Fin g) (FreePlaquetteIdx2D L × Fin g) ℝ) +
        (lieTensoredMatrix (onesRow (FreePlaquetteIdx2D L)) g)ᵀ *
          lieTensoredMatrix (onesRow (FreePlaquetteIdx2D L)) g) =
      (latticeVolume 2 L : ℝ) := by
  have hcard : 2 ≤ Fintype.card (FreePlaquetteIdx2D L) := by rw [card_freePlaquetteIdx2D]; omega
  have : Nonempty (FreePlaquetteIdx2D L) := Fintype.card_pos_iff.mp (by omega)
  have h1 : Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D L) _ ℝ) +
      (onesRow (FreePlaquetteIdx2D L))ᵀ * onesRow _) = (latticeVolume 2 L : ℝ) := by
    rw [condNum_one_add_onesRow hcard, card_freePlaquetteIdx2D, Nat.cast_sub (by omega),
      Nat.cast_one, sub_add_cancel]
  exact ⟨h1, (condNum_one_add_lieTensoredMatrix (onesRow (FreePlaquetteIdx2D L)) g).trans h1⟩

/-- Concrete 2D single-level conditioning benchmarks (`tab:dimscan`, `tab:solve_size`):
$\kappa = 16, 64, 256, 1024, 4096$ on $4^2, 8^2, 16^2, 32^2, 64^2$ (and $256$ for $SU(2)$). -/
theorem condNum_singleLevel2D_benchmarks :
    let κ2D (n : ℕ) [NeZero n] : ℝ :=
      Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D (fun _ ↦ n)) _ ℝ) +
        (onesRow (FreePlaquetteIdx2D (fun _ ↦ n)))ᵀ * onesRow _)
    κ2D 4 = 16 ∧ κ2D 8 = 64 ∧ κ2D 16 = 256 ∧ κ2D 32 = 1024 ∧ κ2D 64 = 4096 ∧
    Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D (fun _ ↦ 16) × Fin 3) _ ℝ) +
      (lieTensoredMatrix (onesRow (FreePlaquetteIdx2D (fun _ ↦ 16))) 3)ᵀ *
        lieTensoredMatrix (onesRow (FreePlaquetteIdx2D (fun _ ↦ 16))) 3) = 256 := by
  dsimp only
  have hvol (n : ℕ) : latticeVolume 2 (fun _ ↦ n) = n ^ 2 := by simp [latticeVolume_def]
  have hk (n : ℕ) [NeZero n] (hn : 3 ≤ n ^ 2) :
      Matrix.condNum ((1 : Matrix (FreePlaquetteIdx2D (fun _ ↦ n)) _ ℝ) +
        (onesRow (FreePlaquetteIdx2D (fun _ ↦ n)))ᵀ * onesRow _) = (n : ℝ) ^ 2 := by
    rw [(condNum_singleLevel2D_eq_volume (fun _ ↦ n) (by rwa [hvol]) 1).1, hvol, Nat.cast_pow]
  refine ⟨by rw [hk 4 (by decide)]; norm_num, by rw [hk 8 (by decide)]; norm_num,
    by rw [hk 16 (by decide)]; norm_num, by rw [hk 32 (by decide)]; norm_num,
    by rw [hk 64 (by decide)]; norm_num, ?_⟩
  rw [(condNum_singleLevel2D_eq_volume (fun _ ↦ 16) (by rw [hvol]; decide) 3).2, hvol]; norm_num

/-! ### 4. Four-Class Linear $U(1)$ Refinement Completion and Supports $1, 1, 0, \le 4$ -/

/-- Free refinement angle indices $(X, \nu)$ ($\nu \neq \mu$) when doubling coordinate `μ`. -/
abbrev RefinementAngleIdx (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) : Type :=
  TorusSite d L × { ν : Fin d // ν ≠ μ }
/-- Strictly ordered coordinate planes $(\nu, \rho)$ transverse to `μ` ($\nu, \rho \neq \mu$). -/
abbrev TransverseFaceIdx (d : ℕ) (μ : Fin d) : Type := { f : FaceIdx d // f.1.1 ≠ μ ∧ f.1.2 ≠ μ }
/-- Determined fine plaquettes in a single-direction refinement along `μ` (Classes 2, 3, and 4). -/
abbrev RefinementDetIdx (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) : Type :=
  (TorusSite d L × { ν : Fin d // ν ≠ μ }) ⊕
    (TorusSite d L × TransverseFaceIdx d μ) ⊕ (TorusSite d L × TransverseFaceIdx d μ)
/-- Class 2 determined index (odd $\mu$-partner at $2X + \hat\mu$). -/
abbrev detOddPartner {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (X : TorusSite d L) (ν : { ν : Fin d // ν ≠ μ }) : RefinementDetIdx d L μ := Sum.inl (X, ν)
/-- Class 3 determined index (copied transverse plaquette at $2X$). -/
abbrev detEvenTransverse {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (X : TorusSite d L) (f : TransverseFaceIdx d μ) : RefinementDetIdx d L μ :=
  Sum.inr (Sum.inl (X, f))
/-- Class 4 determined index (cube-determined transverse plaquette at $2X + \hat\mu$). -/
abbrev detOddTransverse {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (X : TorusSite d L) (f : TransverseFaceIdx d μ) : RefinementDetIdx d L μ :=
  Sum.inr (Sum.inr (X, f))

/-- Transverse exterior derivative $(\mathrm{d}_\perp F)_{\nu\rho}(X)$ in Class 4 (`eq:classes`). -/
def transverseCurl {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L) (f : TransverseFaceIdx d μ) : ℝ :=
  (F (shift X f.1.1.1, ⟨f.1.1.2, f.2.2⟩) - F (X, ⟨f.1.1.2, f.2.2⟩)) -
    (F (shift X f.1.1.2, ⟨f.1.1.1, f.2.1⟩) - F (X, ⟨f.1.1.1, f.2.1⟩))

/-- Linearized four-class $U(1)$ refinement completion `R_i` (`eq:classes`, `eq:rowK`). -/
def u1RefinementCompletion {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ) : Cochain2 d (doubleExtent L μ) :=
  fun x f ↦ match (siteParityEquiv L μ).symm x with
    | Sum.inl X =>
      if h1 : f.1.1 = μ then F (X, ⟨f.1.2, fun h2 ↦ (ne_of_lt f.2) (h1.trans h2.symm)⟩)
      else if f.1.2 = μ then -F (X, ⟨f.1.1, h1⟩) else Φ X f
    | Sum.inr X =>
      if h1 : f.1.1 = μ then Φ X f - F (X, ⟨f.1.2, fun h2 ↦ (ne_of_lt f.2) (h1.trans h2.symm)⟩)
      else if h2 : f.1.2 = μ then Φ X f + F (X, ⟨f.1.1, h1⟩)
      else Φ X f + transverseCurl L μ F X ⟨f, h1, h2⟩
@[simp, grind =] theorem u1RefinementCompletion_embedEven {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ)
    (X : TorusSite d L) (f : FaceIdx d) :
    u1RefinementCompletion L μ Φ F (embedEven L μ X) f =
      if h1 : f.1.1 = μ then F (X, ⟨f.1.2, fun h2 ↦ (ne_of_lt f.2) (h1.trans h2.symm)⟩)
      else if f.1.2 = μ then -F (X, ⟨f.1.1, h1⟩) else Φ X f := by simp [u1RefinementCompletion]
@[simp, grind =] theorem u1RefinementCompletion_embedOdd {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ)
    (X : TorusSite d L) (f : FaceIdx d) :
    u1RefinementCompletion L μ Φ F (embedOdd L μ X) f =
      if h1 : f.1.1 = μ then Φ X f - F (X, ⟨f.1.2, fun h2 ↦ (ne_of_lt f.2) (h1.trans h2.symm)⟩)
      else if h2 : f.1.2 = μ then Φ X f + F (X, ⟨f.1.1, h1⟩)
      else Φ X f + transverseCurl L μ F X ⟨f, h1, h2⟩ := by simp [u1RefinementCompletion]

/-- Exact blocking recovery (`eq:rowK`): `angleBlockMap` recovers `Φ` identically for every `F`. -/
@[simp, grind =] theorem angleBlockMap_u1RefinementCompletion {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ) :
    angleBlockMap d L μ (u1RefinementCompletion L μ Φ F) = Φ := by
  ext X f; by_cases h1 : f.1.1 = μ
  · simp [h1]
  · by_cases h2 : f.1.2 = μ <;> simp [h1, h2]

private def refineAngleLinks {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (F : RefinementAngleIdx d L μ → ℝ) : Cochain1 d (doubleExtent L μ) :=
  fun x α ↦ match (siteParityEquiv L μ).symm x with
    | Sum.inl _ => 0 | Sum.inr X => if h : α = μ then 0 else F (X, ⟨α, h⟩)
private lemma u1RefinementCompletion_eq_add_coboundary1 {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ) :
    u1RefinementCompletion L μ Φ F =
      u1RefinementCompletion L μ Φ 0 + coboundary1 (refineAngleLinks L μ F) := by
  ext x ⟨⟨α, β⟩, hαβ⟩
  change _ = u1RefinementCompletion L μ Φ 0 x ⟨(α, β), hαβ⟩ +
    coboundary1 (refineAngleLinks L μ F) x ⟨(α, β), hαβ⟩
  rw [coboundary1_apply, plaquetteAngle_def]
  rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · rw [siteParityEquiv_inl]; rcases eq_or_ne α μ with rfl | hα
    · simp [refineAngleLinks, hαβ.ne']
    · rcases eq_or_ne β μ with rfl | hβ
      · simp [refineAngleLinks, hα]
      · simp [refineAngleLinks, hα, hβ]
  · rw [siteParityEquiv_inr]; rcases eq_or_ne α μ with rfl | hα
    · simp [refineAngleLinks, hαβ.ne']; ring
    · rcases eq_or_ne β μ with rfl | hβ
      · simp [refineAngleLinks, hα]
      · simp [refineAngleLinks, hα, hβ, transverseCurl]; ring
private lemma coboundary2_eq_zero_iff {d : ℕ} {L : Fin d → ℕ} {ψ : Cochain2 d L} :
    coboundary2 ψ = 0 ↔ cubeCoboundary ψ = 0 :=
  ⟨fun h ↦ by ext x c; simpa [coboundary2_apply] using congrFun (congrFun h x) c,
   fun h ↦ by ext x c; simpa [coboundary2_apply] using congrFun (congrFun h x) c⟩

/-- Exact Bianchi preservation (`eq:classes`, `tab:verify`): `coboundary2 Φ = 0` implies
`coboundary2 (u1RefinementCompletion L μ Φ F) = 0` for every `F`. -/
theorem coboundary2_u1RefinementCompletion {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) {Φ : Cochain2 d L} (hΦ : coboundary2 Φ = 0) (F : RefinementAngleIdx d L μ → ℝ) :
    coboundary2 (u1RefinementCompletion L μ Φ F) = 0 := by
  have hd12 : coboundary2 (coboundary1 (refineAngleLinks L μ F)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (coboundary2_comp_coboundary1 d (doubleExtent L μ))
        (refineAngleLinks L μ F)
  rw [u1RefinementCompletion_eq_add_coboundary1, map_add, hd12, add_zero]
  have hodd (X : TorusSite d L) (f : FaceIdx d) :
      u1RefinementCompletion L μ Φ 0 (embedOdd L μ X) f = Φ X f := by
    by_cases h1 : f.1.1 = μ
    · simp [h1]
    · by_cases h2 : f.1.2 = μ <;> simp [h1, h2, transverseCurl]
  ext x ⟨⟨α, β, γ⟩, hαβ, hβγ⟩; rw [coboundary2_apply, Pi.zero_apply, Pi.zero_apply]
  have hαγ : α < γ := lt_trans hαβ hβγ
  have hc0 (X : TorusSite d L) : cubeCoboundary Φ X ⟨(α, β, γ), hαβ, hβγ⟩ = 0 := by
    simpa [coboundary2_apply] using congrFun (congrFun hΦ X) ⟨(α, β, γ), hαβ, hβγ⟩
  rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · rw [siteParityEquiv_inl, cubeCoboundary_def]; dsimp only
    rcases eq_or_ne α μ with rfl | hα
    · simp [hodd, hαβ.ne', hαγ.ne']
    · rcases eq_or_ne β μ with rfl | hβ
      · simp [hodd, hα, hβγ.ne']
      · rcases eq_or_ne γ μ with rfl | hγ
        · simp [hodd, hα, hβ]
        · simpa [hα, hβ, hγ, cubeCoboundary_def] using hc0 X
  · rw [siteParityEquiv_inr, cubeCoboundary_def]; dsimp only
    rcases eq_or_ne α μ with rfl | hα
    · simpa [hodd, hαβ.ne', hαγ.ne', cubeCoboundary_def] using hc0 X
    · rcases eq_or_ne β μ with rfl | hβ
      · simpa [hodd, hα, hβγ.ne', cubeCoboundary_def] using hc0 X
      · rcases eq_or_ne γ μ with rfl | hγ
        · simpa [hodd, hα, hβ, cubeCoboundary_def] using hc0 X
        · simpa [hodd, hα, hβ, hγ, cubeCoboundary_def] using hc0 X

/-- Oriented $\mu$-face associated with a transverse direction `ν ≠ μ`. -/
def muFace {d : ℕ} (μ : Fin d) (ν : { ν : Fin d // ν ≠ μ }) : FaceIdx d :=
  if h : μ < ν.1 then ⟨(μ, ν.1), h⟩ else ⟨(ν.1, μ), lt_of_le_of_ne (not_lt.mp h) ν.2⟩
/-- Orientation sign `+1` (`μ < ν`) or `-1` (`ν < μ`) aligning `FaceIdx d` with $P_{\mu\nu}$. -/
def muFaceSign {d : ℕ} (μ : Fin d) (ν : { ν : Fin d // ν ≠ μ }) : ℝ := if μ < ν.1 then 1 else -1
@[simp, grind =] theorem muFaceSign_sq {d : ℕ} (μ : Fin d) (ν : { ν : Fin d // ν ≠ μ }) :
    muFaceSign μ ν ^ 2 = 1 := by unfold muFaceSign; split_ifs <;> norm_num

/-- Readout map extracting `F (X, ν)` from the $\mu$-even $\mu$-faces of a fine 2-cochain `φ`. -/
def extractRefinementAngles {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (φ : Cochain2 d (doubleExtent L μ)) : RefinementAngleIdx d L μ → ℝ :=
  fun p ↦ muFaceSign μ p.2 * φ (embedEven L μ p.1) (muFace μ p.2)
@[simp, grind =] theorem extractRefinementAngles_u1RefinementCompletion {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ) :
    extractRefinementAngles L μ (u1RefinementCompletion L μ Φ F) = F := by
  ext ⟨X, ν, hν⟩; unfold extractRefinementAngles muFace muFaceSign
  by_cases h : μ < ν <;> simp [h, hν]

/-- Uniqueness on Bianchi-closed fine 2-cochains (`eq:classes`). -/
theorem eq_u1RefinementCompletion_of_coboundary2_eq_zero {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) {φ : Cochain2 d (doubleExtent L μ)} (hφ : coboundary2 φ = 0) :
    φ = u1RefinementCompletion L μ (angleBlockMap d L μ φ) (extractRefinementAngles L μ φ) := by
  have hΦ : coboundary2 (angleBlockMap d L μ φ) = 0 := coboundary2_eq_zero_iff.mpr
    (cubeCoboundary_angleBlockMap_eq_zero L μ (coboundary2_eq_zero_iff.mp hφ))
  let ψ := φ - u1RefinementCompletion L μ (angleBlockMap d L μ φ) (extractRefinementAngles L μ φ)
  have hψ2 : coboundary2 ψ = 0 := by
    rw [map_sub, hφ, coboundary2_u1RefinementCompletion L μ hΦ, sub_self]
  have hψB : angleBlockMap d L μ ψ = 0 := by
    rw [map_sub, angleBlockMap_u1RefinementCompletion, sub_self]
  have hψE : extractRefinementAngles L μ ψ = 0 := by
    rw [show extractRefinementAngles L μ ψ = extractRefinementAngles L μ φ -
        extractRefinementAngles L μ (u1RefinementCompletion L μ (angleBlockMap d L μ φ)
          (extractRefinementAngles L μ φ)) by ext p; dsimp [ψ, extractRefinementAngles]; ring,
      extractRefinementAngles_u1RefinementCompletion, sub_self]
  suffices h0 : ψ = 0 from sub_eq_zero.mp h0
  have heven (X : TorusSite d L) (f : FaceIdx d) : ψ (embedEven L μ X) f = 0 := by
    rcases f with ⟨⟨α, β⟩, hαβ⟩; rcases eq_or_ne α μ with rfl | hα
    · simpa [extractRefinementAngles, muFaceSign, muFace, hαβ] using congrFun hψE (X, ⟨β, hαβ.ne'⟩)
    · rcases eq_or_ne β μ with rfl | hβ
      · have h0 := congrFun hψE (X, ⟨α, hαβ.ne⟩)
        simp only [extractRefinementAngles, muFaceSign, muFace, not_lt_of_gt hαβ, ↓reduceIte,
          ↓reduceDIte, Pi.zero_apply] at h0; linarith
      · simpa [hα, hβ] using congrFun (congrFun hψB X) ⟨(α, β), hαβ⟩
  ext x f; change ψ x f = 0; rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · rw [siteParityEquiv_inl]; exact heven X f
  · rw [siteParityEquiv_inr]; by_cases hmem : f.1.1 = μ ∨ f.1.2 = μ
    · have hb := congrFun (congrFun hψB X) f
      rw [angleBlockMap_apply_of_mem _ _ hmem, heven X f, zero_add] at hb; exact hb
    · push Not at hmem; rcases f with ⟨⟨ν, ρ⟩, hνρ⟩; rcases hmem with ⟨hν, hρ⟩
      rcases lt_trichotomy μ ν with hμν | rfl | hνμ
      · simpa [coboundary2_apply, cubeCoboundary_def, hν, hρ, heven] using
          congrFun (congrFun hψ2 (embedEven L μ X)) ⟨(μ, ν, ρ), hμν, hνρ⟩
      · exact absurd rfl hν
      · rcases lt_trichotomy μ ρ with hμρ | rfl | hρμ
        · have hc := congrFun (congrFun hψ2 (embedEven L μ X)) ⟨(ν, μ, ρ), hνμ, hμρ⟩
          simp only [coboundary2_apply, cubeCoboundary_def, Pi.zero_apply, shift_embedEven_self,
            shift_embedEven_of_ne L hν, shift_embedEven_of_ne L hρ, heven] at hc; linarith
        · exact absurd rfl hρ
        · simpa [coboundary2_apply, cubeCoboundary_def, hν, hρ, heven] using
            congrFun (congrFun hψ2 (embedEven L μ X)) ⟨(ν, ρ, μ), hνρ, hρμ⟩

/-- Exact linear bijection (`eq:coords`) on Bianchi-closed 2-cochains. -/
def u1RefinementClosedEquiv (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    LinearMap.ker (coboundary2 (d := d) (L := doubleExtent L μ)) ≃ₗ[ℝ]
      LinearMap.ker (coboundary2 (d := d) (L := L)) × (RefinementAngleIdx d L μ → ℝ) where
  toFun φ := (⟨angleBlockMap d L μ φ.1, LinearMap.mem_ker.mpr (coboundary2_eq_zero_iff.mpr
      (cubeCoboundary_angleBlockMap_eq_zero L μ
        (coboundary2_eq_zero_iff.mp (LinearMap.mem_ker.mp φ.2))))⟩, extractRefinementAngles L μ φ.1)
  map_add' _ _ := Prod.ext (Subtype.ext (map_add _ _ _))
    (by ext p; simp [extractRefinementAngles, mul_add])
  map_smul' _ _ := Prod.ext (Subtype.ext (map_smul _ _ _))
    (by ext p; simp [extractRefinementAngles, mul_left_comm])
  invFun p := ⟨u1RefinementCompletion L μ p.1.1 p.2, LinearMap.mem_ker.mpr
    (coboundary2_u1RefinementCompletion L μ (LinearMap.mem_ker.mp p.1.2) p.2)⟩
  left_inv φ := Subtype.ext
    (eq_u1RefinementCompletion_of_coboundary2_eq_zero L μ (LinearMap.mem_ker.mp φ.2)).symm
  right_inv := fun ⟨Φ, F⟩ ↦ Prod.ext (Subtype.ext (angleBlockMap_u1RefinementCompletion L μ Φ.1 F))
    (extractRefinementAngles_u1RefinementCompletion L μ Φ.1 F)

/-- Embedding of `RefinementDetIdx d L μ` into fine plaquettes `(x, f)`. -/
def finePlaquetteOfDet {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    RefinementDetIdx d L μ → TorusSite d (doubleExtent L μ) × FaceIdx d
  | Sum.inl (X, ν) => (embedOdd L μ X, muFace μ ν)
  | Sum.inr (Sum.inl (X, f)) => (embedEven L μ X, f.1)
  | Sum.inr (Sum.inr (X, f)) => (embedOdd L μ X, f.1)
private def faceSplitEquiv {d : ℕ} (μ : Fin d) :
    { ν : Fin d // ν ≠ μ } ⊕ TransverseFaceIdx d μ ≃ FaceIdx d where
  toFun | Sum.inl ν => muFace μ ν | Sum.inr f => f.1
  invFun f :=
    if h1 : f.1.1 = μ then Sum.inl ⟨f.1.2, fun h2 ↦ (ne_of_lt f.2) (h1.trans h2.symm)⟩
    else if h2 : f.1.2 = μ then Sum.inl ⟨f.1.1, h1⟩ else Sum.inr ⟨f, h1, h2⟩
  left_inv
    | Sum.inl ⟨ν, hν⟩ => by by_cases h : μ < ν <;> simp [muFace, h, hν]
    | Sum.inr ⟨_, h1, h2⟩ => by simp [h1, h2]
  right_inv := fun ⟨⟨α, β⟩, hαβ⟩ ↦ by
    rcases eq_or_ne α μ with rfl | hα
    · simp [muFace, hαβ]
    · rcases eq_or_ne β μ with rfl | hβ
      · simp [muFace, hα, not_lt_of_gt hαβ]
      · simp [hα, hβ]

/-- Partition bijection splitting fine plaquettes into generated and determined coordinates. -/
def finePlaquettePartitionEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) :
    RefinementAngleIdx d L μ ⊕ RefinementDetIdx d L μ ≃
      TorusSite d (doubleExtent L μ) × FaceIdx d :=
  let shuf {A B C D : Type} : A ⊕ (B ⊕ (C ⊕ D)) ≃ (A ⊕ C) ⊕ (B ⊕ D) :=
    (((Equiv.refl A).sumCongr (Equiv.sumAssoc B C D).symm).trans
      ((Equiv.sumAssoc A (B ⊕ C) D).symm.trans ((((Equiv.refl A).sumCongr
        (Equiv.sumComm B C)).trans (Equiv.sumAssoc A C B).symm).sumCongr (Equiv.refl D)))).trans
      (Equiv.sumAssoc (A ⊕ C) B D)
  shuf.trans (((Equiv.prodSumDistrib _ _ _).symm.sumCongr (Equiv.prodSumDistrib _ _ _).symm).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans ((siteParityEquiv L μ).prodCongr (faceSplitEquiv μ))))

/-- Linear constraint solve matrix $\Gamma_{\mathrm{ref}}$ in the coordinates of `eq:classes`. -/
def refinementSolveMatrix (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) :
    Matrix (RefinementDetIdx d L μ) (RefinementAngleIdx d L μ) ℝ :=
  Matrix.of fun j i ↦ match j with
    | Sum.inl p => if i = p then muFaceSign μ p.2 else 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (X, f)) =>
      (if i = (X, ⟨f.1.1.2, f.2.2⟩) then (1 : ℝ) else 0) -
        (if i = (shift X f.1.1.1, ⟨f.1.1.2, f.2.2⟩) then 1 else 0) +
        (if i = (shift X f.1.1.2, ⟨f.1.1.1, f.2.1⟩) then 1 else 0) -
        (if i = (X, ⟨f.1.1.1, f.2.1⟩) then 1 else 0)
@[simp, grind =] theorem refinementSolveMatrix_mulVec_oddPartner {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L)
    (ν : { ν : Fin d // ν ≠ μ }) :
    (refinementSolveMatrix d L μ *ᵥ F) (detOddPartner X ν) = muFaceSign μ ν * F (X, ν) := by
  simp [refinementSolveMatrix, detOddPartner, Matrix.mulVec, dotProduct]
@[simp, grind =] theorem refinementSolveMatrix_mulVec_evenTransverse {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L)
    (f : TransverseFaceIdx d μ) :
    (refinementSolveMatrix d L μ *ᵥ F) (detEvenTransverse X f) = 0 := by
  simp [refinementSolveMatrix, detEvenTransverse, Matrix.mulVec, dotProduct]
@[simp, grind =] theorem refinementSolveMatrix_mulVec_oddTransverse {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L)
    (f : TransverseFaceIdx d μ) :
    (refinementSolveMatrix d L μ *ᵥ F) (detOddTransverse X f) = -transverseCurl L μ F X f := by
  simp only [refinementSolveMatrix, detOddTransverse, Matrix.mulVec, dotProduct, Matrix.of_apply,
    sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transverseCurl]; ring

/-- Affine constraint-solve representation on `RefinementDetIdx d L μ`. -/
theorem u1RefinementCompletion_eq_neg_mulVec_add_coarse {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (Φ : Cochain2 d L) (F : RefinementAngleIdx d L μ → ℝ)
    (j : RefinementDetIdx d L μ) :
    u1RefinementCompletion L μ Φ F (finePlaquetteOfDet L μ j).1 (finePlaquetteOfDet L μ j).2 =
      -(refinementSolveMatrix d L μ *ᵥ F) j +
        u1RefinementCompletion L μ Φ 0 (finePlaquetteOfDet L μ j).1
          (finePlaquetteOfDet L μ j).2 := by
  rcases j with ⟨X, ν, hν⟩ | ⟨X, f, h1, h2⟩ | ⟨X, f, h1, h2⟩
  · change _ = -(refinementSolveMatrix d L μ *ᵥ F) (detOddPartner X ⟨ν, hν⟩) + _
    rw [refinementSolveMatrix_mulVec_oddPartner]; unfold finePlaquetteOfDet muFace muFaceSign
    by_cases h : μ < ν <;> simp [h, hν] <;> ring
  · change _ = -(refinementSolveMatrix d L μ *ᵥ F) (detEvenTransverse X ⟨f, h1, h2⟩) + _
    rw [refinementSolveMatrix_mulVec_evenTransverse]; simp [finePlaquetteOfDet, h1, h2]
  · change _ = -(refinementSolveMatrix d L μ *ᵥ F) (detOddTransverse X ⟨f, h1, h2⟩) + _
    rw [refinementSolveMatrix_mulVec_oddTransverse]
    simp [finePlaquetteOfDet, h1, h2, transverseCurl]; ring

/-- Every entry of `refinementSolveMatrix d L μ` lies in `{-1, 0, 1}`. -/
theorem refinementSolveMatrix_entries_in_pm_one {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (j : RefinementDetIdx d L μ) (i : RefinementAngleIdx d L μ) :
    refinementSolveMatrix d L μ j i = -1 ∨
      refinementSolveMatrix d L μ j i = 0 ∨ refinementSolveMatrix d L μ j i = 1 := by
  rcases j with ⟨X, ν⟩ | ⟨X, f⟩ | ⟨X, f⟩
  · simp only [refinementSolveMatrix, Matrix.of_apply, muFaceSign]; split_ifs <;> simp
  · simp [refinementSolveMatrix]
  · simp only [refinementSolveMatrix, Matrix.of_apply]
    have hd : (⟨f.1.1.2, f.2.2⟩ : { ν : Fin d // ν ≠ μ }) ≠ ⟨f.1.1.1, f.2.1⟩ := fun h ↦
      (ne_of_lt f.1.2) (congrArg Subtype.val h).symm
    by_cases hρ : i.2 = ⟨f.1.1.2, f.2.2⟩
    · have hν : i.2 ≠ ⟨f.1.1.1, f.2.1⟩ := fun h ↦ hd (hρ.symm.trans h)
      simp only [show i ≠ (shift X f.1.1.2, ⟨f.1.1.1, f.2.1⟩) from fun h ↦ hν (congrArg Prod.snd h),
        show i ≠ (X, ⟨f.1.1.1, f.2.1⟩) from fun h ↦ hν (congrArg Prod.snd h), ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [show i ≠ (X, ⟨f.1.1.2, f.2.2⟩) from fun h ↦ hρ (congrArg Prod.snd h),
        show i ≠ (shift X f.1.1.1, ⟨f.1.1.2, f.2.2⟩) from fun h ↦ hρ (congrArg Prod.snd h),
        ↓reduceIte]; split_ifs <;> norm_num

/-- Class 2 row support (`eq:classes`, `tab:verify`): every odd $\mu$-partner has support `1`. -/
@[simp, grind =] theorem solveSupport_refinementSolveMatrix_oddPartner {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (X : TorusSite d L) (ν : { ν : Fin d // ν ≠ μ }) :
    solveSupport (refinementSolveMatrix d L μ) (detOddPartner X ν) = 1 := by
  classical
  have hsign : muFaceSign μ ν ≠ 0 := by unfold muFaceSign; split_ifs <;> norm_num
  have hfilt : (Finset.univ.filter fun i : RefinementAngleIdx d L μ ↦
      refinementSolveMatrix d L μ (detOddPartner X ν) i ≠ 0) = {(X, ν)} := by
    ext i; simp [refinementSolveMatrix, detOddPartner, hsign]
  rw [solveSupport_def, hfilt, Finset.card_singleton]

/-- Class 3 row support (`eq:classes`, `tab:support`): copied even transverse faces have `0`. -/
@[simp, grind =] theorem solveSupport_refinementSolveMatrix_evenTransverse {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (X : TorusSite d L) (f : TransverseFaceIdx d μ) :
    solveSupport (refinementSolveMatrix d L μ) (detEvenTransverse X f) = 0 := by
  rw [solveSupport_eq_zero_iff]; intro i; simp [refinementSolveMatrix, detEvenTransverse]

private def oddTransversePts {d : ℕ} {L : Fin d → ℕ} {μ : Fin d} (X : TorusSite d L)
    (f : TransverseFaceIdx d μ) : Fin 4 → RefinementAngleIdx d L μ
  | 0 => (X, ⟨f.1.1.2, f.2.2⟩) | 1 => (shift X f.1.1.1, ⟨f.1.1.2, f.2.2⟩)
  | 2 => (shift X f.1.1.2, ⟨f.1.1.1, f.2.1⟩) | 3 => (X, ⟨f.1.1.1, f.2.1⟩)

/-- Class 4 row support upper bound (`eq:classes`, `tab:support`): `solveSupport ≤ 4` always. -/
theorem solveSupport_refinementSolveMatrix_oddTransverse_le {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (X : TorusSite d L) (f : TransverseFaceIdx d μ) :
    solveSupport (refinementSolveMatrix d L μ) (detOddTransverse X f) ≤ 4 := by
  classical
  have hsub : (Finset.univ.filter fun i : RefinementAngleIdx d L μ ↦
      refinementSolveMatrix d L μ (detOddTransverse X f) i ≠ 0) ⊆
      Finset.univ.image (oddTransversePts X f) := by
    intro i hi; have hne := (Finset.mem_filter.mp hi).2; by_contra hnot
    have hn (k : Fin 4) : i ≠ oddTransversePts X f k := fun hk ↦
      hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
    dsimp only [oddTransversePts] at h0 h1 h2 h3
    simp [refinementSolveMatrix, detOddTransverse, h0, h1, h2, h3] at hne
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma shift_ne_self_of_two_le {d : ℕ} {L : Fin d → ℕ} (X : TorusSite d L) {α : Fin d}
    (hL : 2 ≤ L α) : shift X α ≠ X := fun h ↦ by
  have hα := congrFun h α; rw [shift_apply_self] at hα; have : Fact (1 < L α) := ⟨by omega⟩
  exact one_ne_zero (add_left_cancel (a := X α) (hα.trans (add_zero _).symm))

/-- Class 4 exact row support (`eq:classes`, `tab:verify`): `solveSupport = 4` when `2 ≤ L ν, ρ`. -/
theorem solveSupport_refinementSolveMatrix_oddTransverse_eq {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (X : TorusSite d L) (f : TransverseFaceIdx d μ)
    (hν : 2 ≤ L f.1.1.1) (hρ : 2 ≤ L f.1.1.2) :
    solveSupport (refinementSolveMatrix d L μ) (detOddTransverse X f) = 4 := by
  classical
  apply le_antisymm (solveSupport_refinementSolveMatrix_oddTransverse_le L μ X f)
  let pts := oddTransversePts X f
  have hdir : (⟨f.1.1.2, f.2.2⟩ : { ν : Fin d // ν ≠ μ }) ≠ ⟨f.1.1.1, f.2.1⟩ := fun h ↦
    (ne_of_lt f.1.2) (congrArg Subtype.val h).symm
  have hp01 : pts 0 ≠ pts 1 := fun h ↦ shift_ne_self_of_two_le X hν (congrArg Prod.fst h).symm
  have hp23 : pts 2 ≠ pts 3 := fun h ↦ shift_ne_self_of_two_le X hρ (congrArg Prod.fst h)
  have hinj : Function.Injective pts := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    all_goals first | rfl | exact absurd hab hp01 | exact absurd hab.symm hp01 |
      exact absurd hab hp23 | exact absurd hab.symm hp23 |
      exact absurd (congrArg Prod.snd hab) hdir | exact absurd (congrArg Prod.snd hab).symm hdir
  have hsup : Finset.univ.image pts ⊆ Finset.univ.filter fun i : RefinementAngleIdx d L μ ↦
      refinementSolveMatrix d L μ (detOddTransverse X f) i ≠ 0 := by
    refine Finset.image_subset_iff.mpr fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne (a b : Fin 4) (h : a ≠ b) : pts a ≠ pts b := hinj.ne h
    have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide)
    have h03 := hne 0 3 (by decide); have h12 := hne 1 2 (by decide)
    have h13 := hne 1 3 (by decide); have h23 := hne 2 3 (by decide)
    dsimp only [pts, oddTransversePts] at h01 h02 h03 h12 h13 h23
    fin_cases k <;> dsimp only [pts, oddTransversePts] <;>
      simp [refinementSolveMatrix, detOddTransverse, h01, h01.symm, h02, h02.symm, h03, h03.symm,
        h12, h12.symm, h13, h13.symm, h23, h23.symm]
  rw [solveSupport_def]
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsup

/-! ### 5. Exact Extent-Independent Refinement Conditioning $\kappa = 1$ and $\kappa = 2d - 1$ -/

/-- Exact quadratic-form decomposition $2 \|F\|^2 + \|\mathrm{d}_\perp F\|^2$. -/
theorem inner_one_add_refinementSolveMatrix {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (F : EuclideanSpace ℝ (RefinementAngleIdx d L μ)) :
    ⟪F, ((1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
          (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ).toEuclideanLin F⟫_ℝ =
      2 * ‖F‖ ^ 2 +
        ∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F.ofLp X f) ^ 2 := by
  rw [inner_one_add_gram, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h2 : (∑ p : TorusSite d L × { ν : Fin d // ν ≠ μ },
      ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (Sum.inl p)) ^ 2) = ‖F‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun ⟨X, ν⟩ _ ↦ ?_
    change ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (detOddPartner X ν)) ^ 2 = ‖F.ofLp (X, ν)‖ ^ 2
    rw [refinementSolveMatrix_mulVec_oddPartner, mul_pow, muFaceSign_sq, one_mul,
      Real.norm_eq_abs, sq_abs]
  have h3 : (∑ p : TorusSite d L × TransverseFaceIdx d μ,
      ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (Sum.inr (Sum.inl p))) ^ 2) = 0 :=
    Finset.sum_eq_zero fun ⟨X, f⟩ _ ↦ by
      change ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (detEvenTransverse X f)) ^ 2 = 0
      rw [refinementSolveMatrix_mulVec_evenTransverse]; norm_num
  have h4 : (∑ p : TorusSite d L × TransverseFaceIdx d μ,
      ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (Sum.inr (Sum.inr p))) ^ 2) =
      ∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F.ofLp X f) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    change ((refinementSolveMatrix d L μ *ᵥ F.ofLp) (detOddTransverse X f)) ^ 2 = _
    rw [refinementSolveMatrix_mulVec_oddTransverse, neg_sq]
  rw [h2, h3, h4]; ring

/-- In 2D there are no transverse faces, so $\mathbf{I} + \Gamma_{\mathrm{ref}}^\top
\Gamma_{\mathrm{ref}} = 2 \mathbf{I}$. -/
theorem one_add_refinementSolveMatrix_two_eq_two_smul (L : Fin 2 → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin 2) :
    (1 : Matrix (RefinementAngleIdx 2 L μ) (RefinementAngleIdx 2 L μ) ℝ) +
        (refinementSolveMatrix 2 L μ)ᵀ * refinementSolveMatrix 2 L μ =
      (2 : ℝ) • (1 : Matrix (RefinementAngleIdx 2 L μ) (RefinementAngleIdx 2 L μ) ℝ) := by
  have : IsEmpty (TransverseFaceIdx 2 μ) := ⟨fun ⟨⟨⟨α, β⟩, hαβ⟩, hα, hβ⟩ ↦ by
    dsimp only at hαβ hα hβ; fin_cases α <;> fin_cases β <;> fin_cases μ <;> simp_all⟩
  ext p₁ p₂; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, refinementSolveMatrix, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq]
  by_cases hp : p₁ = p₂
  · subst hp; simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply_eq, ← sq, muFaceSign_sq]
    norm_num
  · simp [hp]
private lemma nonempty_refinementAngleIdx {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    (μ : Fin d) : Nonempty (RefinementAngleIdx d L μ) := by
  by_cases h0 : μ.val = 0
  · exact ⟨(0, ⟨⟨1, by omega⟩, fun h ↦ by have hv : 1 = μ.val := congrArg Fin.val h; omega⟩)⟩
  · exact ⟨(0, ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩)⟩

/-- Exact 2D refinement conditioning $\kappa = 1$ (`tab:dimscan`, `tab:verify`). -/
theorem condNum_refinementSolveMatrix_two (L : Fin 2 → ℕ) [∀ α, NeZero (L α)] (μ : Fin 2) :
    let M := (1 : Matrix (RefinementAngleIdx 2 L μ) (RefinementAngleIdx 2 L μ) ℝ) +
      (refinementSolveMatrix 2 L μ)ᵀ * refinementSolveMatrix 2 L μ
    ‖M‖ = 2 ∧ Matrix.minEig M = 2 ∧ Matrix.condNum M = 1 := by
  have : Nonempty (RefinementAngleIdx 2 L μ) := nonempty_refinementAngleIdx le_rfl L μ
  dsimp only; rw [one_add_refinementSolveMatrix_two_eq_two_smul L μ]
  have hnorm1 : ‖(1 : Matrix (RefinementAngleIdx 2 L μ) (RefinementAngleIdx 2 L μ) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp
  exact ⟨by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, mul_one],
    by rw [Matrix.minEig_smul_of_nonneg (by norm_num), Matrix.minEig_one, mul_one],
    by rw [Matrix.condNum_smul_pos (by norm_num), Matrix.condNum_one]⟩

/-- Exact minimum eigenvalue `Matrix.minEig = 2` for every $d \ge 2$ and every extent `L`. -/
theorem minEig_refinementSolveMatrix {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) :
    Matrix.minEig ((1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
      (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ) = 2 := by
  have : Nonempty (RefinementAngleIdx d L μ) := nonempty_refinementAngleIdx hd L μ
  obtain ⟨⟨_, ν₀⟩⟩ := ‹Nonempty (RefinementAngleIdx d L μ)›
  have hM := isHermitian_one_add_gram (refinementSolveMatrix d L μ)
  apply le_antisymm
  · let v : EuclideanSpace ℝ (RefinementAngleIdx d L μ) :=
      WithLp.toLp 2 (fun p ↦ if p.2 = ν₀ then (1 : ℝ) else 0)
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hv0 : v.ofLp (0, ν₀) = 0 := congrFun (congrArg WithLp.ofLp h0) (0, ν₀); simp [v] at hv0
    refine minEig_le_of_inner_le hM hv_ne ?_
    rw [inner_one_add_refinementSolveMatrix]; simp [transverseCurl, v]
  · refine le_minEig_of_forall_inner hM fun F ↦ ?_
    rw [inner_one_add_refinementSolveMatrix]
    linarith [show 0 ≤ ∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ,
        (transverseCurl L μ F.ofLp X f) ^ 2 from
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

/-- Transverse backward divergence $(\delta_\perp F)(X) = \sum_{\nu \neq \mu}
(F_\nu(X) - F_\nu(X - \hat\nu))$. -/
def transverseDiv {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L) : ℝ :=
  ∑ ν : { ν : Fin d // ν ≠ μ }, (F (X, ν) - F (shiftInv X ν.1, ν))
private def transversePairEquiv {d : ℕ} (μ : Fin d) :
    TransverseFaceIdx d μ ⊕ TransverseFaceIdx d μ ≃
      { p : { ν : Fin d // ν ≠ μ } × { ν : Fin d // ν ≠ μ } // p.1 ≠ p.2 } where
  toFun
    | Sum.inl f =>
      ⟨(⟨f.1.1.1, f.2.1⟩, ⟨f.1.1.2, f.2.2⟩), fun h ↦ (ne_of_lt f.1.2) (congrArg Subtype.val h)⟩
    | Sum.inr f =>
      ⟨(⟨f.1.1.2, f.2.2⟩, ⟨f.1.1.1, f.2.1⟩),
        fun h ↦ (ne_of_lt f.1.2) (congrArg Subtype.val h).symm⟩
  invFun := fun ⟨(ν, ρ), hne⟩ ↦
    if hlt : ν.1 < ρ.1 then Sum.inl ⟨⟨(ν.1, ρ.1), hlt⟩, ν.2, ρ.2⟩
    else Sum.inr ⟨⟨(ρ.1, ν.1), lt_of_le_of_ne (not_lt.mp hlt)
      (fun h ↦ hne (Subtype.ext h.symm))⟩, ρ.2, ν.2⟩
  left_inv
    | Sum.inl ⟨⟨⟨_, _⟩, hνρ⟩, _, _⟩ => by simp [hνρ]
    | Sum.inr ⟨⟨⟨_, _⟩, hνρ⟩, _, _⟩ => by simp [not_lt_of_gt hνρ]
  right_inv := fun ⟨(ν, ρ), _⟩ ↦ by by_cases hlt : ν.1 < ρ.1 <;> simp [hlt]
private lemma two_mul_sum_transverseCurl_sq {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (F : RefinementAngleIdx d L μ → ℝ) (X : TorusSite d L) :
    2 * (∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F X f) ^ 2) =
      ∑ ν : { ν : Fin d // ν ≠ μ }, ∑ ρ : { ν : Fin d // ν ≠ μ },
        ((F (shift X ν.1, ρ) - F (X, ρ)) - (F (shift X ρ.1, ν) - F (X, ν))) ^ 2 := by
  let T := { ν : Fin d // ν ≠ μ }
  let g : T × T → ℝ := fun p ↦
    ((F (shift X p.1.1, p.2) - F (X, p.2)) - (F (shift X p.2.1, p.1) - F (X, p.1))) ^ 2
  change 2 * (∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F X f) ^ 2) =
    ∑ ν : T, ∑ ρ : T, g (ν, ρ)
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : T × T ↦ ¬ p.1 ≠ p.2), g p) = 0 :=
    Finset.sum_eq_zero fun ⟨ν, ρ⟩ hp ↦ by
      have heq : ν = ρ := not_not.mp (Finset.mem_filter.mp hp).2; subst heq; simp [g]
  have hinl : (∑ f : TransverseFaceIdx d μ, g ((transversePairEquiv μ) (Sum.inl f)).1) =
      ∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F X f) ^ 2 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [transversePairEquiv, g, transverseCurl]
  have hinr : (∑ f : TransverseFaceIdx d μ, g ((transversePairEquiv μ) (Sum.inr f)).1) =
      ∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F X f) ^ 2 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [transversePairEquiv, g, transverseCurl]; ring
  rw [(Fintype.sum_prod_type (f := g)).symm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : T × T ↦ p.1 ≠ p.2), hdiag,
    add_zero, Finset.sum_subtype (Finset.univ.filter fun p : T × T ↦ p.1 ≠ p.2)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) g,
    ← (transversePairEquiv μ).sum_comp, Fintype.sum_sum_type, hinl, hinr, two_mul]
private lemma sum_torusSite_fwdDiff_cross {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (F : RefinementAngleIdx d L μ → ℝ) (ν ρ : { ν : Fin d // ν ≠ μ }) :
    (∑ X : TorusSite d L,
        (F (shift X ν.1, ρ) - F (X, ρ)) * (F (shift X ρ.1, ν) - F (X, ν))) =
      ∑ Y : TorusSite d L,
        (F (Y, ν) - F (shiftInv Y ν.1, ν)) * (F (Y, ρ) - F (shiftInv Y ρ.1, ρ)) := by
  have hsh (α : Fin d) (f : TorusSite d L → ℝ) :
      (∑ Y : TorusSite d L, f Y) = ∑ X : TorusSite d L, f (shift X α) := by
    simpa only [shiftEquiv_apply] using (Equiv.sum_comp (shiftEquiv d L α) f).symm
  have h1 : (∑ Y : TorusSite d L, F (shiftInv Y ν.1, ν) * F (Y, ρ)) =
      ∑ X : TorusSite d L, F (X, ν) * F (shift X ν.1, ρ) := by
    simpa only [shiftInv_shift] using hsh ν.1 fun Y ↦ F (shiftInv Y ν.1, ν) * F (Y, ρ)
  have h2 : (∑ Y : TorusSite d L, F (Y, ν) * F (shiftInv Y ρ.1, ρ)) =
      ∑ X : TorusSite d L, F (shift X ρ.1, ν) * F (X, ρ) := by
    simpa only [shiftInv_shift] using hsh ρ.1 fun Y ↦ F (Y, ν) * F (shiftInv Y ρ.1, ρ)
  have h3 : (∑ Y : TorusSite d L, F (shiftInv Y ν.1, ν) * F (shiftInv Y ρ.1, ρ)) =
      ∑ X : TorusSite d L, F (shift X ρ.1, ν) * F (shift X ν.1, ρ) := by
    rw [hsh ρ.1, hsh ν.1]; refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [shiftInv_shift]; conv_lhs => arg 1; arg 1; arg 1; rw [shift_comm X ν.1 ρ.1]
    rw [shiftInv_shift]
  have hexpL (X : TorusSite d L) : (F (shift X ν.1, ρ) - F (X, ρ)) *
      (F (shift X ρ.1, ν) - F (X, ν)) = F (shift X ρ.1, ν) * F (shift X ν.1, ρ) -
        F (X, ν) * F (shift X ν.1, ρ) - F (shift X ρ.1, ν) * F (X, ρ) + F (X, ν) * F (X, ρ) := by
    ring
  have hexpR (Y : TorusSite d L) : (F (Y, ν) - F (shiftInv Y ν.1, ν)) *
      (F (Y, ρ) - F (shiftInv Y ρ.1, ρ)) = F (Y, ν) * F (Y, ρ) - F (shiftInv Y ν.1, ν) * F (Y, ρ) -
        F (Y, ν) * F (shiftInv Y ρ.1, ρ) + F (shiftInv Y ν.1, ν) * F (shiftInv Y ρ.1, ρ) := by ring
  simp_rw [hexpL, hexpR, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]; ring

/-- Discrete Weitzenböck / integration-by-parts identity on `TorusSite d L`. -/
theorem transverseCurl_weitzenbock {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (F : RefinementAngleIdx d L μ → ℝ) :
    (∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ, (transverseCurl L μ F X f) ^ 2) +
        (∑ X : TorusSite d L, (transverseDiv L μ F X) ^ 2) =
      ∑ X : TorusSite d L, ∑ ν : { ν : Fin d // ν ≠ μ }, ∑ ρ : { ν : Fin d // ν ≠ μ },
        (F (shift X ν.1, ρ) - F (X, ρ)) ^ 2 := by
  let T := { ν : Fin d // ν ≠ μ }
  suffices h2 : 2 * ((∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ,
        (transverseCurl L μ F X f) ^ 2) + (∑ X : TorusSite d L, (transverseDiv L μ F X) ^ 2)) =
      2 * (∑ X : TorusSite d L, ∑ ν : T, ∑ ρ : T, (F (shift X ν.1, ρ) - F (X, ρ)) ^ 2) by linarith
  have hcurl : 2 * (∑ X : TorusSite d L, ∑ f : TransverseFaceIdx d μ,
      (transverseCurl L μ F X f) ^ 2) = ∑ X : TorusSite d L, ∑ ν : T, ∑ ρ : T,
        ((F (shift X ν.1, ρ) - F (X, ρ)) - (F (shift X ρ.1, ν) - F (X, ν))) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun X _ ↦ two_mul_sum_transverseCurl_sq L μ F X
  have hsq (X : TorusSite d L) : (∑ ν : T, ∑ ρ : T,
      ((F (shift X ν.1, ρ) - F (X, ρ)) - (F (shift X ρ.1, ν) - F (X, ν))) ^ 2) =
      2 * (∑ ν : T, ∑ ρ : T, (F (shift X ν.1, ρ) - F (X, ρ)) ^ 2) -
        2 * (∑ ν : T, ∑ ρ : T,
          (F (shift X ν.1, ρ) - F (X, ρ)) * (F (shift X ρ.1, ν) - F (X, ν))) := by
    let dF (ν ρ : T) : ℝ := F (shift X ν.1, ρ) - F (X, ρ)
    change (∑ ν : T, ∑ ρ : T, (dF ν ρ - dF ρ ν) ^ 2) =
      2 * (∑ ν : T, ∑ ρ : T, dF ν ρ ^ 2) - 2 * (∑ ν : T, ∑ ρ : T, dF ν ρ * dF ρ ν)
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ ν : T, ∑ ρ : T, dF ρ ν ^ 2) = ∑ ν : T, ∑ ρ : T, dF ν ρ ^ 2 from Finset.sum_comm]
    ring
  have hcross : (∑ X : TorusSite d L, ∑ ν : T, ∑ ρ : T,
      (F (shift X ν.1, ρ) - F (X, ρ)) * (F (shift X ρ.1, ν) - F (X, ν))) =
      ∑ X : TorusSite d L, (transverseDiv L μ F X) ^ 2 := by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext ν; rw [Finset.sum_comm]
    simp_rw [sum_torusSite_fwdDiff_cross L μ F]
    conv_lhs => arg 2; ext ν; rw [← Finset.sum_comm]
    rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [transverseDiv, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ (Finset.mul_sum _ _ _).symm
  rw [mul_add, hcurl]; simp_rw [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hcross]; ring
private lemma sum_fwdDiff_sq_le_four_mul {d : ℕ} (hd : 1 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (F : EuclideanSpace ℝ (RefinementAngleIdx d L μ)) :
    (∑ X : TorusSite d L, ∑ ν : { ν : Fin d // ν ≠ μ }, ∑ ρ : { ν : Fin d // ν ≠ μ },
      (F.ofLp (shift X ν.1, ρ) - F.ofLp (X, ρ)) ^ 2) ≤ 4 * ((d : ℝ) - 1) * ‖F‖ ^ 2 := by
  let T := { ν : Fin d // ν ≠ μ }
  have hcard : (Fintype.card T : ℝ) = (d : ℝ) - 1 := by
    rw [show Fintype.card T = d - 1 by simp [T, Fintype.card_subtype_compl],
      Nat.cast_sub hd, Nat.cast_one]
  have hdir (ν : T) : (∑ X : TorusSite d L, ∑ ρ : T,
      (F.ofLp (shift X ν.1, ρ) - F.ofLp (X, ρ)) ^ 2) ≤ 4 * ‖F‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hρ (ρ : T) : (∑ X : TorusSite d L, (F.ofLp (shift X ν.1, ρ) - F.ofLp (X, ρ)) ^ 2) ≤
        4 * ∑ X : TorusSite d L, (F.ofLp (X, ρ)) ^ 2 := by
      have hsh : (∑ X : TorusSite d L, (F.ofLp (shift X ν.1, ρ)) ^ 2) =
          ∑ X : TorusSite d L, (F.ofLp (X, ρ)) ^ 2 := by
        simpa only [shiftEquiv_apply] using
          Equiv.sum_comp (shiftEquiv d L ν.1) (fun Z ↦ (F.ofLp (Z, ρ)) ^ 2)
      refine (Finset.sum_le_sum fun X _ ↦ show _ ≤ 2 * (F.ofLp (shift X ν.1, ρ)) ^ 2 +
          2 * (F.ofLp (X, ρ)) ^ 2 by nlinarith [sq_nonneg (F.ofLp (shift X ν.1, ρ) +
            F.ofLp (X, ρ))]).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsh]; ring
    have hnorm : (∑ ρ : T, ∑ X : TorusSite d L, (F.ofLp (X, ρ)) ^ 2) = ‖F‖ ^ 2 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type
        (f := fun p : RefinementAngleIdx d L μ ↦ (F.ofLp p) ^ 2), sum_sq_ofLp_eq_norm_sq]
    exact (Finset.sum_le_sum fun ρ _ ↦ hρ ρ).trans (by rw [← Finset.mul_sum, hnorm])
  rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun ν _ ↦ hdir ν).trans
    (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring))

/-- Universal spectral-norm upper bound `‖1 + Γ_refᵀ * Γ_ref‖ ≤ 4d - 2` for every $d \ge 1$. -/
theorem norm_refinementSolveMatrix_le {d : ℕ} (hd : 1 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) :
    ‖(1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
      (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ‖ ≤ 4 * (d : ℝ) - 2 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  refine l2_opNorm_le_of_forall_inner_le (posSemidef_one_add_gram _) (by linarith) fun F ↦ ?_
  rw [inner_one_add_refinementSolveMatrix]
  linarith [show 0 ≤ ∑ X : TorusSite d L, (transverseDiv L μ F.ofLp X) ^ 2 from
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    transverseCurl_weitzenbock L μ F.ofLp, sum_fwdDiff_sq_le_four_mul hd L μ F]

/-- Universal extent-independent refinement condition-number upper bound `≤ 2d - 1` ($d \ge 2$). -/
theorem condNum_refinementSolveMatrix_le {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) :
    Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
      (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ) ≤ 2 * (d : ℝ) - 1 := by
  rw [Matrix.condNum_def, minEig_refinementSolveMatrix hd L μ]
  linarith [norm_refinementSolveMatrix_le (by omega) L μ]

private def checkerboardSign {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) (X : TorusSite d L) : ℝ :=
  ∏ α ∈ Finset.univ.erase μ, (-1 : ℝ) ^ ZMod.val (X α)
private lemma checkerboardSign_shift {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)] {μ : Fin d}
    (heven : ∀ α : Fin d, α ≠ μ → Even (L α)) (X : TorusSite d L) (ν : { ν : Fin d // ν ≠ μ }) :
    checkerboardSign L μ (shift X ν.1) = -checkerboardSign L μ X := by
  have hmem : ν.1 ∈ Finset.univ.erase μ := Finset.mem_erase.mpr ⟨ν.2, Finset.mem_univ _⟩
  rw [checkerboardSign, checkerboardSign, ← Finset.mul_prod_erase (Finset.univ.erase μ) _ hmem,
    ← Finset.mul_prod_erase (Finset.univ.erase μ) _ hmem,
    Finset.prod_congr rfl fun α hα ↦ by rw [shift_apply_of_ne X (Finset.ne_of_mem_erase hα)]]
  have hflip : (-1 : ℝ) ^ ZMod.val (shift X ν.1 ν.1) = -((-1 : ℝ) ^ ZMod.val (X ν.1)) := by
    rw [shift_apply_self]
    by_cases hlt : ZMod.val (X ν.1) + 1 < L ν.1
    · have hv : ZMod.val (X ν.1 + 1) = ZMod.val (X ν.1) + 1 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (X ν.1), ← Nat.cast_one, ← Nat.cast_add]
        exact ZMod.val_natCast_of_lt hlt
      rw [hv, pow_succ]; ring
    · have heq : ZMod.val (X ν.1) + 1 = L ν.1 := by have := ZMod.val_lt (X ν.1); omega
      have hzero : X ν.1 + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (X ν.1), ← Nat.cast_one, ← Nat.cast_add, heq,
          ZMod.natCast_self]
      obtain ⟨m, hm⟩ := heven ν.1 ν.2
      have hm1 : 1 ≤ m := by have := NeZero.pos (L ν.1); omega
      rw [hzero, ZMod.val_zero, pow_zero, show ZMod.val (X ν.1) = 2 * (m - 1) + 1 by omega,
        pow_add, pow_mul]; norm_num
  rw [hflip, neg_mul]

/-- Exact spectral norm `‖1 + Γ_refᵀ * Γ_ref‖ = 4d - 2` for $d \ge 3$ and even transverse `L`. -/
theorem norm_refinementSolveMatrix_eq {d : ℕ} (hd : 3 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (heven : ∀ α : Fin d, α ≠ μ → Even (L α)) :
    ‖(1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
      (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ‖ = 4 * (d : ℝ) - 2 := by
  apply le_antisymm (norm_refinementSolveMatrix_le (by omega) L μ)
  let T := { ν : Fin d // ν ≠ μ }
  have hcardT : Fintype.card T = d - 1 := by simp [T, Fintype.card_subtype_compl]
  obtain ⟨ν₁, ν₂, hν12⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card T by omega)
  let pol : T → ℝ := fun ρ ↦ if ρ = ν₁ then 1 else if ρ = ν₂ then -1 else 0
  let v : EuclideanSpace ℝ (RefinementAngleIdx d L μ) :=
    WithLp.toLp 2 (fun p ↦ checkerboardSign L μ p.1 * pol p.2)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hv0 : v.ofLp (0, ν₁) = 0 := congrFun (congrArg WithLp.ofLp h0) (0, ν₁)
    simp [v, pol, checkerboardSign] at hv0
  have hpol_sum : (∑ ρ : T, pol ρ) = 0 := by
    have hmem2 : ν₂ ∈ Finset.univ.erase ν₁ := Finset.mem_erase.mpr ⟨hν12.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ pol (Finset.mem_univ ν₁),
      ← Finset.add_sum_erase (Finset.univ.erase ν₁) pol hmem2,
      Finset.sum_eq_zero fun ρ hρ ↦ by
        simp [pol, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hρ), Finset.ne_of_mem_erase hρ]]
    simp only [pol, ↓reduceIte, hν12.symm]; ring
  have hdiv0 (X : TorusSite d L) : transverseDiv L μ v.ofLp X = 0 := by
    rw [transverseDiv]
    have hterm (ν : T) :
        v.ofLp (X, ν) - v.ofLp (shiftInv X ν.1, ν) = (2 * checkerboardSign L μ X) * pol ν := by
      have h := checkerboardSign_shift heven (shiftInv X ν.1) ν; rw [shift_shiftInv] at h
      have hinv : checkerboardSign L μ (shiftInv X ν.1) = -checkerboardSign L μ X := by linarith
      change checkerboardSign L μ X * pol ν - checkerboardSign L μ (shiftInv X ν.1) * pol ν = _
      rw [hinv]; ring
    simp_rw [hterm]; rw [← Finset.mul_sum, hpol_sum, mul_zero]
  have hfwd : (∑ X : TorusSite d L, ∑ ν : T, ∑ ρ : T,
      (v.ofLp (shift X ν.1, ρ) - v.ofLp (X, ρ)) ^ 2) = 4 * ((d : ℝ) - 1) * ‖v‖ ^ 2 := by
    have hpt (X : TorusSite d L) (ν ρ : T) :
        (v.ofLp (shift X ν.1, ρ) - v.ofLp (X, ρ)) ^ 2 = 4 * (v.ofLp (X, ρ)) ^ 2 := by
      change (checkerboardSign L μ (shift X ν.1) * pol ρ -
        checkerboardSign L μ X * pol ρ) ^ 2 = 4 * (checkerboardSign L μ X * pol ρ) ^ 2
      rw [checkerboardSign_shift heven X ν]; ring
    have hnorm : (∑ X : TorusSite d L, ∑ ρ : T, (v.ofLp (X, ρ)) ^ 2) = ‖v‖ ^ 2 := by
      rw [← Fintype.sum_prod_type (f := fun p : RefinementAngleIdx d L μ ↦ (v.ofLp p) ^ 2),
        sum_sq_ofLp_eq_norm_sq]
    simp_rw [hpt, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
    rw [hnorm, hcardT, Nat.cast_sub (by omega), Nat.cast_one]
  refine le_l2_opNorm_of_inner_ge (posSemidef_one_add_gram _) hv_ne ?_
  have hw := transverseCurl_weitzenbock L μ v.ofLp
  simp only [hdiv0, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero] at hw
  rw [inner_one_add_refinementSolveMatrix, hw, hfwd]; linarith

/-- Exact extent-independent refinement condition number $\kappa = 2d - 1$ (`tab:conditioning`,
`tab:dimscan`, `tab:verify`) for $d \ge 3$ and even transverse extents, including `SU(N)`. -/
theorem condNum_refinementSolveMatrix_eq {d : ℕ} (hd : 3 ≤ d) (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (heven : ∀ α : Fin d, α ≠ μ → Even (L α)) (g : ℕ) [NeZero g] :
    Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ) (RefinementAngleIdx d L μ) ℝ) +
        (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ) = 2 * (d : ℝ) - 1 ∧
    Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ × Fin g) _ ℝ) +
        (lieTensoredMatrix (refinementSolveMatrix d L μ) g)ᵀ *
          lieTensoredMatrix (refinementSolveMatrix d L μ) g) = 2 * (d : ℝ) - 1 := by
  have : Nonempty (RefinementAngleIdx d L μ) := nonempty_refinementAngleIdx (by omega) L μ
  have h1 : Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ) _ ℝ) +
      (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ) = 2 * (d : ℝ) - 1 := by
    rw [Matrix.condNum_def, norm_refinementSolveMatrix_eq hd L μ heven,
      minEig_refinementSolveMatrix (by omega) L μ]; ring
  exact ⟨h1, (condNum_one_add_lieTensoredMatrix (refinementSolveMatrix d L μ) g).trans h1⟩

/-- Concrete dimension-scan and 4D chain benchmarks (`tab:support`, `tab:dimscan`, `tab:verify`). -/
theorem condNum_refinement_benchmarks :
    let κ (d : ℕ) (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d) : ℝ :=
      Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ) _ ℝ) +
        (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ)
    (∀ (L : Fin 2 → ℕ) [∀ α, NeZero (L α)] (μ : Fin 2), κ 2 L μ = 1) ∧
    (∀ (L : Fin 3 → ℕ) [∀ α, NeZero (L α)] (_ : ∀ α, Even (L α)) (μ : Fin 3), κ 3 L μ = 5) ∧
    (∀ (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] (_ : ∀ α, Even (L α)) (μ : Fin 4), κ 4 L μ = 7) ∧
    (∀ (L : Fin 5 → ℕ) [∀ α, NeZero (L α)] (_ : ∀ α, Even (L α)) (μ : Fin 5), κ 5 L μ = 9) ∧
    (let L₀ : Fin 4 → ℕ := fun _ ↦ 2
     let L₁ := doubleExtent L₀ 0; let L₂ := doubleExtent L₁ 1; let L₃ := doubleExtent L₂ 2
     κ 4 L₀ 0 = 7 ∧ κ 4 L₁ 1 = 7 ∧ κ 4 L₂ 2 = 7 ∧ κ 4 L₃ 3 = 7) := by
  dsimp only
  have hk {d : ℕ} (hd : 3 ≤ d) {L : Fin d → ℕ} [∀ α, NeZero (L α)] (hL : ∀ α, Even (L α))
      (μ : Fin d) : Matrix.condNum ((1 : Matrix (RefinementAngleIdx d L μ) _ ℝ) +
        (refinementSolveMatrix d L μ)ᵀ * refinementSolveMatrix d L μ) = 2 * (d : ℝ) - 1 :=
    (condNum_refinementSolveMatrix_eq hd L μ (fun α _ ↦ hL α) 1).1
  have hev {L : Fin 4 → ℕ} (hL : ∀ α, Even (L α)) (μ α : Fin 4) : Even (doubleExtent L μ α) := by
    rcases eq_or_ne α μ with rfl | hα
    · rw [doubleExtent_self]; exact ⟨L α, by ring⟩
    · rw [doubleExtent_of_ne L hα]; exact hL α
  have h0 : ∀ α : Fin 4, Even ((fun _ : Fin 4 ↦ 2) α) := fun _ ↦ ⟨1, rfl⟩
  have h1 := hev h0 0; have h2 := hev h1 1; have h3 := hev h2 2
  exact ⟨fun L _ μ ↦ (condNum_refinementSolveMatrix_two L μ).2.2,
    fun L _ hL μ ↦ by rw [hk (by decide) hL μ]; norm_num,
    fun L _ hL μ ↦ by rw [hk (by decide) hL μ]; norm_num,
    fun L _ hL μ ↦ by rw [hk (by decide) hL μ]; norm_num,
    by rw [hk (by decide) h0 0]; norm_num, by rw [hk (by decide) h1 1]; norm_num,
    by rw [hk (by decide) h2 2]; norm_num, by rw [hk (by decide) h3 3]; norm_num⟩

/-! ### 6. Unimodular Torus Coordinate Change Preserves Haar Measure -/

private noncomputable def torusLinearContinuousEquiv (T : ℝ) {F : Type*} [Fintype F]
    [DecidableEq F] (U : Matrix F F ℤ) (hU : IsUnit U.det) :
    (F → AddCircle T) ≃ₜ+ (F → AddCircle T) where
  toFun := U.smulVecHom (AddCircle T)
  invFun := (U⁻¹).smulVecHom (AddCircle T)
  left_inv x := by
    simpa [Matrix.nonsing_inv_mul U hU] using
      DFunLike.congr_fun (Matrix.smulVecHom_mul U (AddCircle T) U⁻¹).symm x
  right_inv x := by
    simpa [Matrix.mul_nonsing_inv U hU] using
      DFunLike.congr_fun (Matrix.smulVecHom_mul U⁻¹ (AddCircle T) U).symm x
  map_add' := (U.smulVecHom (AddCircle T)).map_add
  continuous_toFun := (U.smulVecHom (AddCircle T)).continuous
  continuous_invFun := ((U⁻¹).smulVecHom (AddCircle T)).continuous

/-- Additive automorphism on `F → AddCircle (2 * Real.pi)` induced by unimodular `U`. -/
noncomputable def torusLinearEquiv {F : Type*} [Fintype F] [DecidableEq F]
    (U : Matrix F F ℤ) (hU : IsUnit U.det) :
    (F → AddCircle (2 * Real.pi)) ≃+ (F → AddCircle (2 * Real.pi)) :=
  (torusLinearContinuousEquiv (2 * Real.pi) U hU).toAddEquiv
@[simp, grind =] theorem torusLinearEquiv_apply {F : Type*} [Fintype F] [DecidableEq F]
    (U : Matrix F F ℤ) (hU : IsUnit U.det) (x : F → AddCircle (2 * Real.pi)) (i : F) :
    torusLinearEquiv U hU x i = ∑ j : F, U i j • x j :=
  Matrix.smulVecHom_apply U (AddCircle (2 * Real.pi)) x i
@[simp, grind =] theorem torusLinearEquiv_symm_apply {F : Type*} [Fintype F] [DecidableEq F]
    (U : Matrix F F ℤ) (hU : IsUnit U.det) (y : F → AddCircle (2 * Real.pi)) (i : F) :
    (torusLinearEquiv U hU).symm y i = ∑ j : F, (U⁻¹) i j • y j :=
  Matrix.smulVecHom_apply U⁻¹ (AddCircle (2 * Real.pi)) y i
private lemma measurePreserving_continuousAddEquiv_addHaar {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [IsFiniteMeasure μ]
    (e : G ≃ₜ+ G) : MeasurePreserving e μ μ := by
  have hmeas : Measurable e := e.continuous.measurable
  have hinv : (Measure.map e μ).IsAddLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (measurable_const_add g) hmeas,
      show (g + ·) ∘ (e : G → G) = (e : G → G) ∘ (e.symm g + ·) by ext x; simp [map_add],
      ← Measure.map_map hmeas (measurable_const_add (e.symm g)), map_add_left_eq_self]⟩
  exact ⟨hmeas, Measure.isAddLeftInvariant_eq_of_measure_univ_eq (Measure.map e μ) μ
    (by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ])⟩

/-- Unimodular integer coordinate changes (`IsUnit U.det`) on `F → AddCircle (2 * Real.pi)`
preserve the product normalized Haar probability measure (`tab:support`, `app:verify`). -/
theorem measurePreserving_torusLinearEquiv {F : Type*} [Fintype F] [DecidableEq F]
    (U : Matrix F F ℤ) (hU : IsUnit U.det) :
    MeasurePreserving (torusLinearEquiv U hU)
      (Measure.pi fun _ : F ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
      (Measure.pi fun _ : F ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact measurePreserving_continuousAddEquiv_addHaar _
    (torusLinearContinuousEquiv (2 * Real.pi) U hU)

end Papers.arxiv_2609_35722
