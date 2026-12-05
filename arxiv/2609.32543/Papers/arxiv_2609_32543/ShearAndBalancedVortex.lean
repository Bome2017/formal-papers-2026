module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_32543.InvariantFramework

import PaperLib.Analysis.Matrix.RealSchur
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shear-Dominated Nilpotents, Rank Classification, and the Balanced-Vortex Exception

This module formalizes under standard Lean axioms the classification of shear-dominated velocity
gradients, the rank and spectral-geometric characterization of nonzero nilpotents and plane shear
layers, and the equilateral balanced-vortex exception from `arXiv:2609.32543v1`.

Using weak real Schur block reduction, we show that every `3 × 3` real velocity-gradient tensor `A`
lies within Frobenius distance at most `\sqrt{1 - f} \, a` of a real trace-free nilpotent, and
strictly closer whenever `A` has a non-real eigenvalue pair. Any nonzero real `3 × 3` nilpotent has
rank `1` or `2`: rank one is an orthogonal plane shear layer `g \, \boldsymbol{t} \otimes
\boldsymbol{n}`, and rank two is a sum of two orthogonal plane shear layers.

We introduce `leadingSingularValue`, `rankOneDefect`, and `equalRankTwoShear`, proving
`0 ≤ rankOneDefect A`, `rankOneDefect A = 0` iff `A.rank = 1` for `A ≠ 0`, `rankOneDefect A ≤ 1/2`
for nonzero singular tensors, `rankOneDefect (equalRankTwoShear g) = 1/2`, and
`r_1 / (1 - r_1) = (\varepsilon / g)^2`. For a plane shear layer, we compute the sorted strain
eigenvalues `(g/2, 0, -g/2)`, vorticity magnitude `|g|`, vorticity alignment with the intermediate
strain axis, and purely tangential `viscousLayerStress`.

Finally, we characterize exact cancellation (`IsSilent` and `cancellationDefect = 0`) for
trace-free tensors by `equilateralMultiset`, prove `|\hat{r}| ≤ 3^{-3/2}`, construct
`balancedVortexWithShear` and `criticallyStrainedVortex`, and establish
`1 - f = 3 |\hat{r}|^{2/3} = 3 \cdot 2^{-2/3} m`.

## Main declarations

- `Papers.arxiv_2609_32543.exists_real_pureShear_dist_sq_le`,
  `Papers.arxiv_2609_32543.exists_real_pureShear_dist_le_sqrt_one_sub_shearFraction`,
  `Papers.arxiv_2609_32543.exists_real_pureShear_dist_lt_of_complex_pair`.
- `Papers.arxiv_2609_32543.rank_eq_one_or_two_of_isPureShear`,
  `Papers.arxiv_2609_32543.gradMag_planeShearLayer_of_nonneg`,
  `Papers.arxiv_2609_32543.isPureShear_and_rank_eq_one_iff`,
  `Papers.arxiv_2609_32543.exists_sum_two_planeShearLayers_of_isPureShear_rank_two`.
- `Papers.arxiv_2609_32543.leadingSingularValue`, `Papers.arxiv_2609_32543.rankOneDefect`,
  `Papers.arxiv_2609_32543.gradMagSq_eq_sum_singularValues_sq`,
  `Papers.arxiv_2609_32543.rankOneDefect_nonneg`,
  `Papers.arxiv_2609_32543.rankOneDefect_eq_zero_iff_rank_eq_one`,
  `Papers.arxiv_2609_32543.rankOneDefect_planeShearLayer`,
  `Papers.arxiv_2609_32543.rankOneDefect_le_half_of_det_eq_zero`,
  `Papers.arxiv_2609_32543.equalRankTwoShear`,
  `Papers.arxiv_2609_32543.isPureShear_equalRankTwoShear`,
  `Papers.arxiv_2609_32543.rank_equalRankTwoShear`,
  `Papers.arxiv_2609_32543.rankOneDefect_equalRankTwoShear`,
  `Papers.arxiv_2609_32543.rankOneDefect_div_one_sub_eq_sq`.
- `Papers.arxiv_2609_32543.isHermitian_strainTensor`,
  `Papers.arxiv_2609_32543.eigenvalues₀_strainTensor_planeShearLayer_zero`,
  `Papers.arxiv_2609_32543.eigenvalues₀_strainTensor_planeShearLayer_one`,
  `Papers.arxiv_2609_32543.eigenvalues₀_strainTensor_planeShearLayer_two`,
  `Papers.arxiv_2609_32543.norm_vorticityVec_planeShearLayer`,
  `Papers.arxiv_2609_32543.strainTensor_planeShearLayer_vorticityVec_eq_zero`,
  `Papers.arxiv_2609_32543.viscousLayerStress`,
  `Papers.arxiv_2609_32543.viscousLayerStress_planeShearLayer`,
  `Papers.arxiv_2609_32543.inner_viscousLayerStress_planeShearLayer_self`.
- `Papers.arxiv_2609_32543.isSilent_iff_equilateralMultiset`,
  `Papers.arxiv_2609_32543.isSilent_iff_equilateralMultiset_complex`,
  `Papers.arxiv_2609_32543.cancellationDefect_eq_zero_iff_equilateralMultiset`,
  `Papers.arxiv_2609_32543.abs_normThirdInvariant_le_three_rpow_neg_three_halves`,
  `Papers.arxiv_2609_32543.balancedVortexWithShear`,
  `Papers.arxiv_2609_32543.criticallyStrainedVortex`,
  `Papers.arxiv_2609_32543.criticallyStrainedVortex_invariantMetric_and_shear`,
  `Papers.arxiv_2609_32543.one_sub_shearFraction_eq_three_mul_abs_normThirdInvariant_rpow`,
  `Papers.arxiv_2609_32543.one_sub_shearFraction_eq_balanced_vortex_line`.

## Source correspondence

- `arXiv:2609.32543v1`, : standardized real Schur distance bound to the nearest
  real trace-free nilpotent, strict improvement for complex eigenvalue pairs, rank `1` / `2`
  classification of nonzero nilpotents, plane shear layer characterizations, singular-value defect
  `r_1`, strain eigenvalues `(g/2, 0, -g/2)`, vorticity alignment, and tangential viscous stress.
- `arXiv:2609.32543v1`, : singular-value residual ratio identity
  `r_1 / (1 - r_1) = (\varepsilon / g)^2`.
- `arXiv:2609.32543v1`,  and : equilateral spectrum
  characterization of silence, `|\hat{r}| ≤ 3^{-3/2}` bound, balanced vortex family with arbitrary
  shearing content, shear-free critically strained balanced vortex at `((2/3\sqrt{3})^{2/3}, 1)`,
  and balanced-vortex line identities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2609_32543

/-! ### Helper Infrastructure: Orthogonal Invariance, Real Schur Reduction, and Rank Tools -/

private lemma sbv_toEuclideanLin_ofLp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (Matrix.toEuclideanLin M x).ofLp i = ∑ j : Fin 3, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sbv_frobenius_norm_sq_real {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma sbv_frobenius_norm_sq_eq_trace {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [sbv_frobenius_norm_sq_real, Finset.sum_comm, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma sbv_orthogonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff n ℝ).mp hQ
private lemma sbv_orthogonal_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) : Qᵀ * Q = 1 :=
  mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff n ℝ).mp hQ)

private lemma sbv_frobenius_norm_sq_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    ‖Q * M * Qᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [sbv_frobenius_norm_sq_eq_trace, sbv_frobenius_norm_sq_eq_trace]
  have hmul : (Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ) = Q * (Mᵀ * M) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q (M * Qᵀ), sbv_orthogonal_transpose_mul hQ, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, sbv_orthogonal_transpose_mul hQ, Matrix.one_mul]

private lemma sbv_exists_real_root_charpoly (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ lam0 : ℝ, lam0 ∈ A.charpoly.roots := by
  have hpar := Matrix.neg_one_pow_card_roots_charpoly A
  refine Multiset.exists_mem_of_ne_zero fun h0 ↦ ?_
  rw [h0, Multiset.card_zero, Fintype.card_fin] at hpar; revert hpar; decide

private lemma sbv_roots_cubic_split {K : Type*} [Field K] (a b c : K) :
    ((X - C a) * (X - C b) * (X - C c)).roots = {a, b, c} := by
  have hne : (X - C a) * (X - C b) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero hne (X_sub_C_ne_zero _)), Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma sbv_strictlyUpperTriangular_fin3_trace {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N.IsStrictlyUpperTriangular) : N.trace = 0 := by
  rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ hN.diag_eq_zero i
private lemma sbv_strictlyUpperTriangular_fin3_isPureShear {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N.IsStrictlyUpperTriangular) : IsPureShear N :=
  isPureShear_iff.mpr ⟨3, by simpa using hN.pow_card_eq_zero⟩
private lemma sbv_conj_orthogonal_trace {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * M * Qᵀ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, sbv_orthogonal_transpose_mul hQ, Matrix.one_mul]

private lemma sbv_conj_orthogonal_isPureShear {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsPureShear M) : IsPureShear (Q * M * Qᵀ) := by
  rw [isPureShear_iff] at hM ⊢; obtain ⟨k, hk⟩ := hM
  have hpow : ∀ m : ℕ, (Q * M * Qᵀ) ^ m = Q * M ^ m * Qᵀ := fun m ↦ by
    induction m with
    | zero => simp [sbv_orthogonal_mul_transpose hQ]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, sbv_orthogonal_transpose_mul hQ, Matrix.one_mul]
  exact ⟨k, by rw [hpow, hk, Matrix.mul_zero, Matrix.zero_mul]⟩

private def sbv_rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
private lemma sbv_rot2_mem_orthogonalGroup (θ : ℝ) :
    sbv_rot2 θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sbv_rot2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cos_sq_add_sin_sq θ]

private lemma sbv_rot2_conj_zero_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ) 0 0 - M.trace / 2 =
      ((M 0 0 - M 1 1) / 2) * Real.cos (2 * θ) + ((M 0 1 + M 1 0) / 2) * Real.sin (2 * θ) := by
  rw [show Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 by rw [two_mul, Real.cos_add]; ring,
    show Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ by rw [two_mul, Real.sin_add]; ring]
  simp only [sbv_rot2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (M 0 0 + M 1 1) / 2 * Real.cos_sq_add_sin_sq θ

private lemma sbv_exists_rot2_diag_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      (Qᵀ * M * Q) 0 0 = M.trace / 2 ∧ (Qᵀ * M * Q) 1 1 = M.trace / 2 := by
  let f : ℝ → ℝ := fun θ ↦ ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ) 0 0 - M.trace / 2
  have hf_apply : ∀ θ, f θ = ((M 0 0 - M 1 1) / 2) * Real.cos (2 * θ) +
      ((M 0 1 + M 1 0) / 2) * Real.sin (2 * θ) := sbv_rot2_conj_zero_zero M
  have hf_cont : Continuous f := by
    rw [show f = _ from funext hf_apply]
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hf0 : f 0 = (M 0 0 - M 1 1) / 2 := by simp [hf_apply]
  have hfpi2 : f (Real.pi / 2) = -(M 0 0 - M 1 1) / 2 := by
    rw [hf_apply, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, f θ = 0 := by
    by_cases hle : f 0 ≤ f (Real.pi / 2)
    · have h0 : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := ⟨by linarith, by linarith⟩
      obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        hf_cont.continuousOn h0
      exact ⟨θ, hθ⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := ⟨by linarith, by linarith⟩
      obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        hf_cont.continuousOn h0
      exact ⟨θ, hθ⟩
  have h00 : ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ) 0 0 = M.trace / 2 := sub_eq_zero.mp hθ
  have htr : ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, sbv_orthogonal_mul_transpose (sbv_rot2_mem_orthogonalGroup θ),
      Matrix.one_mul]
  have htr2 : ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ) 0 0 +
      ((sbv_rot2 θ)ᵀ * M * sbv_rot2 θ) 1 1 = M.trace := by
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using htr
  exact ⟨sbv_rot2 θ, sbv_rot2_mem_orthogonalGroup θ, h00, by linarith⟩

private def sbv_blockExt (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Q₂ 0 0, Q₂ 0 1], ![0, Q₂ 1 0, Q₂ 1 1]]
private lemma sbv_blockExt_mem_orthogonalGroup {Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    sbv_blockExt Q₂ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hort := sbv_orthogonal_mul_transpose hQ₂
  have h00 := congrFun (congrFun hort 0) 0; have h01 := congrFun (congrFun hort 0) 1
  have h10 := congrFun (congrFun hort 1) 0; have h11 := congrFun (congrFun hort 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sbv_blockExt, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11]

private lemma sbv_blockExt_conj_entries (B₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (h10 : B₁ 1 0 = 0) (h20 : B₁ 2 0 = 0) (Q₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    let T := (sbv_blockExt Q₂)ᵀ * B₁ * sbv_blockExt Q₂
    let M'' := Q₂ᵀ * B₁.submatrix Fin.succ Fin.succ * Q₂
    T 0 0 = B₁ 0 0 ∧ T 1 0 = 0 ∧ T 2 0 = 0 ∧
      T 1 1 = M'' 0 0 ∧ T 1 2 = M'' 0 1 ∧ T 2 1 = M'' 1 0 ∧ T 2 2 = M'' 1 1 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sbv_blockExt, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [sbv_blockExt, Matrix.mul_apply, Fin.sum_univ_three, h10, h20]
  · simp [sbv_blockExt, Matrix.mul_apply, Fin.sum_univ_three, h10, h20]
  all_goals simp [sbv_blockExt, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma sbv_upper_nilpotent_approx {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let T := Qᵀ * A * Q
    T 1 0 = 0 → T 2 0 = 0 → ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
      ‖A - B‖ ^ 2 = (T 0 0) ^ 2 + (T 1 1) ^ 2 + (T 2 1) ^ 2 + (T 2 2) ^ 2 := by
  dsimp only; intro hT10 hT20
  let T : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A * Q
  let N_tri : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, T 0 1, T 0 2], ![0, 0, T 1 2], ![0, 0, 0]]
  have hN_tri : N_tri.IsStrictlyUpperTriangular := by
    rw [Matrix.isStrictlyUpperTriangular_iff_le]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> simp [N_tri]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Q * N_tri * Qᵀ
  refine ⟨B, (sbv_conj_orthogonal_trace hQ N_tri).trans
    (sbv_strictlyUpperTriangular_fin3_trace hN_tri),
    sbv_conj_orthogonal_isPureShear hQ (sbv_strictlyUpperTriangular_fin3_isPureShear hN_tri), ?_⟩
  have hdiff : A - B = Q * (T - N_tri) * Qᵀ := by
    have hA_eq : A = Q * T * Qᵀ := by
      calc
        A = (Q * Qᵀ) * A * (Q * Qᵀ) := by
          rw [sbv_orthogonal_mul_transpose hQ, Matrix.one_mul, Matrix.mul_one]
        _ = Q * T * Qᵀ := by simp only [T, Matrix.mul_assoc]
    conv_lhs => rw [hA_eq]
    simp only [B, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, sbv_frobenius_norm_sq_conj_orthogonal hQ, sbv_frobenius_norm_sq_real]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, N_tri, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    T, hT10, hT20, sub_zero, sub_self]; ring

/-! ### Standardized Real Schur Form & Distance to Nearest Real Trace-Free Nilpotent -/

private lemma sbv_real_schur_dist_cases (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ z ∈ eigenvalueMultiset A, z.im = 0) ∧
      (∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
        ‖A - B‖ ^ 2 ≤ ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum) ∨
    (∃ z ∈ eigenvalueMultiset A, z.im ≠ 0) ∧
      (∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
        ‖A - B‖ ^ 2 < ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum) := by
  obtain ⟨lam0, hlam0⟩ := sbv_exists_real_root_charpoly A
  obtain ⟨Q₁, hQ₁, htri₁, hdiag₁, hchar₁, -⟩ :=
    Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots A
      (L := [lam0]) (Multiset.singleton_le.mpr hlam0)
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ := Q₁ᵀ * A * Q₁
  have hB₁_00 : B₁ 0 0 = lam0 := hdiag₁ 0 (by simp)
  have hB₁_10 : B₁ 1 0 = 0 :=
    (Matrix.isLeadingBlockUpperTriangular_iff.mp htri₁) 1 0 (by simp) (by decide)
  have hB₁_20 : B₁ 2 0 = 0 :=
    (Matrix.isLeadingBlockUpperTriangular_iff.mp htri₁) 2 0 (by simp) (by decide)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := B₁.submatrix Fin.succ Fin.succ
  have hchar_M₂ : M₂.charpoly * (X - C lam0) = A.charpoly := by
    dsimp only [List.length_cons, List.length_nil, zero_add] at hchar₁
    have hsub : (Q₁ᵀ * A * Q₁).submatrix
        (fun j : Fin 2 ↦ (⟨1 + j.1, Nat.add_lt_of_lt_sub' j.2⟩ : Fin 3))
        (fun j : Fin 2 ↦ (⟨1 + j.1, Nat.add_lt_of_lt_sub' j.2⟩ : Fin 3)) = M₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub, Fin.prod_univ_one] at hchar₁; simpa using hchar₁
  let Δ : ℝ := M₂.trace ^ 2 - 4 * M₂.det
  by_cases hΔ : 0 ≤ Δ
  · left
    let r₁ : ℝ := (M₂.trace + √Δ) / 2; let r₂ : ℝ := (M₂.trace - √Δ) / 2
    have hsum_r : r₁ + r₂ = M₂.trace := by ring
    have hprod_r : r₁ * r₂ = M₂.det := by
      have hsq : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ; dsimp only [r₁, r₂, Δ] at hsq ⊢
      linarith [show (M₂.trace + √Δ) * (M₂.trace - √Δ) = M₂.trace ^ 2 - √Δ ^ 2 by ring]
    have hM₂_cp : M₂.charpoly = (X - C r₁) * (X - C r₂) := by
      rw [Matrix.charpoly_fin_two, ← hsum_r, ← hprod_r]; simp only [map_add, map_mul]; ring
    have heig_A : eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (lam0 : ℂ)} := by
      rw [eigenvalueMultiset_def, complexify_def]
      change (Matrix.map A ⇑Complex.ofRealHom).charpoly.roots = _
      rw [Matrix.charpoly_map, ← hchar_M₂, hM₂_cp]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact sbv_roots_cubic_split (r₁ : ℂ) (r₂ : ℂ) (lam0 : ℂ)
    have hL₂ : (([r₁, r₂] : List ℝ) : Multiset ℝ) ≤ M₂.charpoly.roots := by
      rw [hM₂_cp, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
    obtain ⟨Q₂, hQ₂, htri₂, hdiag₂, -, -⟩ :=
      Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots M₂ hL₂
    let Q := Q₁ * sbv_blockExt Q₂
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hQ₁ (sbv_blockExt_mem_orthogonalGroup hQ₂)
    have hT_eq : Qᵀ * A * Q = (sbv_blockExt Q₂)ᵀ * B₁ * sbv_blockExt Q₂ := by
      simp only [B₁, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    obtain ⟨hT00, hT10, hT20, hT11, -, hT21, hT22⟩ := by
      simpa only [← hT_eq] using sbv_blockExt_conj_entries B₁ hB₁_10 hB₁_20 Q₂
    obtain ⟨B, htrB, hpB, hdistB⟩ := sbv_upper_nilpotent_approx hQ A hT10 hT20
    refine ⟨fun z hz ↦ ?_, B, htrB, hpB, ?_⟩
    · rw [heig_A] at hz; rcases by simpa using hz with rfl | rfl | rfl <;> simp
    · have hM''00 : (Q₂ᵀ * M₂ * Q₂) 0 0 = r₁ := hdiag₂ 0 (by simp)
      have hM''11 : (Q₂ᵀ * M₂ * Q₂) 1 1 = r₂ := hdiag₂ 1 (by simp)
      have hM''10 : (Q₂ᵀ * M₂ * Q₂) 1 0 = 0 :=
        (Matrix.isLeadingBlockUpperTriangular_iff.mp htri₂) 1 0 (by simp) (by decide)
      rw [hdistB, hT00, hB₁_00, hT11, hT21, hT22, show B₁.submatrix Fin.succ Fin.succ = M₂ from rfl,
        hM''00, hM''10, hM''11, heig_A]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
  · right; push Not at hΔ
    let α : ℝ := M₂.trace / 2; let β : ℝ := √(-Δ) / 2
    have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)) two_pos
    have htr_M₂ : M₂.trace = 2 * α := by dsimp only [α]; ring
    have hdet_M₂ : M₂.det = α ^ 2 + β ^ 2 := by
      have hsq : √(-Δ) ^ 2 = -Δ := Real.sq_sqrt (by linarith); dsimp only [α, β, Δ] at hsq ⊢
      linarith [show (√(-Δ) / 2) ^ 2 = √(-Δ) ^ 2 / 4 by ring]
    let zp : ℂ := (α : ℂ) + (β : ℂ) * Complex.I; let zm : ℂ := (α : ℂ) - (β : ℂ) * Complex.I
    have hM₂_cp_c : (M₂.charpoly.map Complex.ofRealHom) = (X - C zp) * (X - C zm) := by
      rw [Matrix.charpoly_fin_two, htr_M₂, hdet_M₂]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      have hz_sum : zp + zm = Complex.ofRealHom (2 * α) := by dsimp [zp, zm]; push_cast; ring
      have hz_prod : zp * zm = Complex.ofRealHom (α ^ 2 + β ^ 2) := by
        dsimp [zp, zm]; push_cast; linear_combination -(β : ℂ) ^ 2 * Complex.I_sq
      rw [← hz_sum, ← hz_prod]; simp only [map_add, map_mul]; ring
    have heig_A : eigenvalueMultiset A = {zp, zm, (lam0 : ℂ)} := by
      rw [eigenvalueMultiset_def, complexify_def]
      change (Matrix.map A ⇑Complex.ofRealHom).charpoly.roots = _
      rw [Matrix.charpoly_map, ← hchar_M₂, Polynomial.map_mul, hM₂_cp_c]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact sbv_roots_cubic_split zp zm (lam0 : ℂ)
    obtain ⟨Q₂', hQ₂', h00', h11'⟩ := sbv_exists_rot2_diag_eq M₂
    let M' : Matrix (Fin 2) (Fin 2) ℝ := Q₂'ᵀ * M₂ * Q₂'
    have hM'_det : M'.det = α ^ 2 + β ^ 2 := by
      rw [← hdet_M₂]; dsimp only [M']
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        sbv_orthogonal_transpose_mul hQ₂', Matrix.det_one, one_mul]
    have hM'_prod : M' 0 1 * M' 1 0 = -β ^ 2 := by
      have hdet2 := Matrix.det_fin_two M'
      dsimp only [M'] at hdet2; rw [h00', h11', htr_M₂] at hdet2; linarith
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := if |M' 1 0| ≤ |M' 0 1| then 1 else S₂
    have hP₂ : P₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
      dsimp only [P₂]; split_ifs
      · exact Submonoid.one_mem _
      · rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [S₂, Matrix.mul_apply, Fin.sum_univ_two]
    let Q₂ := Q₂' * P₂
    have hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := Submonoid.mul_mem _ hQ₂' hP₂
    let M'' : Matrix (Fin 2) (Fin 2) ℝ := Q₂ᵀ * M₂ * Q₂
    have hM''_props : M'' 0 0 = α ∧ M'' 1 1 = α ∧ |M'' 1 0| ≤ |M'' 0 1| ∧
        M'' 0 1 * M'' 1 0 = -β ^ 2 := by
      rw [show M'' = P₂ᵀ * M' * P₂ by
        simp only [M'', M', Q₂, Matrix.transpose_mul, Matrix.mul_assoc]]
      dsimp only [P₂]; split_ifs with hle
      · simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        exact ⟨h00', h11', hle, hM'_prod⟩
      · have hs (i j : Fin 2) : (S₂ᵀ * M' * S₂) i j = M' (1 - i) (1 - j) := by
          fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hs 0 0, hs 1 1, hs 1 0, hs 0 1]
        exact ⟨h11', h00', le_of_not_ge hle, by simpa using by linarith⟩
    rcases hM''_props with ⟨hM''00, hM''11, hM''_le, hM''_prod⟩
    let Q := Q₁ * sbv_blockExt Q₂
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hQ₁ (sbv_blockExt_mem_orthogonalGroup hQ₂)
    have hT_eq : Qᵀ * A * Q = (sbv_blockExt Q₂)ᵀ * B₁ * sbv_blockExt Q₂ := by
      simp only [B₁, Q, Matrix.transpose_mul, Matrix.mul_assoc]
    obtain ⟨hT00, hT10, hT20, hT11, -, hT21, hT22⟩ := by
      simpa only [← hT_eq] using sbv_blockExt_conj_entries B₁ hB₁_10 hB₁_20 Q₂
    obtain ⟨B, htrB, hpB, hdistB⟩ := sbv_upper_nilpotent_approx hQ A hT10 hT20
    refine ⟨⟨zp, by rw [heig_A]; simp, by simp [zp, hβ_pos.ne']⟩, B, htrB, hpB, ?_⟩
    have hM''10_sq : (M'' 1 0) ^ 2 ≤ β ^ 2 := by
      have h1 : (M'' 1 0) ^ 2 = |M'' 1 0| * |M'' 1 0| := by rw [← sq, sq_abs]
      have h2 := mul_le_mul_of_nonneg_left hM''_le (abs_nonneg (M'' 1 0))
      have h3 : |M'' 1 0| * |M'' 0 1| = β ^ 2 := by
        rw [mul_comm, ← abs_mul, hM''_prod, abs_neg, abs_of_nonneg (sq_nonneg β)]
      linarith
    have hz_plus_sq : ‖zp‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [zp, Complex.normSq_apply, sq]
    have hz_minus_sq : ‖zm‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [zm, Complex.normSq_apply, sq]
    rw [hdistB, hT00, hB₁_00, hT11, hT21, hT22, show B₁.submatrix Fin.succ Fin.succ = M₂ from rfl,
      show (Q₂ᵀ * M₂ * Q₂) = M'' from rfl, hM''00, hM''11, heig_A]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, hz_plus_sq, hz_minus_sq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_pos_iff.mpr hβ_pos.ne']

/-- Every `3 × 3` real velocity-gradient tensor `A` lies within squared Frobenius distance at most
`\sum_{\lambda \in \mathrm{eig}(A)} |\lambda|^2` of a real trace-free pure-shear (nilpotent)
tensor. -/
theorem exists_real_pureShear_dist_sq_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
      ‖A - B‖ ^ 2 ≤ ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
  rcases sbv_real_schur_dist_cases A with ⟨-, B, htr, hp, hle⟩ | ⟨-, B, htr, hp, hlt⟩
  · exact ⟨B, htr, hp, hle⟩
  · exact ⟨B, htr, hp, hlt.le⟩

private lemma sbv_sqrt_one_sub_shearFraction_mul_gradMag_sq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) :
    (√(1 - shearFraction A) * gradMag A) ^ 2 =
      ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum := by
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (shearFraction_le_one A)), ← gradMagSq_eq_gradMag_sq,
    one_sub_shearFraction_eq hA, div_mul_cancel₀ _ (mt gradMagSq_eq_zero_iff.mp hA)]

/-- For any nonzero `3 × 3` real tensor `A`, the Frobenius distance from `A` to the nearest real
trace-free nilpotent tensor is at most `\sqrt{1 - f} \, a`. -/
theorem exists_real_pureShear_dist_le_sqrt_one_sub_shearFraction {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
      ‖A - B‖ ≤ √(1 - shearFraction A) * gradMag A := by
  obtain ⟨B, htr, hp, hsq⟩ := exists_real_pureShear_dist_sq_le A
  rw [← sbv_sqrt_one_sub_shearFraction_mul_gradMag_sq hA] at hsq
  exact ⟨B, htr, hp,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (gradMag_nonneg A))).mp hsq⟩

/-- Whenever `A` has a non-real complex-conjugate eigenvalue pair, the Frobenius distance from `A`
to the nearest real trace-free nilpotent tensor is strictly less than `\sqrt{1 - f} \, a`. -/
theorem exists_real_pureShear_dist_lt_of_complex_pair {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0)
    (hcplx : ∃ z ∈ eigenvalueMultiset A, z.im ≠ 0) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
      ‖A - B‖ < √(1 - shearFraction A) * gradMag A := by
  rcases sbv_real_schur_dist_cases A with ⟨hreal, -⟩ | ⟨-, B, htr, hp, hlt⟩
  · obtain ⟨z, hz, him⟩ := hcplx; exact absurd (hreal z hz) him
  · rw [← sbv_sqrt_one_sub_shearFraction_mul_gradMag_sq hA] at hlt
    exact ⟨B, htr, hp,
      (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (gradMag_nonneg A))).mp hlt⟩

/-! ### Rank Classification of Nonzero Nilpotents and Plane Shear Layers -/

private lemma sbv_rank_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : A.rank = 0 ↔ A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using
    congrFun (LinearMap.congr_fun h (Pi.single j 1)) i

private lemma sbv_rank_lt_three_of_det_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det = 0) :
    A.rank < 3 := by
  refine lt_of_le_of_ne (by simpa using A.rank_le_card_width) fun h3 ↦ ?_
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective A).mp (by simpa using h3)
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
    hdet

/-- Every nonzero `3 × 3` real pure-shear (nilpotent) tensor has rank `1` or rank `2`. -/
theorem rank_eq_one_or_two_of_isPureShear {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsPureShear A)
    (hA : A ≠ 0) : A.rank = 1 ∨ A.rank = 2 := by
  have hlt := sbv_rank_lt_three_of_det_eq_zero h.det_eq_zero
  have hne0 := mt sbv_rank_eq_zero_iff.mp hA
  omega

/-- On a pure shear layer with nonnegative strength `0 ≤ g` and unit `t, n`, `gradMag = g`. -/
theorem gradMag_planeShearLayer_of_nonneg {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : 0 ≤ g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) : gradMag (planeShearLayer g t n) = g := by
  rw [gradMag_planeShearLayer g ht hn, abs_of_nonneg hg]

private lemma sbv_rank_planeShearLayer_le_one (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) :
    (planeShearLayer g t n).rank ≤ 1 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun i _ ↦ g * t.ofLp i, Matrix.of fun _ j ↦ n.ofLp j, ?_⟩
  ext i j; simp [Matrix.mul_apply, planeShearLayer_apply]

private lemma sbv_rank_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * M * Qᵀ).rank = M.rank := by
  have hdet : Q.det * Qᵀ.det = 1 := by
    rw [← Matrix.det_mul, sbv_orthogonal_mul_transpose hQ, Matrix.det_one]
  have huQ : IsUnit Q.det := isUnit_iff_exists_inv.mpr ⟨Qᵀ.det, hdet⟩
  have huQt : IsUnit Qᵀ.det := isUnit_iff_exists_inv.mpr ⟨Q.det, mul_comm Q.det Qᵀ.det ▸ hdet⟩
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Qᵀ (Q * M) huQt,
    Matrix.rank_mul_eq_right_of_isUnit_det Q M huQ]

private def sbv_orthVec (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := Matrix.toEuclideanLin Q v

private lemma sbv_orthVec_inner {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪sbv_orthVec Q x, sbv_orthVec Q y⟫_ℝ = ⟪x, y⟫_ℝ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) hQ) x y

private lemma sbv_orthVec_norm {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖sbv_orthVec Q x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) hQ) x

private lemma sbv_conj_planeShearLayer (Q : Matrix (Fin 3) (Fin 3) ℝ) (g : ℝ)
    (t n : EuclideanSpace ℝ (Fin 3)) :
    Q * planeShearLayer g t n * Qᵀ = planeShearLayer g (sbv_orthVec Q t) (sbv_orthVec Q n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, planeShearLayer_apply, sbv_orthVec,
    sbv_toEuclideanLin_ofLp, Fin.sum_univ_three]
  ring

private lemma sbv_exists_orth_upper_of_isPureShear {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsPureShear A) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ a b c : ℝ,
      A = Q * Matrix.of ![![0, a, b], ![0, 0, c], ![0, 0, 0]] * Qᵀ := by
  have hcp : A.charpoly = X ^ 3 := by
    rw [charpoly_eq_cubic_of_trace_eq_zero h.trace_eq_zero,
      isSilent_iff_secondInvariant_eq_zero.mp h.isSilent, thirdInvariant_def, h.det_eq_zero]; simp
  have hL : ((List.replicate 3 (0 : ℝ)) : Multiset ℝ) ≤ A.charpoly.roots := by
    rw [hcp, Polynomial.roots_X_pow, Multiset.coe_replicate, Multiset.nsmul_singleton]
  obtain ⟨Q, hQ, htri, hdiag, -, -⟩ :=
    Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots A hL
  let U : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A * Q
  have hU_lt : ∀ i j : Fin 3, j.1 < i.1 → U i j = 0 := fun i j hij ↦
    (Matrix.isLeadingBlockUpperTriangular_iff.mp htri) i j (by simp) hij
  have hU_diag : ∀ i : Fin 3, U i i = 0 := fun i ↦ by
    have hi := hdiag i (by simp); fin_cases i <;> simpa [U] using hi
  have hU_eq : U = Matrix.of ![![0, U 0 1, U 0 2], ![0, 0, U 1 2], ![0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      first | rfl | exact hU_diag _ | exact hU_lt _ _ (by decide)
  refine ⟨Q, hQ, U 0 1, U 0 2, U 1 2, ?_⟩
  rw [← hU_eq]
  calc
    A = (Q * Qᵀ) * A * (Q * Qᵀ) := by
      rw [sbv_orthogonal_mul_transpose hQ, Matrix.one_mul, Matrix.mul_one]
    _ = Q * U * Qᵀ := by simp only [U, Matrix.mul_assoc]

private lemma sbv_norm_unit_pair_right {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    ‖(WithLp.toLp 2 ![0, a / √(a ^ 2 + b ^ 2), b / √(a ^ 2 + b ^ 2)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  let g := √(a ^ 2 + b ^ 2)
  have hg : 0 < g := Real.sqrt_pos.mpr hab
  have hg2 : g ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  change 0 ^ 2 + (a / g) ^ 2 + (b / g) ^ 2 = 1
  field_simp [hg.ne']; linarith

/-- A `3 × 3` real tensor `A` is pure shear of rank `1` if and only if it is a nonzero orthogonal
plane shear layer `g \, \boldsymbol{t} \otimes \boldsymbol{n}` with `0 < g`, unit `t, n`, and
`⟪t, n⟫_ℝ = 0`. -/
theorem isPureShear_and_rank_eq_one_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsPureShear A ∧ A.rank = 1 ↔
      ∃ (g : ℝ) (t n : EuclideanSpace ℝ (Fin 3)),
        0 < g ∧ ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫_ℝ = 0 ∧ A = planeShearLayer g t n := by
  constructor
  · rintro ⟨hp, hrk⟩
    obtain ⟨Q, hQ, a, b, c, hA_eq⟩ := sbv_exists_orth_upper_of_isPureShear hp
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, a, b], ![0, 0, c], ![0, 0, 0]]
    have hUrk : U.rank = 1 := by
      have h := sbv_rank_conj_orthogonal hQ U; rw [← hA_eq, hrk] at h; exact h.symm
    have hac : a * c = 0 := by
      have hminor := (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hUrk.le)
        ⟨Fin.castSucc, Fin.castSucc_injective 2⟩ ⟨Fin.succ, Fin.succ_injective 2⟩
      rw [Matrix.det_fin_two] at hminor; simpa [U] using hminor
    have hUne : U ≠ 0 := mt sbv_rank_eq_zero_iff.mpr (by omega)
    rcases mul_eq_zero.mp hac with rfl | rfl
    · have hbc : 0 < b ^ 2 + c ^ 2 := by
        by_contra hle
        have hb0 : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
        have hc0 : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
        apply hUne; ext i j; fin_cases i <;> fin_cases j <;> simp [U, hb0, hc0]
      let g : ℝ := √(b ^ 2 + c ^ 2)
      have hg : 0 < g := Real.sqrt_pos.mpr hbc
      let t0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b / g, c / g, 0]
      let n0 : EuclideanSpace ℝ (Fin 3) := basisVec 2
      have ht0 : ‖t0‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, t0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have hg2 : g ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt hbc.le
        field_simp [hg.ne']; linarith
      have hort0 : ⟪t0, n0⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [t0, n0, basisVec_ofLp]
      have hU_psl : U = planeShearLayer g t0 n0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, planeShearLayer_apply, t0, n0, basisVec_ofLp, div_eq_inv_mul, hg.ne']
      refine ⟨g, sbv_orthVec Q t0, sbv_orthVec Q n0, hg, (sbv_orthVec_norm hQ t0).trans ht0,
        (sbv_orthVec_norm hQ n0).trans (norm_basisVec 2),
        (sbv_orthVec_inner hQ t0 n0).trans hort0, ?_⟩
      rw [hA_eq, show Matrix.of ![![0, 0, b], ![0, 0, c], ![0, 0, 0]] = U from rfl, hU_psl,
        sbv_conj_planeShearLayer]
    · have hab : 0 < a ^ 2 + b ^ 2 := by
        by_contra hle
        have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        apply hUne; ext i j; fin_cases i <;> fin_cases j <;> simp [U, ha0, hb0]
      let g : ℝ := √(a ^ 2 + b ^ 2)
      have hg : 0 < g := Real.sqrt_pos.mpr hab
      let t0 : EuclideanSpace ℝ (Fin 3) := basisVec 0
      let n0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, a / g, b / g]
      have hort0 : ⟪t0, n0⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [t0, n0, basisVec_ofLp]
      have hU_psl : U = planeShearLayer g t0 n0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, planeShearLayer_apply, t0, n0, basisVec_ofLp, div_eq_inv_mul, hg.ne']
      refine ⟨g, sbv_orthVec Q t0, sbv_orthVec Q n0, hg,
        (sbv_orthVec_norm hQ t0).trans (norm_basisVec 0),
        (sbv_orthVec_norm hQ n0).trans (sbv_norm_unit_pair_right hab),
        (sbv_orthVec_inner hQ t0 n0).trans hort0, ?_⟩
      rw [hA_eq, show Matrix.of ![![0, a, b], ![0, 0, 0], ![0, 0, 0]] = U from rfl, hU_psl,
        sbv_conj_planeShearLayer]
  · rintro ⟨g, t, n, hg, ht, hn, hort, rfl⟩
    refine ⟨isPureShear_planeShearLayer_of_ortho g hort, ?_⟩
    have hle := sbv_rank_planeShearLayer_le_one g t n
    have hne : planeShearLayer g t n ≠ 0 := by
      rw [← gradMag_pos_iff, gradMag_planeShearLayer_of_nonneg hg.le ht hn]; exact hg
    have hne0 := mt sbv_rank_eq_zero_iff.mp hne
    omega

/-- Every `3 × 3` real pure-shear (nilpotent) tensor of rank `2` decomposes as the sum of two
orthogonal rank-one plane shear layers. -/
theorem exists_sum_two_planeShearLayers_of_isPureShear_rank_two {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : IsPureShear A) (hrk : A.rank = 2) :
    ∃ (g₁ g₂ : ℝ) (t₁ n₁ t₂ n₂ : EuclideanSpace ℝ (Fin 3)),
      0 < g₁ ∧ 0 < g₂ ∧
      ‖t₁‖ = 1 ∧ ‖n₁‖ = 1 ∧ ⟪t₁, n₁⟫_ℝ = 0 ∧
      ‖t₂‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪t₂, n₂⟫_ℝ = 0 ∧
      A = planeShearLayer g₁ t₁ n₁ + planeShearLayer g₂ t₂ n₂ := by
  obtain ⟨Q, hQ, a, b, c, hA_eq⟩ := sbv_exists_orth_upper_of_isPureShear hp
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, a, b], ![0, 0, c], ![0, 0, 0]]
  have hUrk : U.rank = 2 := by
    have h := sbv_rank_conj_orthogonal hQ U; rw [← hA_eq, hrk] at h; exact h.symm
  have ha_ne : a ≠ 0 := by
    rintro rfl
    have hle : U.rank ≤ 1 := (Matrix.rank_le_iff_exists_eq_mul U 1).mpr
      ⟨Matrix.of fun i _ ↦ ![b, c, 0] i, Matrix.of fun _ j ↦ ![0, 0, 1] j, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]⟩
    omega
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have hle : U.rank ≤ 1 := (Matrix.rank_le_iff_exists_eq_mul U 1).mpr
      ⟨Matrix.of fun i _ ↦ ![1, 0, 0] i, Matrix.of fun _ j ↦ ![0, a, b] j, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply]⟩
    omega
  have hab : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero ha_ne, sq_nonneg b]
  let g₁ : ℝ := √(a ^ 2 + b ^ 2)
  let g₂ : ℝ := |c|
  have hg₁ : 0 < g₁ := Real.sqrt_pos.mpr hab
  have hg₂ : 0 < g₂ := abs_pos.mpr hc_ne
  let t₁' : EuclideanSpace ℝ (Fin 3) := basisVec 0
  let n₁' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, a / g₁, b / g₁]
  let t₂' : EuclideanSpace ℝ (Fin 3) := basisVec 1
  let n₂' : EuclideanSpace ℝ (Fin 3) := (c / g₂) • basisVec 2
  have hn₂' : ‖n₂'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, norm_basisVec, mul_one, abs_div, abs_of_pos hg₂,
      div_self hg₂.ne']
  have hort₁' : ⟪t₁', n₁'⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [t₁', n₁', basisVec_ofLp]
  have hort₂' : ⟪t₂', n₂'⟫_ℝ = 0 := by rw [inner_smul_right, inner_basisVec]; simp
  have hU_sum : U = planeShearLayer g₁ t₁' n₁' + planeShearLayer g₂ t₂' n₂' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, planeShearLayer_apply, t₁', n₁', t₂', n₂', basisVec_ofLp, div_eq_inv_mul,
        hg₁.ne', hg₂.ne']
  refine ⟨g₁, g₂, sbv_orthVec Q t₁', sbv_orthVec Q n₁', sbv_orthVec Q t₂', sbv_orthVec Q n₂',
    hg₁, hg₂,
    (sbv_orthVec_norm hQ t₁').trans (norm_basisVec 0),
    (sbv_orthVec_norm hQ n₁').trans (sbv_norm_unit_pair_right hab),
    (sbv_orthVec_inner hQ t₁' n₁').trans hort₁',
    (sbv_orthVec_norm hQ t₂').trans (norm_basisVec 1),
    (sbv_orthVec_norm hQ n₂').trans hn₂',
    (sbv_orthVec_inner hQ t₂' n₂').trans hort₂', ?_⟩
  rw [hA_eq, show Matrix.of ![![0, a, b], ![0, 0, c], ![0, 0, 0]] = U from rfl, hU_sum,
    Matrix.mul_add, Matrix.add_mul, sbv_conj_planeShearLayer, sbv_conj_planeShearLayer]

/-! ### Singular-Value Defect `r_1 = 1 - s_1^2 / a^2` and Equal-Strength Rank-Two Shear -/

/-- The largest singular value `s_1 = \sigma_0(A)` of a `3 × 3` real velocity-gradient
tensor `A`. -/
def leadingSingularValue (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0
/-- Definitional expansion of `leadingSingularValue`. -/
theorem leadingSingularValue_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingSingularValue A = (Matrix.toEuclideanLin A).singularValues 0 := by rfl
/-- `leadingSingularValue A` is nonnegative. -/
theorem leadingSingularValue_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ leadingSingularValue A :=
  (Matrix.toEuclideanLin A).singularValues_nonneg 0
/-- The leading singular value of the zero matrix vanishes. -/
@[simp, grind =]
theorem leadingSingularValue_zero : leadingSingularValue 0 = 0 := by simp [leadingSingularValue_def]

private lemma sbv_toMatrix_toEuclideanLin (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    LinearMap.toMatrix e.toBasis e.toBasis (Matrix.toEuclideanLin A) = A := by
  dsimp only; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private lemma sbv_rank_eq_finrank_range_toEuclideanLin (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := LinearMap.rank_toMatrix (Matrix.toEuclideanLin A) e.toBasis e.toBasis
  rwa [sbv_toMatrix_toEuclideanLin A] at h

/-- Squared Frobenius gradient magnitude equals the sum of the three squared singular values:
`a^2 = \sum_{i=0}^2 s_{i+1}^2`. -/
theorem gradMagSq_eq_sum_singularValues_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradMagSq A = ∑ i : Fin 3, ((Matrix.toEuclideanLin A).singularValues i) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnorm : ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Matrix.toEuclideanLin A) := by
    have h := LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin A) e e
    rwa [sbv_toMatrix_toEuclideanLin A] at h
  rw [gradMagSq_def, hnorm, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp [finrank_euclideanSpace]
  exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl

/-- Dimensionless rank-one singular-value defect `r_1 = 1 - s_1^2 / a^2`. -/
def rankOneDefect (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 - (leadingSingularValue A) ^ 2 / gradMagSq A
/-- Definitional expansion of `rankOneDefect`. -/
theorem rankOneDefect_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    rankOneDefect A = 1 - (leadingSingularValue A) ^ 2 / gradMagSq A := by rfl

/-- `rankOneDefect A` is nonnegative for every `3 × 3` real tensor `A`. -/
theorem rankOneDefect_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ rankOneDefect A := by
  rw [rankOneDefect_def, sub_nonneg]
  by_cases h0 : gradMagSq A = 0
  · rw [h0, div_zero]; norm_num
  · refine (div_le_one (lt_of_le_of_ne (gradMagSq_nonneg A) (Ne.symm h0))).mpr ?_
    rw [gradMagSq_eq_sum_singularValues_sq, Fin.sum_univ_three, leadingSingularValue_def]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [sq_nonneg ((Matrix.toEuclideanLin A).singularValues 1),
      sq_nonneg ((Matrix.toEuclideanLin A).singularValues 2)]

/-- For any nonzero tensor `A`, `rankOneDefect A = 0` if and only if `A.rank = 1`. -/
theorem rankOneDefect_eq_zero_iff_rank_eq_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) :
    rankOneDefect A = 0 ↔ A.rank = 1 := by
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hne0 : A.rank ≠ 0 := mt sbv_rank_eq_zero_iff.mp hA
  rw [rankOneDefect_def, sub_eq_zero, eq_comm, div_eq_iff hpos.ne', one_mul,
    gradMagSq_eq_sum_singularValues_sq, Fin.sum_univ_three, leadingSingularValue_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  constructor
  · intro hsum
    have hsq1 : ((Matrix.toEuclideanLin A).singularValues 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((Matrix.toEuclideanLin A).singularValues 1),
        sq_nonneg ((Matrix.toEuclideanLin A).singularValues 2)]
    have hrle : A.rank ≤ 1 := by
      rw [sbv_rank_eq_finrank_range_toEuclideanLin]
      exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mp (sq_eq_zero_iff.mp hsq1)
    omega
  · intro hrk
    have hfin : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) = 1 := by
      rwa [← sbv_rank_eq_finrank_range_toEuclideanLin]
    have hs1 : (Matrix.toEuclideanLin A).singularValues 1 = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr (by omega)
    have hs2 : (Matrix.toEuclideanLin A).singularValues 2 = 0 :=
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr (by omega)
    simp [hs1, hs2]

/-- On any nonzero plane shear layer (`g ≠ 0`, unit `t, n`), `rankOneDefect = 0`. -/
theorem rankOneDefect_planeShearLayer {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : g ≠ 0) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) :
    rankOneDefect (planeShearLayer g t n) = 0 := by
  have hne : planeShearLayer g t n ≠ 0 := by
    rw [← gradMag_pos_iff, gradMag_planeShearLayer g ht hn]; exact abs_pos.mpr hg
  rw [rankOneDefect_eq_zero_iff_rank_eq_one hne]
  have hle := sbv_rank_planeShearLayer_le_one g t n
  have hne0 := mt sbv_rank_eq_zero_iff.mp hne
  omega

/-- Every nonzero singular `3 × 3` real tensor (`A ≠ 0`, `A.det = 0`) satisfies
`rankOneDefect A ≤ 1 / 2`. -/
theorem rankOneDefect_le_half_of_det_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ≠ 0) (hdet : A.det = 0) : rankOneDefect A ≤ 1 / 2 := by
  have hpos : 0 < gradMagSq A := gradMagSq_pos_iff.mpr hA
  have hrlt : A.rank < 3 := sbv_rank_lt_three_of_det_eq_zero hdet
  have hs2 : (Matrix.toEuclideanLin A).singularValues 2 = 0 := by
    apply (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr
    rw [← sbv_rank_eq_finrank_range_toEuclideanLin]; omega
  have hs1_le : (Matrix.toEuclideanLin A).singularValues 1 ≤ leadingSingularValue A := by
    rw [leadingSingularValue_def]
    exact (Matrix.toEuclideanLin A).singularValues_antitone (by decide)
  have hsq_le : ((Matrix.toEuclideanLin A).singularValues 1) ^ 2 ≤ (leadingSingularValue A) ^ 2 :=
    sq_le_sq₀ ((Matrix.toEuclideanLin A).singularValues_nonneg 1) (leadingSingularValue_nonneg A)
      |>.mpr hs1_le
  have hgrad_le : gradMagSq A ≤ 2 * (leadingSingularValue A) ^ 2 := by
    rw [gradMagSq_eq_sum_singularValues_sq, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hs2, ← leadingSingularValue_def]
    linarith
  have hhalf_le : 1 / 2 ≤ (leadingSingularValue A) ^ 2 / gradMagSq A := by
    rw [le_div_iff₀ hpos]; linarith
  rw [rankOneDefect_def]; linarith

/-- Equal-strength rank-two nilpotent shear `g \, (\boldsymbol{e}_0 \otimes \boldsymbol{e}_1 +
\boldsymbol{e}_1 \otimes \boldsymbol{e}_2)`. -/
def equalRankTwoShear (g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  planeShearLayer g (basisVec 0) (basisVec 1) + planeShearLayer g (basisVec 1) (basisVec 2)
/-- Definitional expansion of `equalRankTwoShear`. -/
theorem equalRankTwoShear_def (g : ℝ) :
    equalRankTwoShear g =
      planeShearLayer g (basisVec 0) (basisVec 1) + planeShearLayer g (basisVec 1) (basisVec 2) :=
  by rfl

/-- Entrywise evaluation of `equalRankTwoShear g`. -/
@[simp, grind =]
theorem equalRankTwoShear_apply (g : ℝ) (i j : Fin 3) :
    equalRankTwoShear g i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then g else 0 := by
  rw [equalRankTwoShear_def, Matrix.add_apply, planeShearLayer_apply, planeShearLayer_apply]
  fin_cases i <;> fin_cases j <;> simp [basisVec_ofLp]

/-- `equalRankTwoShear g` is pure shear (nilpotent) for every `g : ℝ`. -/
theorem isPureShear_equalRankTwoShear (g : ℝ) : IsPureShear (equalRankTwoShear g) := by
  refine sbv_strictlyUpperTriangular_fin3_isPureShear ?_
  rw [Matrix.isStrictlyUpperTriangular_iff_le]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> simp

/-- For `g ≠ 0`, `equalRankTwoShear g` has rank `2`. -/
theorem rank_equalRankTwoShear {g : ℝ} (hg : g ≠ 0) : (equalRankTwoShear g).rank = 2 := by
  have hne : equalRankTwoShear g ≠ 0 := fun h0 ↦ hg (by simpa using congrFun (congrFun h0 0) 1)
  have h12 := rank_eq_one_or_two_of_isPureShear (isPureShear_equalRankTwoShear g) hne
  have hge2 : 2 ≤ (equalRankTwoShear g).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨Fin.castSucc, Fin.castSucc_injective 2⟩, ⟨Fin.succ, Fin.succ_injective 2⟩, ?_⟩
    rw [Matrix.det_fin_two]; simpa using mul_ne_zero hg hg
  omega

/-- For `g ≠ 0`, `rankOneDefect (equalRankTwoShear g) = 1 / 2`, attaining the singular-tensor
upper bound. -/
theorem rankOneDefect_equalRankTwoShear {g : ℝ} (hg : g ≠ 0) :
    rankOneDefect (equalRankTwoShear g) = 1 / 2 := by
  let s : ℝ := if 0 ≤ g then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : |g| * s = g := by
    dsimp [s]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, mul_one, neg_neg]
  let V_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, s, 0], ![0, 0, s], ![1, 0, 0]]
  have hV_mem : V_mat ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_mat, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [hs_sq]
  have hsvd : equalRankTwoShear g =
      ((1 : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.diagonal (fun i : Fin 3 ↦ (![|g|, |g|, 0] i : ℝ)) *
        (⟨V_mat, hV_mem⟩ : Matrix.unitaryGroup (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_mat, Matrix.mul_apply, Fin.sum_univ_three, hs_mul]
  have hanti : Antitone ![|g|, |g|, (0 : ℝ)] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hs0 : leadingSingularValue (equalRankTwoShear g) = |g| := by
    rw [leadingSingularValue_def]
    simpa using Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (equalRankTwoShear g) ![|g|, |g|, 0] (fun i ↦ by fin_cases i <;> simp [abs_nonneg])
      hanti 1 ⟨V_mat, hV_mem⟩ hsvd (0 : Fin 3)
  have hmag : gradMagSq (equalRankTwoShear g) = 2 * g ^ 2 := by
    rw [gradMagSq_eq_sum_sq]
    simp only [Fin.sum_univ_three, equalRankTwoShear_apply]; norm_num; ring
  rw [rankOneDefect_def, hs0, sq_abs, hmag]
  field_simp [pow_ne_zero 2 hg]; ring

private lemma sbv_norm_toEuclideanLin_le_frobenius (b : Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin b y‖ ^ 2 ≤ ‖b‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sbv_frobenius_norm_sq_real,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sbv_toEuclideanLin_ofLp]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ b i j) (fun j ↦ y.ofLp j)

/-- For a dressed rank-one sheet `A = g \, \boldsymbol{t} \otimes \boldsymbol{n} + \varepsilon b`
whose sheet `(t, n)` is the leading singular pair of `A` (`g ≠ 0`, unit `t, n, b`,
`b n = 0`, `bᵀ t = 0`, and `|ε| ≤ |g|`), the rank-one defect satisfies the exact ratio
`r_1 / (1 - r_1) = (\varepsilon / g)^2`. -/
theorem rankOneDefect_div_one_sub_eq_sq {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} {g ε : ℝ}
    (hg : g ≠ 0) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hb : ‖b‖ = 1)
    (hbn : Matrix.toEuclideanLin b n = 0) (hbt : Matrix.toEuclideanLin bᵀ t = 0)
    (hε : |ε| ≤ |g|) :
    let A := planeShearLayer g t n + ε • b
    rankOneDefect A / (1 - rankOneDefect A) = (ε / g) ^ 2 := by
  dsimp only
  let P := planeShearLayer g t n
  let A := P + ε • b
  have hP_apply : ∀ x : EuclideanSpace ℝ (Fin 3),
      Matrix.toEuclideanLin P x = (g * ⟪n, x⟫_ℝ) • t := fun x ↦ by
    ext i; simp only [P, sbv_toEuclideanLin_ofLp, planeShearLayer_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring
  have hbt_orth : ∀ y : EuclideanSpace ℝ (Fin 3), ⟪t, Matrix.toEuclideanLin b y⟫_ℝ = 0 := fun y ↦ by
    have hadj : ⟪t, Matrix.toEuclideanLin b y⟫_ℝ = ⟪Matrix.toEuclideanLin bᵀ t, y⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sbv_toEuclideanLin_ofLp,
        Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hadj, hbt, inner_zero_left]
  have hmag_A : gradMagSq A = g ^ 2 + ε ^ 2 := by
    have hinner_Pb : ∑ i : Fin 3, ∑ j : Fin 3, P i j * b i j = 0 := by
      have hbt_zero : ∀ j : Fin 3, ∑ i : Fin 3, b i j * t.ofLp i = 0 := fun j ↦ by
        simpa [sbv_toEuclideanLin_ofLp] using congrArg (fun v ↦ v.ofLp j) hbt
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ∑ i : Fin 3, P i j * b i j =
          (g * n.ofLp j) * ∑ i : Fin 3, b i j * t.ofLp i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [P, planeShearLayer_apply]; ring
      rw [hj, hbt_zero j, mul_zero]
    have hP_sq : ∑ i : Fin 3, ∑ j : Fin 3, (P i j) ^ 2 = g ^ 2 := by
      rw [← gradMagSq_eq_sum_sq]; exact gradMagSq_planeShearLayer g ht hn
    have hb_sq : ∑ i : Fin 3, ∑ j : Fin 3, (b i j) ^ 2 = 1 := by
      rw [← sbv_frobenius_norm_sq_real, hb, one_pow]
    rw [gradMagSq_eq_sum_sq]
    have hexp : (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) =
        (∑ i : Fin 3, ∑ j : Fin 3, (P i j) ^ 2) +
          2 * ε * (∑ i : Fin 3, ∑ j : Fin 3, P i j * b i j) +
          ε ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, (b i j) ^ 2) := by
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hexp, hP_sq, hinner_Pb, hb_sq]; ring
  have hs0_A : leadingSingularValue A = |g| := by
    rw [leadingSingularValue_def, Matrix.singularValues_zero_eq_l2OpNorm]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg g) fun x ↦ ?_
      let c : ℝ := ⟪n, x⟫_ℝ; let y : EuclideanSpace ℝ (Fin 3) := x - c • n
      have hny : ⟪n, y⟫_ℝ = 0 := by simp [y, c, inner_sub_right, inner_smul_right, hn]
      have hx_decomp : x = c • n + y := by simp [y]
      have hx_norm : ‖x‖ ^ 2 = c ^ 2 + ‖y‖ ^ 2 := by
        conv_lhs => rw [hx_decomp]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
          inner_smul_left, RCLike.conj_to_real, hny, mul_zero, mul_zero, add_zero]
      have hAx : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A x =
          (g * c) • t + ε • Matrix.toEuclideanLin b y := by
        change Matrix.toEuclideanLin (P + ε • b) x = _
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hP_apply x]
        congr 2; conv_lhs => rw [hx_decomp]; rw [map_add, map_smul, hbn, smul_zero, zero_add]
      have hAx_sq : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A x‖ ^ 2 ≤ (|g| * ‖x‖) ^ 2 := by
        rw [hAx, norm_add_sq_real, inner_smul_left, inner_smul_right, hbt_orth y]
        simp only [mul_zero, add_zero, norm_smul, Real.norm_eq_abs, ht, mul_one, mul_pow, sq_abs]
        have hby := sbv_norm_toEuclideanLin_le_frobenius b y; rw [hb, one_pow, one_mul] at hby
        rw [hx_norm]; nlinarith [sq_le_sq.mpr hε, sq_nonneg ‖y‖]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg g) (norm_nonneg x))).mp hAx_sq
    · have hAn : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A n‖ = |g| * ‖n‖ := by
        change ‖Matrix.toEuclideanLin (P + ε • b) n‖ = |g| * ‖n‖
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hP_apply n, hbn,
          smul_zero, add_zero, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, norm_smul,
          Real.norm_eq_abs, ht]
      have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) n
      rw [hAn, hn, mul_one, mul_one] at hle; exact hle
  change rankOneDefect A / (1 - rankOneDefect A) = (ε / g) ^ 2
  rw [rankOneDefect_def, hs0_A, sq_abs, hmag_A]
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg; have hden : 0 < g ^ 2 + ε ^ 2 := by positivity
  field_simp [hg, hg2.ne', hden.ne']; ring

/-! ### Plane Shear Layer Strain Eigenvalues, Vorticity Alignment, and Viscous Stress -/

/-- The symmetric strain-rate tensor `strainTensor A` is Hermitian over `ℝ`. -/
theorem isHermitian_strainTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : (strainTensor A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_strainTensor A)

private lemma sbv_strainTensor_planeShearLayer_eigenvalues₀_all
    {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : 0 ≤ g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    let hH := isHermitian_strainTensor (planeShearLayer g t n)
    hH.eigenvalues₀ 0 = g / 2 ∧ hH.eigenvalues₀ 1 = 0 ∧ hH.eigenvalues₀ 2 = -g / 2 := by
  dsimp only; let P := planeShearLayer g t n; let S := strainTensor P
  let hH := isHermitian_strainTensor P
  have hS_tr : S.trace = 0 := by
    rw [trace_strainTensor]; exact planeShearLayer_trace_of_ortho g hortho
  have hS_sq_tr : (S ^ 2).trace = g ^ 2 / 2 := by
    have hmag := gradMagSq_planeShearLayer g ht hn
    have hsplit := gradMagSq_eq_half_enstrophy_add_strainSq P
    have hsil := isSilent_iff.mp (isPureShear_planeShearLayer_of_ortho g hortho).isSilent
    have hstr : strainSq P = g ^ 2 / 2 := by linarith
    have hsym : S ^ 2 = Sᵀ * S := by rw [sq, (isSymm_strainTensor P).eq]
    rw [hsym, ← sbv_frobenius_norm_sq_eq_trace, ← strainSq_def, hstr]
  have hS_det : S.det = 0 := by
    rw [Matrix.det_fin_three]; simp only [S, P, strainTensor_apply, planeShearLayer_apply]; ring
  have hS_cp : S.charpoly = (X - C (g / 2)) * (X - C 0) * (X - C (-(g / 2))) := by
    rw [charpoly_eq_cubic_of_trace_eq_zero hS_tr, secondInvariant_def, hS_sq_tr,
      thirdInvariant_def, hS_det]
    rw [show -(1 / 2 : ℝ) * (g ^ 2 / 2) = -(g / 2) * (g / 2) by ring]
    simp only [map_neg, map_mul, map_zero]; ring
  have hroots_rhs : S.charpoly.roots = ({g / 2, 0, -g / 2} : Multiset ℝ) := by
    rw [hS_cp, show -(g / 2) = -g / 2 by ring]; exact sbv_roots_cubic_split (g / 2) 0 (-g / 2)
  have hroots_lhs : S.charpoly.roots =
      ({hH.eigenvalues₀ 0, hH.eigenvalues₀ 1, hH.eigenvalues₀ 2} : Multiset ℝ) := by
    rw [hH.roots_charpoly_eq_eigenvalues₀]
    rw [show (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val = 0 ::ₘ 1 ::ₘ {2} by decide]
    simp
  have heq_m := hroots_lhs.symm.trans hroots_rhs
  have h01 : hH.eigenvalues₀ 1 ≤ hH.eigenvalues₀ 0 :=
    hH.eigenvalues₀_antitone (by decide : (0 : Fin (Fintype.card (Fin 3))) ≤ 1)
  have h12 : hH.eigenvalues₀ 2 ≤ hH.eigenvalues₀ 1 :=
    hH.eigenvalues₀_antitone (by decide : (1 : Fin (Fintype.card (Fin 3))) ≤ 2)
  have he0 : hH.eigenvalues₀ 0 = g / 2 := le_antisymm
    (by
      have hm : hH.eigenvalues₀ 0 ∈ ({g / 2, 0, -g / 2} : Multiset ℝ) := by rw [← heq_m]; simp
      rcases by simpa using hm with h | h | h <;> linarith)
    (by
      have hm : g / 2 ∈ ({hH.eigenvalues₀ 0, hH.eigenvalues₀ 1, hH.eigenvalues₀ 2} :
          Multiset ℝ) := by rw [heq_m]; simp
      rcases by simpa using hm with h | h | h <;> linarith [h01, h12])
  have he2 : hH.eigenvalues₀ 2 = -g / 2 := le_antisymm
    (by
      have hm : -g / 2 ∈ ({hH.eigenvalues₀ 0, hH.eigenvalues₀ 1, hH.eigenvalues₀ 2} :
          Multiset ℝ) := by rw [heq_m]; simp
      rcases by simpa using hm with h | h | h <;> linarith [h01, h12])
    (by
      have hm : hH.eigenvalues₀ 2 ∈ ({g / 2, 0, -g / 2} : Multiset ℝ) := by rw [← heq_m]; simp
      rcases by simpa using hm with h | h | h <;> linarith)
  have hsum : hH.eigenvalues₀ 0 + (hH.eigenvalues₀ 1 + hH.eigenvalues₀ 2) =
      g / 2 + (0 + -g / 2) := by simpa using congrArg Multiset.sum heq_m
  exact ⟨he0, by linarith, he2⟩

/-- Largest principal strain eigenvalue `\lambda_0(s) = g / 2` of an orthogonal plane shear layer
with `0 ≤ g`. -/
theorem eigenvalues₀_strainTensor_planeShearLayer_zero {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : 0 ≤ g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    (isHermitian_strainTensor (planeShearLayer g t n)).eigenvalues₀ 0 = g / 2 :=
  (sbv_strainTensor_planeShearLayer_eigenvalues₀_all hg ht hn hortho).1

/-- Intermediate principal strain eigenvalue `\lambda_1(s) = 0` of an orthogonal plane shear layer
with `0 ≤ g`. -/
theorem eigenvalues₀_strainTensor_planeShearLayer_one {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : 0 ≤ g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    (isHermitian_strainTensor (planeShearLayer g t n)).eigenvalues₀ 1 = 0 :=
  (sbv_strainTensor_planeShearLayer_eigenvalues₀_all hg ht hn hortho).2.1

/-- Smallest principal strain eigenvalue `\lambda_2(s) = -g / 2` of an orthogonal plane shear layer
with `0 ≤ g`. -/
theorem eigenvalues₀_strainTensor_planeShearLayer_two {t n : EuclideanSpace ℝ (Fin 3)} {g : ℝ}
    (hg : 0 ≤ g) (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    (isHermitian_strainTensor (planeShearLayer g t n)).eigenvalues₀ 2 = -g / 2 :=
  (sbv_strainTensor_planeShearLayer_eigenvalues₀_all hg ht hn hortho).2.2

/-- On an orthogonal plane shear layer (`‖t‖ = 1`, `‖n‖ = 1`, `⟪t, n⟫_ℝ = 0`), the vorticity
vector has Euclidean norm `|g|`. -/
theorem norm_vorticityVec_planeShearLayer {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    ‖vorticityVec (planeShearLayer g t n)‖ = |g| := by
  have hmag := gradMagSq_planeShearLayer g ht hn
  have hsplit := gradMagSq_eq_half_enstrophy_add_strainSq (planeShearLayer g t n)
  have hsil := isSilent_iff.mp (isPureShear_planeShearLayer_of_ortho g hortho).isSilent
  have henst : enstrophy (planeShearLayer g t n) = g ^ 2 := by linarith
  rw [enstrophy_def, ← sq_abs g] at henst
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg g)).mp henst

/-- Exact alignment of vorticity with the eigenvalue-`0` principal strain axis on a plane shear
layer: `s \, \boldsymbol{\omega} = 0`. -/
theorem strainTensor_planeShearLayer_vorticityVec_eq_zero (g : ℝ)
    (t n : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (strainTensor (planeShearLayer g t n))
      (vorticityVec (planeShearLayer g t n)) = 0 := by
  ext i; rw [sbv_toEuclideanLin_ofLp, PiLp.zero_apply]
  fin_cases i <;> simp [Fin.sum_univ_three, strainTensor_apply, planeShearLayer_apply] <;> ring

/-- Kinematic viscous traction vector `(2 \nu s_{ij} n_j)_i` transmitted across a surface with
normal `n`. -/
def viscousLayerStress (ν : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * ν) • Matrix.toEuclideanLin (strainTensor A) n
/-- Definitional expansion of `viscousLayerStress`. -/
theorem viscousLayerStress_def (ν : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    viscousLayerStress ν A n = (2 * ν) • Matrix.toEuclideanLin (strainTensor A) n := by rfl
/-- Componentwise evaluation of `viscousLayerStress`. -/
@[simp, grind =]
theorem viscousLayerStress_ofLp (ν : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (viscousLayerStress ν A n).ofLp i = (2 * ν) * ∑ j : Fin 3, strainTensor A i j * n.ofLp j := by
  rw [viscousLayerStress_def, PiLp.smul_apply, smul_eq_mul, sbv_toEuclideanLin_ofLp]

/-- Across an orthogonal plane shear layer (`‖n‖ = 1`, `⟪t, n⟫_ℝ = 0`), the fluctuating viscous
stress equals `(\nu g) \, \boldsymbol{t}`. -/
theorem viscousLayerStress_planeShearLayer {t n : EuclideanSpace ℝ (Fin 3)} (ν g : ℝ)
    (hn : ‖n‖ = 1) (hortho : ⟪t, n⟫_ℝ = 0) :
    viscousLayerStress ν (planeShearLayer g t n) n = (ν * g) • t := by
  have hn_sq : ∑ j : Fin 3, (n.ofLp j) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn; rw [one_pow, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have htn : ∑ j : Fin 3, t.ofLp j * n.ofLp j = 0 := by
    rw [PiLp.inner_apply] at hortho; simpa [RCLike.inner_apply, mul_comm] using hortho
  ext i; rw [viscousLayerStress_ofLp, PiLp.smul_apply, smul_eq_mul]
  have hrow : (2 * ν) * ∑ j : Fin 3, strainTensor (planeShearLayer g t n) i j * n.ofLp j =
      (ν * g * t.ofLp i) * (∑ j : Fin 3, (n.ofLp j) ^ 2) +
        (ν * g * n.ofLp i) * (∑ j : Fin 3, t.ofLp j * n.ofLp j) := by
    simp only [Fin.sum_univ_three, strainTensor_apply, planeShearLayer_apply]; ring
  rw [hrow, hn_sq, htn]; ring

/-- The viscous stress transmitted across an orthogonal plane shear layer (`⟪t, n⟫_ℝ = 0`) has zero
normal component (`\langle 2 \nu s \boldsymbol{n}, \boldsymbol{n} \rangle = 0`), so it is purely
tangential. -/
theorem inner_viscousLayerStress_planeShearLayer_self {t n : EuclideanSpace ℝ (Fin 3)} (ν g : ℝ)
    (hortho : ⟪t, n⟫_ℝ = 0) :
    ⟪viscousLayerStress ν (planeShearLayer g t n) n, n⟫_ℝ = 0 := by
  have htn : ∑ j : Fin 3, t.ofLp j * n.ofLp j = 0 := by
    rw [PiLp.inner_apply] at hortho; simpa [RCLike.inner_apply, mul_comm] using hortho
  have hexp : ⟪viscousLayerStress ν (planeShearLayer g t n) n, n⟫_ℝ =
      (2 * ν * g) * (∑ i : Fin 3, (n.ofLp i) ^ 2) * (∑ j : Fin 3, t.ofLp j * n.ofLp j) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, viscousLayerStress_ofLp, Fin.sum_univ_three,
      strainTensor_apply, planeShearLayer_apply]; ring
  rw [hexp, htn, mul_zero]

/-! ### The Balanced-Vortex Exception and Equilateral Spectrum -/

private lemma sbv_omega_pos_eq :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      (-1 / 2 : ℂ) + (((√3 : ℝ) : ℂ) / 2) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

private lemma sbv_omega_neg_eq :
    Complex.exp (-2 * Real.pi * Complex.I / 3) =
      (-1 / 2 : ℂ) - (((√3 : ℝ) : ℂ) / 2) * Complex.I := by
  have harg : (-2 * Real.pi * Complex.I / 3 : ℂ) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (-(2 * Real.pi / 3)) = -1 / 2 := by
    rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (-(2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

private lemma sbv_sqrt3_sq_complex : (((√3 : ℝ) : ℂ)) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by positivity)

private lemma sbv_equilateral_cubic_factor (z : ℂ) :
    (X - C z) * (X - C (z * Complex.exp (2 * Real.pi * Complex.I / 3))) *
        (X - C (z * Complex.exp (-2 * Real.pi * Complex.I / 3))) =
      X ^ 3 - C (z ^ 3) := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  let ω' := Complex.exp (-2 * Real.pi * Complex.I / 3)
  have hsum1 : 1 + ω + ω' = 0 := by dsimp [ω, ω']; rw [sbv_omega_pos_eq, sbv_omega_neg_eq]; ring
  have hprod : ω * ω' = 1 := by
    dsimp [ω, ω']; rw [sbv_omega_pos_eq, sbv_omega_neg_eq]; ring_nf
    rw [Complex.I_sq, sbv_sqrt3_sq_complex]; ring
  have hsum2 : ω + ω' + ω * ω' = 0 := by linear_combination hsum1 + hprod
  change (X - C z) * (X - C (z * ω)) * (X - C (z * ω')) = X ^ 3 - C (z ^ 3)
  have hc1 : z + z * ω + z * ω' = 0 := by linear_combination z * hsum1
  have hc2 : z * (z * ω) + z * (z * ω') + (z * ω) * (z * ω') = 0 := by
    linear_combination z ^ 2 * hsum2
  have hc3 : z * (z * ω) * (z * ω') = z ^ 3 := by linear_combination z ^ 3 * hprod
  have hexp : (X - C z) * (X - C (z * ω)) * (X - C (z * ω')) =
      X ^ 3 - C (z + z * ω + z * ω') * X ^ 2 +
        C (z * (z * ω) + z * (z * ω') + (z * ω) * (z * ω')) * X -
        C (z * (z * ω) * (z * ω')) := by simp only [map_add, map_mul]; ring
  rw [hexp, hc1, hc2, hc3]; simp

private lemma sbv_roots_X_pow_three_sub_C (z : ℂ) :
    (X ^ 3 - C (z ^ 3) : ℂ[X]).roots = equilateralMultiset z := by
  rw [← sbv_equilateral_cubic_factor z, equilateralMultiset_def]; exact sbv_roots_cubic_split z _ _

private lemma sbv_equilateral_sum_sq (z : ℂ) :
    ((equilateralMultiset z).map (· ^ 2)).sum = 0 := by
  rw [equilateralMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, sbv_omega_pos_eq, sbv_omega_neg_eq]
  ring_nf; rw [Complex.I_sq, sbv_sqrt3_sq_complex]; ring

private lemma sbv_equilateral_sum_norm_sq (z : ℂ) :
    ((equilateralMultiset z).map (fun w : ℂ ↦ ‖w‖ ^ 2)).sum = 3 * ‖z‖ ^ 2 := by
  have hnorm_pos : ‖Complex.exp (2 * Real.pi * Complex.I / 3)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_neg : ‖Complex.exp (-2 * Real.pi * Complex.I / 3)‖ = 1 := by
    rw [show (-2 * Real.pi * Complex.I / 3 : ℂ) = ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [equilateralMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, norm_mul, hnorm_pos, hnorm_neg, mul_one]; ring

private lemma sbv_equilateral_prod (z : ℂ) : (equilateralMultiset z).prod = z ^ 3 := by
  rw [equilateralMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
    sbv_omega_pos_eq, sbv_omega_neg_eq]
  ring_nf; rw [Complex.I_sq, sbv_sqrt3_sq_complex]; ring

/-- For a trace-free `3 × 3` real tensor `A`, exact enstrophy–strain cancellation (`IsSilent A`)
holds if and only if its eigenvalue multiset is equilateral with a real scale parameter `lam0`:
`\{\lambda_0, \lambda_0 e^{2\pi i / 3}, \lambda_0 e^{-2\pi i / 3}\}`. -/
theorem isSilent_iff_equilateralMultiset {A : Matrix (Fin 3) (Fin 3) ℝ} (htr : A.trace = 0) :
    IsSilent A ↔ ∃ lam0 : ℝ, eigenvalueMultiset A = equilateralMultiset (lam0 : ℂ) := by
  constructor
  · intro hsil
    have hQ0 : secondInvariant A = 0 := isSilent_iff_secondInvariant_eq_zero.mp hsil
    obtain ⟨lam0, hlam0⟩ := sbv_exists_real_root_charpoly A
    have hroot := Polynomial.isRoot_of_mem_roots hlam0
    rw [charpoly_eq_cubic_of_trace_eq_zero htr, hQ0] at hroot
    have hR : thirdInvariant A = -(lam0 ^ 3) := by
      simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_mul, eval_X, eval_C, zero_mul,
        add_zero] at hroot; linarith
    refine ⟨lam0, ?_⟩
    rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero htr, hQ0, hR]
    have hpoly : (X ^ 3 + C ((0 : ℝ) : ℂ) * X + C ((-(lam0 ^ 3) : ℝ) : ℂ) : ℂ[X]) =
        X ^ 3 - C ((lam0 : ℂ) ^ 3) := by push_cast; simp [sub_eq_add_neg]
    rw [hpoly, sbv_roots_X_pow_three_sub_C]
  · rintro ⟨lam0, heig⟩; rw [isSilent_iff]
    have hcoe := half_enstrophy_sub_strainSq_coe_eq_neg_sum_eigenvalue_sq A
    rw [heig, sbv_equilateral_sum_sq, neg_zero] at hcoe; exact Complex.ofReal_injective hcoe

/-- Complex-parameter characterization of silence for a trace-free `3 × 3` real tensor `A`:
`IsSilent A` holds if and only if `eigenvalueMultiset A = equilateralMultiset lam0` for some
`lam0 : ℂ`. -/
theorem isSilent_iff_equilateralMultiset_complex {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) :
    IsSilent A ↔ ∃ lam0 : ℂ, eigenvalueMultiset A = equilateralMultiset lam0 := by
  refine ⟨fun hsil ↦ ?_, ?_⟩
  · obtain ⟨lam0, heig⟩ := (isSilent_iff_equilateralMultiset htr).mp hsil; exact ⟨(lam0 : ℂ), heig⟩
  · rintro ⟨lam0, heig⟩; rw [isSilent_iff]
    have hcoe := half_enstrophy_sub_strainSq_coe_eq_neg_sum_eigenvalue_sq A
    rw [heig, sbv_equilateral_sum_sq, neg_zero] at hcoe; exact Complex.ofReal_injective hcoe

/-- For a trace-free `3 × 3` real tensor `A`, `cancellationDefect A = 0` (`\chi = 0`) holds if and
only if its eigenvalue multiset is equilateral. -/
theorem cancellationDefect_eq_zero_iff_equilateralMultiset {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) :
    cancellationDefect A = 0 ↔
      ∃ lam0 : ℝ, eigenvalueMultiset A = equilateralMultiset (lam0 : ℂ) := by
  rw [← isSilent_iff_equilateralMultiset htr, cancellationDefect_def, isSilent_iff]
  by_cases hA : A = 0
  · subst hA; simp [enstrophy_def, vorticityVec_def, strainSq_def, strainTensor_def]
  · rw [div_eq_zero_iff, or_iff_left (mt gradMagSq_eq_zero_iff.mp hA), abs_eq_zero]

private lemma sbv_three_rpow_neg_three_halves_sq : ((3 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = 1 / 27 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]; norm_num

private lemma sbv_three_rpow_neg_three_halves_eq : (3 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (3 * √3) := by
  refine (sq_eq_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).mp ?_
  rw [sbv_three_rpow_neg_three_halves_sq, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; norm_num

private lemma sbv_am_gm_three_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
  let s : ℝ := (u + v + w) / 3
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h1 : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have h2 : 4 * (w * s) ≤ (w + s) ^ 2 := by nlinarith [sq_nonneg (w - s)]
  have h3 : 16 * (u * v * w * s) ≤ ((u + v) * (w + s)) ^ 2 := by
    nlinarith [mul_le_mul h1 h2 (mul_nonneg (by positivity) (mul_nonneg hw hs)) (sq_nonneg (u + v))]
  have h4 : 4 * ((u + v) * (w + s)) ≤ (u + v + w + s) ^ 2 := by
    nlinarith [sq_nonneg ((u + v) - (w + s))]
  have h4_sq : 16 * ((u + v) * (w + s)) ^ 2 ≤ (u + v + w + s) ^ 4 := by
    have hnn : 0 ≤ 4 * ((u + v) * (w + s)) := mul_nonneg (by positivity)
      (mul_nonneg (add_nonneg hu hv) (add_nonneg hw hs))
    nlinarith [mul_le_mul h4 h4 hnn (sq_nonneg (u + v + w + s))]
  rw [show u + v + w + s = 4 * s by dsimp [s]; ring] at h4_sq
  have hcomb : 256 * (u * v * w * s) ≤ 256 * s ^ 4 := by linarith
  by_cases hs0 : s = 0
  · have hu0 : u = 0 := by dsimp [s] at hs0; linarith
    rw [hu0, zero_mul, zero_mul, mul_zero, zero_add]; positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hle : u * v * w ≤ s ^ 3 := by nlinarith
    dsimp [s] at hle; linarith

/-- Universal corner bound on the normalized third invariant:
`|\hat{r}| ≤ 3^{-3/2}` for every `3 × 3` real tensor `A`. -/
theorem abs_normThirdInvariant_le_three_rpow_neg_three_halves (A : Matrix (Fin 3) (Fin 3) ℝ) :
    |normThirdInvariant A| ≤ (3 : ℝ) ^ (-(3 : ℝ) / 2) := by
  by_cases hA : A = 0
  · subst hA
    rw [normThirdInvariant_def, thirdInvariant_def, Matrix.det_zero, neg_zero, zero_div, abs_zero]
    exact Real.rpow_nonneg (by positivity) _
  · refine (sq_le_sq₀ (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)).mp ?_
    rw [sbv_three_rpow_neg_three_halves_sq, normThirdInvariant_def, thirdInvariant_def, sq_abs,
      div_pow, neg_sq, ← pow_mul, show 3 * 2 = 6 by rfl,
      show (gradMag A) ^ 6 = (gradMagSq A) ^ 3 by rw [gradMagSq_eq_gradMag_sq]; ring]
    have hpos : 0 < (gradMagSq A) ^ 3 := pow_pos (gradMagSq_pos_iff.mpr hA) 3
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hdet : A.det ^ 2 =
        ∏ i : Fin 3, ((Matrix.toEuclideanLin A).singularValues i) ^ 2 := by
      have hp := congrArg (· ^ 2) (Matrix.prod_singularValues_eq_norm_det A)
      rw [Real.norm_eq_abs, sq_abs, ← Finset.prod_pow] at hp; exact hp.symm
    rw [hdet, gradMagSq_eq_sum_singularValues_sq, Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linarith [sbv_am_gm_three_nonneg
      (sq_nonneg ((Matrix.toEuclideanLin A).singularValues 0))
      (sq_nonneg ((Matrix.toEuclideanLin A).singularValues 1))
      (sq_nonneg ((Matrix.toEuclideanLin A).singularValues 2))]

/-- Balanced-vortex family with arbitrary shearing parameter `s` along `\hat{q} = 0`:
`![![lam0, s, 0], ![0, -lam0 / 2, -(√3 / 2) * lam0], ![0, (√3 / 2) * lam0, -lam0 / 2]]`. -/
def balancedVortexWithShear (lam0 s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![lam0, s, 0], ![0, -lam0 / 2, -(√3 / 2) * lam0], ![0, (√3 / 2) * lam0, -lam0 / 2]]
/-- Definitional expansion of `balancedVortexWithShear`. -/
theorem balancedVortexWithShear_def (lam0 s : ℝ) :
    balancedVortexWithShear lam0 s = Matrix.of ![![lam0, s, 0],
      ![0, -lam0 / 2, -(√3 / 2) * lam0], ![0, (√3 / 2) * lam0, -lam0 / 2]] := by rfl

/-- Shear-free critically strained balanced vortex (`s = 0` member of `balancedVortexWithShear`). -/
def criticallyStrainedVortex (lam0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  balancedVortexWithShear lam0 0
/-- Definitional expansion of `criticallyStrainedVortex`. -/
theorem criticallyStrainedVortex_def (lam0 : ℝ) :
    criticallyStrainedVortex lam0 = balancedVortexWithShear lam0 0 := by rfl
/-- Explicit `3 × 3` matrix form of `criticallyStrainedVortex lam0`. -/
theorem criticallyStrainedVortex_eq_of (lam0 : ℝ) :
    criticallyStrainedVortex lam0 = Matrix.of ![![lam0, 0, 0],
      ![0, -lam0 / 2, -(√3 / 2) * lam0], ![0, (√3 / 2) * lam0, -lam0 / 2]] := by rfl

/-- `balancedVortexWithShear lam0 s` is trace-free for all `lam0, s : ℝ`. -/
@[simp, grind =]
theorem trace_balancedVortexWithShear (lam0 s : ℝ) :
    (balancedVortexWithShear lam0 s).trace = 0 := by
  simp [balancedVortexWithShear_def, Matrix.trace, Fin.sum_univ_three]; ring

/-- `balancedVortexWithShear lam0 s` is silent (`\frac{1}{2}\omega^2 = s^2`) for all `lam0, s`. -/
theorem isSilent_balancedVortexWithShear (lam0 s : ℝ) :
    IsSilent (balancedVortexWithShear lam0 s) := by
  rw [isSilent_iff_trace_sq_eq_zero, sq, Matrix.trace]
  simp only [balancedVortexWithShear_def, Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring_nf; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; ring

/-- `normSecondInvariant (balancedVortexWithShear lam0 s) = 0` for all `lam0, s : ℝ`. -/
@[simp, grind =]
theorem normSecondInvariant_balancedVortexWithShear (lam0 s : ℝ) :
    normSecondInvariant (balancedVortexWithShear lam0 s) = 0 := by
  rw [normSecondInvariant_def,
    isSilent_iff_secondInvariant_eq_zero.mp (isSilent_balancedVortexWithShear lam0 s), zero_div]

/-- Determinant of `balancedVortexWithShear lam0 s` equals `lam0 ^ 3`. -/
@[simp, grind =]
theorem det_balancedVortexWithShear (lam0 s : ℝ) :
    (balancedVortexWithShear lam0 s).det = lam0 ^ 3 := by
  rw [balancedVortexWithShear_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring_nf; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; ring

/-- `balancedVortexWithShear lam0 s` has eigenvalue multiset `equilateralMultiset (lam0 : ℂ)`. -/
theorem eigenvalueMultiset_balancedVortexWithShear (lam0 s : ℝ) :
    eigenvalueMultiset (balancedVortexWithShear lam0 s) = equilateralMultiset (lam0 : ℂ) := by
  have hQ0 := isSilent_iff_secondInvariant_eq_zero.mp (isSilent_balancedVortexWithShear lam0 s)
  rw [eigenvalueMultiset_def,
    charpoly_complexify_eq_cubic_of_trace_eq_zero (trace_balancedVortexWithShear lam0 s), hQ0,
    thirdInvariant_def, det_balancedVortexWithShear]
  rw [show (X ^ 3 + C ((0 : ℝ) : ℂ) * X + C ((-(lam0 ^ 3) : ℝ) : ℂ) : ℂ[X]) =
      X ^ 3 - C ((lam0 : ℂ) ^ 3) by push_cast; simp [sub_eq_add_neg], sbv_roots_X_pow_three_sub_C]

/-- Squared Frobenius norm of `balancedVortexWithShear lam0 s` equals `3 * lam0 ^ 2 + s ^ 2`. -/
theorem gradMagSq_balancedVortexWithShear (lam0 s : ℝ) :
    gradMagSq (balancedVortexWithShear lam0 s) = 3 * lam0 ^ 2 + s ^ 2 := by
  rw [gradMagSq_eq_sum_sq, balancedVortexWithShear_def]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring_nf; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; ring

/-- `balancedVortexWithShear lam0 s` realizes exact shearing content `shearingContentSq = s ^ 2`
along the silent ridge `\hat{q} = 0`. -/
@[simp, grind =]
theorem shearingContentSq_balancedVortexWithShear (lam0 s : ℝ) :
    shearingContentSq (balancedVortexWithShear lam0 s) = s ^ 2 := by
  have hpart := gradMagSq_eq_sum_norm_sq_add_shearingContentSq (balancedVortexWithShear lam0 s)
  rw [gradMagSq_balancedVortexWithShear, eigenvalueMultiset_balancedVortexWithShear,
    sbv_equilateral_sum_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hpart
  linarith

/-- `criticallyStrainedVortex lam0` is trace-free. -/
@[simp, grind =]
theorem trace_criticallyStrainedVortex (lam0 : ℝ) :
    (criticallyStrainedVortex lam0).trace = 0 := trace_balancedVortexWithShear lam0 0

/-- `criticallyStrainedVortex lam0` is silent. -/
theorem isSilent_criticallyStrainedVortex (lam0 : ℝ) :
    IsSilent (criticallyStrainedVortex lam0) := isSilent_balancedVortexWithShear lam0 0

/-- `criticallyStrainedVortex lam0` has equilateral spectrum `equilateralMultiset (lam0 : ℂ)`. -/
theorem eigenvalueMultiset_criticallyStrainedVortex (lam0 : ℝ) :
    eigenvalueMultiset (criticallyStrainedVortex lam0) = equilateralMultiset (lam0 : ℂ) :=
  eigenvalueMultiset_balancedVortexWithShear lam0 0

/-- `criticallyStrainedVortex lam0` is normal (`shearFraction = 0`). -/
@[simp, grind =]
theorem shearFraction_criticallyStrainedVortex (lam0 : ℝ) :
    shearFraction (criticallyStrainedVortex lam0) = 0 := by
  rw [criticallyStrainedVortex_def, shearFraction_def, shearingContentSq_balancedVortexWithShear,
    zero_pow two_ne_zero, zero_div]

/-- For `lam0 ≠ 0`, `criticallyStrainedVortex lam0` attains the corner bound
`|\hat{r}| = 3^{-3/2}`. -/
theorem abs_normThirdInvariant_criticallyStrainedVortex {lam0 : ℝ} (hlam : lam0 ≠ 0) :
    |normThirdInvariant (criticallyStrainedVortex lam0)| = (3 : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hmag_sq : gradMagSq (criticallyStrainedVortex lam0) = 3 * lam0 ^ 2 := by
    simpa [criticallyStrainedVortex_def] using gradMagSq_balancedVortexWithShear lam0 0
  have hmag : gradMag (criticallyStrainedVortex lam0) = √3 * |lam0| := by
    rw [← Real.sqrt_sq (gradMag_nonneg _), ← gradMagSq_eq_gradMag_sq, hmag_sq,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3), Real.sqrt_sq_eq_abs]
  have hal : |lam0| ≠ 0 := abs_ne_zero.mpr hlam
  rw [sbv_three_rpow_neg_three_halves_eq, normThirdInvariant_def, hmag, thirdInvariant_def,
    criticallyStrainedVortex_def, det_balancedVortexWithShear, abs_div, abs_neg, abs_pow,
    abs_of_pos (pow_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (abs_pos.mpr hlam)) 3)]
  rw [show (√3 * |lam0|) ^ 3 = √3 ^ 2 * √3 * |lam0| ^ 3 by ring,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  field_simp [hal]

/-- For `lam0 ≠ 0`, `criticallyStrainedVortex lam0` sits at
`m = (2 / (3 \sqrt{3}))^{2/3}` and `1 - f = 1` in the `(m, 1 - f)` wedge plane. -/
theorem criticallyStrainedVortex_invariantMetric_and_shear {lam0 : ℝ} (hlam : lam0 ≠ 0) :
    invariantMetric (criticallyStrainedVortex lam0) = (2 / (3 * √3)) ^ ((2 : ℝ) / 3) ∧
      1 - shearFraction (criticallyStrainedVortex lam0) = 1 := by
  refine ⟨?_, by rw [shearFraction_criticallyStrainedVortex, sub_zero]⟩
  rw [invariantMetric_def, criticallyStrainedVortex_def,
    normSecondInvariant_balancedVortexWithShear, abs_zero, mul_zero, ← criticallyStrainedVortex_def,
    abs_normThirdInvariant_criticallyStrainedVortex hlam, sbv_three_rpow_neg_three_halves_eq,
    show 2 * (1 / (3 * √3)) = 2 / (3 * √3) by ring]
  exact max_eq_right (Real.rpow_nonneg (by positivity) _)

/-- Along the silent balanced-vortex family (`A ≠ 0`, `A.trace = 0`, `IsSilent A`),
`1 - f = 3 |\hat{r}|^{2/3}`. -/
theorem one_sub_shearFraction_eq_three_mul_abs_normThirdInvariant_rpow
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) (htr : A.trace = 0) (hsil : IsSilent A) :
    1 - shearFraction A = 3 * |normThirdInvariant A| ^ ((2 : ℝ) / 3) := by
  obtain ⟨lam0, heig⟩ := (isSilent_iff_equilateralMultiset htr).mp hsil
  have hmag_pos : 0 < gradMag A := gradMag_pos_iff.mpr hA
  have hdet_coe := prod_eigenvalueMultiset_eq_det A
  rw [heig, sbv_equilateral_prod] at hdet_coe
  have hdet : A.det = lam0 ^ 3 := Complex.ofReal_injective (by simpa using hdet_coe.symm)
  have hr_abs : |normThirdInvariant A| = (|lam0| / gradMag A) ^ 3 := by
    rw [normThirdInvariant_def, thirdInvariant_def, hdet, abs_div, abs_neg, abs_pow,
      abs_of_pos (pow_pos hmag_pos 3), div_pow]
  have hrpow : ((|lam0| / gradMag A) ^ 3) ^ ((2 : ℝ) / 3) = (|lam0| / gradMag A) ^ 2 := by
    have hnn : 0 ≤ |lam0| / gradMag A := div_nonneg (abs_nonneg lam0) hmag_pos.le
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn,
      show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [one_sub_shearFraction_eq hA, heig, sbv_equilateral_sum_norm_sq, Complex.norm_real,
    Real.norm_eq_abs, gradMagSq_eq_gradMag_sq, hr_abs, hrpow, div_pow]; ring

/-- Along the silent balanced-vortex family (`A ≠ 0`, `A.trace = 0`, `IsSilent A`),
`1 - f = 3 \cdot 2^{-2/3} m`. -/
theorem one_sub_shearFraction_eq_balanced_vortex_line
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) (htr : A.trace = 0) (hsil : IsSilent A) :
    1 - shearFraction A = 3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * invariantMetric A := by
  have hq0 : normSecondInvariant A = 0 := by
    rw [normSecondInvariant_def, isSilent_iff_secondInvariant_eq_zero.mp hsil, zero_div]
  have hm : invariantMetric A = (2 * |normThirdInvariant A|) ^ ((2 : ℝ) / 3) := by
    rw [invariantMetric_def, hq0, abs_zero, mul_zero]
    exact max_eq_right (Real.rpow_nonneg (by positivity) _)
  have h2_cancel : (2 : ℝ) ^ (-(2 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  rw [hm, Real.mul_rpow (by positivity) (abs_nonneg _),
    one_sub_shearFraction_eq_three_mul_abs_normThirdInvariant_rpow hA htr hsil]
  linear_combination -3 * |normThirdInvariant A| ^ ((2 : ℝ) / 3) * h2_cancel

end Papers.arxiv_2609_32543
