module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongmin Chae, Usama Saleem, Selin Bac,
   Shaama Mallikarjun Sharada, Urbashi Mitra, "Structured Tensor Approximation from Lateral
   Slice Sampling via Basis and Manifold Priors", arXiv:2608.05463,
   https://arxiv.org/abs/2608.05463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05463.Defs

import Papers.arxiv_2608_05463.TensorAlgebra
import Papers.arxiv_2608_05463.SamplingError
import Papers.arxiv_2608_05463.PerturbationBounds
import Papers.arxiv_2608_05463.TensorToFactor

/-!
# Standing-Hypothesis Non-Vacuity and Headline Refutations (`lem:contraction`, `thm:main`)

Formalizes:
1. `exists_joint_standing_bmta_instance`: a concrete, non-degenerate `2 × 2 × 2` system
   (`m = n = d = l = r₁ = r₂ = 2`) jointly inhabiting every standing assumption of
   `arXiv:2608.05463` (`IsGroundTruthTucker`, compact SVD of `S`, `σ_min²(Ψ U_S) ≥ 1 / √2`,
   `κ ∈ (0, 1]`, `γ (1 + ε₁ σ_min) ≤ 1`, zero errors `E_{Q̂S} = 0`, `E_{CΛ̂_Ω} = 0`, and valid
   step-size intervals under both `max` and `min` upper bounds).
2. `refute_lem_contraction_all_hypotheses`: disproof under standard Lean axioms of Lemma 1
   (`lem:contraction`, `Sections/06-Proof_Sketch.tex:16-24`,
   `Sections/10-Appendix3.tex:287-846`), showing that because `factorDist` is
   `GL(r₁) × GL(r₂)`-invariant while `bmtaStep` is only `O(r₁) × O(r₂)`-equivariant, for every
   `ε₁ ∈ (0, 1)`, every valid step size `η`, every `ρ ∈ (0, 1)`, and every `O(·)` constant `K`,
   there exists an initialization `F̂` satisfying `factorDist F̂ F ≤ ε₁ σ_min` (and `< min 1 σ_min`)
   whose next iterate `bmtaStep ... F̂` violates the contraction inequality.
3. `refute_thm_main_gl_scaling` and `refute_thm_main_stricter_min_stepsize`: disproofs under
   standard Lean axioms of Theorem 1 (`thm:main`, `Sections/05-Analysis.tex:47-88`),
   showing that at `t = 1 > 0` with sampling probability `1 ≥ 1 - δ` (`d = n = 2`), the literal
   `Theorem 1` error bound fails even with zero representation errors, and continues to fail when
   `max` in the step-size condition is tightened to `min` and `4 / 3` is replaced by any constant.

## Source correspondence

* `Sections/05-Analysis.tex`:
  - Theorem 1 (`thm:main`, `L47-L88`) -> `refute_thm_main_gl_scaling`,
    `refute_thm_main_stricter_min_stepsize`.
* `Sections/06-Proof_Sketch.tex`:
  - Lemma 1 (`lem:contraction`, `L16-L24`) -> `refute_lem_contraction_all_hypotheses`.
* `Sections/10-Appendix3.tex`:
  - Proof of Lemma 1 (`prof:lem1`, `L287-L846`) -> `refute_lem_contraction_all_hypotheses`.
-/

public section

namespace Papers.arxiv_2608_05463

open Matrix
open scoped Matrix.Norms.Frobenius

section ReferenceSystem

/-- Diagonal `2 × 2 × 2` symmetric core tensor `G_{i,j,k} = c` if `i = j = k` and `0` otherwise. -/
def fin2DiagCore (c : ℝ) : Tensor3 2 2 2 :=
  fun i j k ↦ if i = j ∧ j = k then c else 0

theorem fin2DiagCore_def (c : ℝ) :
    fin2DiagCore c = fun i j k ↦ if i = j ∧ j = k then c else 0 := by
  unfold fin2DiagCore; rfl

@[simp] theorem fin2DiagCore_apply (c : ℝ) (i j k : Fin 2) :
    fin2DiagCore c i j k = if i = j ∧ j = k then c else 0 := by
  unfold fin2DiagCore; rfl

/-- Non-degenerate `2 × 2 × 2` ground-truth Tucker triple `F_ref = (I₂, I₂, fin2DiagCore (1/2))`
having rank `(2, 2, 2)`, `σ_min = 1/2`, and `γ = 1/2`. -/
noncomputable def refGroundTruth : FactorTriple 2 2 2 2 :=
  ⟨1, 1, fin2DiagCore (1 / 2)⟩

theorem refGroundTruth_def :
    refGroundTruth = ⟨1, 1, fin2DiagCore (1 / 2)⟩ := by
  unfold refGroundTruth; rfl

/-- Canonical enumeration `Fin 2 ≃ Ω` for the full `2`-element lateral slice set `Ω = Finset.univ`
in the `2 × 2 × 2` reference system. -/
def canonSliceEnum {Ω : Finset (Fin 2)}
    (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2) : Fin 2 ≃ Ω where
  toFun i := ⟨i, by
    rw [Finset.eq_univ_of_card Ω (by simpa using (Finset.mem_powersetCard.mp hΩ).2)]
    exact Finset.mem_univ i⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem canonSliceEnum_def {Ω : Finset (Fin 2)}
    (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2) (i : Fin 2) :
    (canonSliceEnum hΩ i).1 = i := by
  unfold canonSliceEnum; rfl

/-- Canonical `4 × 2` orthonormal column basis `e₀ ⊗ e₀, e₁ ⊗ e₁` capturing the diagonal support
of `unfold1 (fin2DiagCore c)` and `unfold2 (fin2DiagCore c)`. -/
private def refColEmb : Matrix (Fin (2 * 2)) (Fin 2) ℝ :=
  Matrix.of fun col j ↦ if finProdFinEquiv.symm col = (j, j) then 1 else 0

private lemma refColEmb_isOrthonormalCols : refColEmb.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hL : (∑ k : Fin (2 * 2), refColEmbᵀ i k * refColEmb k j) =
      ∑ p : Fin 2 × Fin 2,
        (if p = (i, i) then (1 : ℝ) else 0) * (if p = (j, j) then 1 else 0) := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [refColEmb, Matrix.transpose_apply]
  rw [hL, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

private lemma unfold1_fin2DiagCore (c : ℝ) :
    unfold1 (fin2DiagCore c) = (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * refColEmbᵀ := by
  ext i col
  rw [unfold1_apply, fin2DiagCore_apply, Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.transpose_apply, refColEmb,
    Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · have heq : (i = (finProdFinEquiv.symm col).1 ∧
        (finProdFinEquiv.symm col).1 = (finProdFinEquiv.symm col).2) ↔
        finProdFinEquiv.symm col = (i, i) := by
      rw [Prod.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (h1.trans h2).symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1.trans h2.symm⟩⟩
    by_cases h : finProdFinEquiv.symm col = (i, i) <;> simp [heq, h]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma unfold2_fin2DiagCore (c : ℝ) :
    unfold2 (fin2DiagCore c) = unfold1 (fin2DiagCore c) := by
  ext i col
  simp only [unfold2_apply, unfold1_apply, fin2DiagCore_apply]
  rcases finProdFinEquiv.symm col with ⟨a, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp

private lemma unfold3_fin2DiagCore (c : ℝ) :
    unfold3 (fin2DiagCore c) = unfold1 (fin2DiagCore c) := by
  ext i col
  simp only [unfold3_apply, unfold1_apply, fin2DiagCore_apply]
  rcases finProdFinEquiv.symm col with ⟨a, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp

private lemma singularValue_fin2_diag_const {c : ℝ} (hc : 0 ≤ c) (k : Fin 2) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValue k.1 = c := by
  have hdiag : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ : Fin 2 ↦ c) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa [Real.norm_eq_abs, abs_of_nonneg hc] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun _ : Fin 2 ↦ c) (Equiv.refl (Fin 2)) (fun _ _ _ ↦ le_rfl) k

private lemma singularValue_fin2_diag_const_pos {c : ℝ} (hc : 0 < c) (k : Fin 2) :
    0 < (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValue k.1 := by
  rw [singularValue_fin2_diag_const hc.le k]
  exact hc

private lemma symTuckerProd_diag_one (d₁ d₂ c : ℝ) :
    symTuckerProd (d₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (d₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fin2DiagCore c) =
      fin2DiagCore (d₁ ^ 2 * d₂ * c) := by
  ext i₁ i₂ i₃
  rw [symTuckerProd_apply, tuckerProd3_apply, fin2DiagCore_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
  all_goals simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, fin2DiagCore_apply]
  all_goals ring

private lemma fin2DiagCore_add (a b : ℝ) :
    fin2DiagCore a + fin2DiagCore b = fin2DiagCore (a + b) := by
  ext i j k; simp only [Pi.add_apply, fin2DiagCore_apply]; split_ifs <;> ring

private lemma fin2DiagCore_sub (a b : ℝ) :
    fin2DiagCore a - fin2DiagCore b = fin2DiagCore (a - b) := by
  ext i j k; simp only [Pi.sub_apply, fin2DiagCore_apply]; split_ifs <;> ring

private lemma fin2DiagCore_smul (a c : ℝ) :
    a • fin2DiagCore c = fin2DiagCore (a * c) := by
  ext i j k; simp only [Pi.smul_apply, smul_eq_mul, fin2DiagCore_apply]; split_ifs <;> ring

private lemma tensorFrobNorm_fin2DiagCore (c : ℝ) :
    tensorFrobNorm (fin2DiagCore c) = Real.sqrt 2 * |c| := by
  rw [tensorFrobNorm_def, tensorFrobInner_def]
  have hsum : (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2,
      fin2DiagCore c i₁ i₂ i₃ * fin2DiagCore c i₁ i₂ i₃) = 2 * c ^ 2 := by
    simp only [Fin.sum_univ_two, fin2DiagCore_apply]
    norm_num; ring
  rw [hsum, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

private lemma refGroundTruth_tensor :
    refGroundTruth.tensor = fin2DiagCore (1 / 2) := by
  rw [FactorTriple.tensor_def, refGroundTruth_def]
  have h := symTuckerProd_diag_one 1 1 (1 / 2)
  simpa using h

private lemma isGroundTruthTucker_refGroundTruth :
    IsGroundTruthTucker refGroundTruth := by
  have hu1 : unfold1 refGroundTruth.tensor =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * refColEmbᵀ := by
    rw [refGroundTruth_tensor, unfold1_fin2DiagCore]
  have hu2 : unfold2 refGroundTruth.tensor =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * refColEmbᵀ := by
    rw [refGroundTruth_tensor, unfold2_fin2DiagCore, unfold1_fin2DiagCore]
  have hsv1 : ∀ k : Fin 2, (unfold1 refGroundTruth.tensor).singularValue k.1 = 1 / 2 := fun k ↦ by
    rw [hu1, refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) k
  have hsv2 : ∀ k : Fin 2, (unfold2 refGroundTruth.tensor).singularValue k.1 = 1 / 2 := fun k ↦ by
    rw [hu2, refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) k
  have hrk1 : (unfold1 refGroundTruth.tensor).rank = 2 := by
    have hpos : 1 < (unfold1 refGroundTruth.tensor).rank := by
      refine (Matrix.singularValue_pos_iff _ 1).mp ?_
      rw [show (1 : ℕ) = (⟨1, by decide⟩ : Fin 2).1 from rfl, hsv1]
      norm_num
    have hle : (unfold1 refGroundTruth.tensor).rank ≤ 2 := by
      simpa using (unfold1 refGroundTruth.tensor).rank_le_height
    omega
  have hrk2 : (unfold2 refGroundTruth.tensor).rank = 2 := by
    have hpos : 1 < (unfold2 refGroundTruth.tensor).rank := by
      refine (Matrix.singularValue_pos_iff _ 1).mp ?_
      rw [show (1 : ℕ) = (⟨1, by decide⟩ : Fin 2).1 from rfl, hsv2]
      norm_num
    have hle : (unfold2 refGroundTruth.tensor).rank ≤ 2 := by
      simpa using (unfold2 refGroundTruth.tensor).rank_le_height
    omega
  have hgram : unfold1 (fin2DiagCore (1 / 2)) * (unfold1 (fin2DiagCore (1 / 2)))ᵀ =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ) ^ 2) := by
    rw [unfold1_fin2DiagCore, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc refColEmbᵀ, Matrix.isOrthonormalCols_iff.mp refColEmb_isOrthonormalCols,
      Matrix.one_mul]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [isGroundTruthTucker_def, refGroundTruth_def]
  refine ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, ?_, hrk1, hrk2, ?_, ?_⟩
  · intro j₁ j₂ j₃
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp
  · refine hgram.trans ?_
    congr 1; funext i; rw [← refGroundTruth_def, hsv1 i]
  · rw [unfold2_fin2DiagCore]
    refine hgram.trans ?_
    congr 1; funext i; rw [← refGroundTruth_def, hsv2 i]

private lemma tensorSigmaMin_refGroundTruth :
    tensorSigmaMin refGroundTruth.tensor = 1 / 2 := by
  have hF := isGroundTruthTucker_refGroundTruth
  rw [isGroundTruthTucker_def] at hF
  have hsv1 : (unfold1 refGroundTruth.tensor).singularValue 1 = 1 / 2 := by
    rw [refGroundTruth_tensor, unfold1_fin2DiagCore,
      refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) ⟨1, by decide⟩
  have hsv2 : (unfold2 refGroundTruth.tensor).singularValue 1 = 1 / 2 := by
    rw [refGroundTruth_tensor, unfold2_fin2DiagCore, unfold1_fin2DiagCore,
      refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) ⟨1, by decide⟩
  rw [tensorSigmaMin_def, sigmaMinPos_def, sigmaMinPos_def, hF.2.2.2.1, hF.2.2.2.2.1]
  simp [hsv1, hsv2]

private lemma tensorSigmaMax_refGroundTruth :
    tensorSigmaMax refGroundTruth.tensor = 1 / 2 := by
  have hs1 : Matrix.spectralNorm (unfold1 refGroundTruth.tensor) = 1 / 2 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, refGroundTruth_tensor, unfold1_fin2DiagCore,
      refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) ⟨0, by decide⟩
  have hs2 : Matrix.spectralNorm (unfold2 refGroundTruth.tensor) = 1 / 2 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, refGroundTruth_tensor, unfold2_fin2DiagCore,
      unfold1_fin2DiagCore, refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) ⟨0, by decide⟩
  rw [tensorSigmaMax_def, sigmaMax_def, sigmaMax_def, hs1, hs2, max_self]

private lemma mode2Prod_one_fin2 (X : Tensor3 2 2 2) :
    mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) X = X := by
  ext i₁ j i₃
  simp [mode2Prod_apply, Matrix.one_apply]

private lemma rescaledSliceSamplingMatrix_canon_fin2 {Ω : Finset (Fin 2)}
    (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2) :
    rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [rescaledSliceSamplingMatrix_apply, sliceSamplingMatrix_apply, canonSliceEnum_def]
  have h1 : Real.sqrt (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, one_mul, Matrix.one_apply]

private lemma bmtaStep_diagTriple {α η x₁ x₂ g c_G d₁ d₂ : ℝ}
    (hcG : c_G = g - η * (-(x₁ ^ 2 * x₂) + 2 * x₁ ^ 4 * x₂ ^ 2 * g))
    (hd1 : d₁ = x₁ - η * (c_G * x₁ * x₂ * (2 * c_G * x₁ ^ 2 * x₂ - 1)))
    (hd2 : d₂ = x₂ - η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 * x₂ - 1))) :
    let H := refGroundTruth.tensor
    let F : FactorTriple 2 2 2 2 := ⟨x₁ • 1, x₂ • 1, fin2DiagCore g⟩
    bmtaStep H (1 : Matrix (Fin 2) (Fin 2) ℝ) H (1 : Matrix (Fin 2) (Fin 2) ℝ) α η F =
      ⟨d₁ • 1, d₂ • 1, fin2DiagCore c_G⟩ := by
  dsimp only
  have hM2 : mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) refGroundTruth.tensor =
      fin2DiagCore (1 / 2) := by
    rw [mode2Prod_one_fin2, refGroundTruth_tensor]
  have hgradG : gradG refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
      refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
      (fin2DiagCore g) (x₁ • 1) (x₂ • 1) =
      fin2DiagCore (-(x₁ ^ 2 * x₂) + 2 * x₁ ^ 4 * x₂ ^ 2 * g) := by
    rw [gradG_def, hM2]
    have hsm : (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = x₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp
    have hsm2 : (x₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = x₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp
    have hmm1 : (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * (x₁ • 1) = (x₁ ^ 2) • 1 := by
      rw [hsm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; ring_nf
    have hmm2 : (x₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * (x₂ • 1) = (x₂ ^ 2) • 1 := by
      rw [hsm2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; ring_nf
    rw [hmm1, hmm2, hsm, hsm2]
    have ht1 : tuckerProd3 (fin2DiagCore (1 / 2)) (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (x₂ • 1) (x₁ • 1) = fin2DiagCore (x₁ ^ 2 * x₂ * (1 / 2)) := by
      rw [← symTuckerProd_def]
      exact symTuckerProd_diag_one x₁ x₂ (1 / 2)
    have ht2 : tuckerProd3 (fin2DiagCore g) ((x₁ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((x₂ ^ 2) • 1) ((x₁ ^ 2) • 1) = fin2DiagCore ((x₁ ^ 2) ^ 2 * x₂ ^ 2 * g) := by
      rw [← symTuckerProd_def]
      exact symTuckerProd_diag_one (x₁ ^ 2) (x₂ ^ 2) g
    rw [ht1, ht2, fin2DiagCore_smul, fin2DiagCore_smul, fin2DiagCore_smul,
      fin2DiagCore_add, fin2DiagCore_add]
    congr 1; ring
  have hGnext : fin2DiagCore g - η • gradG refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
      refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
      (fin2DiagCore g) (x₁ • 1) (x₂ • 1) = fin2DiagCore c_G := by
    rw [hgradG, fin2DiagCore_smul, fin2DiagCore_sub, hcG]
  have hkron_smul : ∀ (a b : ℝ),
      kronMat (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (a * b) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) := by
    intro a b
    ext row col
    simp only [kronMat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : row = col
    · subst h; simp
    · have hpair : finProdFinEquiv.symm row ≠ finProdFinEquiv.symm col :=
        fun heq ↦ h (finProdFinEquiv.symm.injective heq)
      by_cases h2 : (finProdFinEquiv.symm row).2 = (finProdFinEquiv.symm col).2
      · have h1 : (finProdFinEquiv.symm row).1 ≠ (finProdFinEquiv.symm col).1 :=
          fun he1 ↦ hpair (Prod.ext he1 h2)
        simp [h, h1]
      · simp [h, h2]
  have hgramEmb : refColEmbᵀ * refColEmb = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.isOrthonormalCols_iff.mp refColEmb_isOrthonormalCols
  have hgradX1 : gradX1 refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
      refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
      (fin2DiagCore c_G) (x₁ • 1) (x₂ • 1) =
      (c_G * x₁ * x₂ * (2 * c_G * x₁ ^ 2 * x₂ - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [gradX1_def]
    dsimp only
    rw [hM2, unfold1_fin2DiagCore, unfold1_fin2DiagCore, hkron_smul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_one, Matrix.one_mul, hgramEmb]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  have hX₁next : (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      η • gradX1 refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
        refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
        (fin2DiagCore c_G) (x₁ • 1) (x₂ • 1) =
      d₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgradX1, smul_smul, ← sub_smul, hd1]
  have hgradX2 : gradX2 refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
      refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
      (fin2DiagCore c_G) (d₁ • 1) (x₂ • 1) =
      (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 * x₂ - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [gradX2_def]
    dsimp only
    rw [hM2, unfold2_fin2DiagCore, unfold2_fin2DiagCore, unfold1_fin2DiagCore,
      unfold1_fin2DiagCore, hkron_smul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_one, Matrix.one_mul, hgramEmb]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  have hX₂next : (x₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      η • gradX2 refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
        refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) α
        (fin2DiagCore c_G) (d₁ • 1) (x₂ • 1) =
      d₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgradX2, smul_smul, ← sub_smul, hd2]
  rw [bmtaStep_def]
  dsimp only
  rw [hGnext, hX₁next, hX₂next]

private lemma gl_scale_mul_fin2 (s : ℝ) (hs : s ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
    (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  constructor <;>
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      simp [hs]

private lemma blowup_algebra {lam η ε₁ c_G d₁ d₂ : ℝ}
    (hlam_ge2 : 2 ≤ lam) (hη_pos : 0 < η) (hε₁_pos : 0 < ε₁)
    (hlam_heps : 2 ≤ η * ε₁ * lam) (hlam_eta : 4 ≤ η * lam)
    (hcG_lb : (η * ε₁ / 2) * lam ^ 2 ≤ c_G)
    (hd1_eq : d₁ = lam * (1 - η * (c_G * (2 * c_G * lam ^ 2 - 1))))
    (hd2_eq : d₂ = 1 - η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 - 1))) :
    3 * lam ^ 8 ≤ -(d₁ ^ 2 * d₂ * c_G) := by
  have hlam_pos : 0 < lam := by linarith
  have hcG_pos : 0 < c_G := lt_of_lt_of_le (by positivity) hcG_lb
  have hlam2_cG : η * ε₁ * lam ^ 4 ≤ 2 * c_G * lam ^ 2 := by
    have :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcG_lb zero_le_two) (sq_nonneg lam)
    linarith
  have hlam4_lb : 16 ≤ η * ε₁ * lam ^ 4 := by
    have hlam3 : 8 ≤ lam ^ 3 := by nlinarith
    have := mul_le_mul hlam_heps hlam3 (by norm_num) (by positivity)
    linarith
  have hcG_lam2_ge : 8 ≤ c_G * lam ^ 2 := by linarith
  have hstep1 : 32 ≤ η * c_G * (2 * c_G * lam ^ 2 - 1) := by
    have h1 : c_G * lam ^ 2 ≤ 2 * c_G * lam ^ 2 - 1 := by linarith
    have h2 : η * c_G * (c_G * lam ^ 2) ≤ η * c_G * (2 * c_G * lam ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsq : ((η * ε₁ / 2) * lam ^ 2) ^ 2 ≤ c_G ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcG_lb 2
    have h3 : (1 / 4 : ℝ) * η ^ 3 * ε₁ ^ 2 * lam ^ 6 ≤ η * c_G * (c_G * lam ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ η * lam ^ 2)
      linarith
    have h4 : 32 ≤ (1 / 4 : ℝ) * η ^ 3 * ε₁ ^ 2 * lam ^ 6 := by
      have hlam3 : 8 ≤ lam ^ 3 := by nlinarith
      have hpow : 4 ≤ (η * ε₁ * lam) ^ 2 := by nlinarith
      have := mul_le_mul (mul_le_mul hlam_eta hpow (by norm_num) (by positivity)) hlam3
        (by norm_num) (by positivity)
      linarith
    linarith
  have hd1_neg : d₁ ≤ -lam := by
    have h2 : 1 - η * (c_G * (2 * c_G * lam ^ 2 - 1)) ≤ -1 := by linarith
    rw [hd1_eq]
    exact (mul_le_mul_of_nonneg_left h2 hlam_pos.le).trans_eq (by ring)
  have hd1_sq : lam ^ 2 ≤ d₁ ^ 2 := by
    have h1 : lam ≤ -d₁ := by linarith
    have h2 := pow_le_pow_left₀ hlam_pos.le h1 2
    linarith [show (-d₁) ^ 2 = d₁ ^ 2 by ring]
  have hcd1_lb : (η * ε₁ / 2) * lam ^ 4 ≤ c_G * d₁ ^ 2 := by
    have h1 : c_G * lam ^ 2 ≤ c_G * d₁ ^ 2 := mul_le_mul_of_nonneg_left hd1_sq hcG_pos.le
    have h2 : (η * ε₁ / 2) * lam ^ 4 ≤ c_G * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcG_lb (sq_nonneg lam)
      linarith
    linarith
  have hcd1_big : 8 ≤ c_G * d₁ ^ 2 := by linarith
  have hd2_ub : 4 * lam ^ 5 ≤ η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 - 1)) := by
    have h1 : c_G * d₁ ^ 2 ≤ 2 * c_G * d₁ ^ 2 - 1 := by linarith
    have hnn : 0 ≤ η * (c_G * d₁ ^ 2) := mul_nonneg hη_pos.le (mul_nonneg hcG_pos.le (sq_nonneg d₁))
    have h2 : η * (c_G * d₁ ^ 2) ^ 2 ≤ η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 - 1)) := by
      have := mul_le_mul_of_nonneg_left h1 hnn
      linarith
    have hsq : ((η * ε₁ / 2) * lam ^ 4) ^ 2 ≤ (c_G * d₁ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcd1_lb 2
    have h3 : (1 / 4 : ℝ) * η ^ 3 * ε₁ ^ 2 * lam ^ 8 ≤ η * (c_G * d₁ ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hη_pos.le
      linarith
    have h4 : 4 * lam ^ 5 ≤ (1 / 4 : ℝ) * η ^ 3 * ε₁ ^ 2 * lam ^ 8 := by
      have hpow : 4 ≤ (η * ε₁ * lam) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul hlam_eta hpow (by norm_num) (by positivity)) (pow_nonneg hlam_pos.le 5)
      linarith
    linarith
  have hneg_d2 : 3 * lam ^ 5 ≤ -d₂ := by
    have hlam5 : 32 ≤ lam ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ lam ^ 5 := pow_le_pow_left₀ zero_le_two hlam_ge2 5
    rw [hd2_eq]; linarith
  have h1 : lam ^ 2 * (3 * lam ^ 5) ≤ d₁ ^ 2 * (-d₂) :=
    mul_le_mul hd1_sq hneg_d2 (by positivity) (by positivity)
  have hneg_d2_nn : 0 ≤ -d₂ := by linarith [pow_pos hlam_pos 5]
  have h2 : (lam ^ 2 * (3 * lam ^ 5)) * ((η * ε₁ / 2) * lam ^ 2) ≤ (d₁ ^ 2 * (-d₂)) * c_G :=
    mul_le_mul h1 hcG_lb (by positivity) (mul_nonneg (sq_nonneg _) hneg_d2_nn)
  have h3 : 3 * lam ^ 8 ≤ (lam ^ 2 * (3 * lam ^ 5)) * ((η * ε₁ / 2) * lam ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlam_heps (by positivity : (0 : ℝ) ≤ 3 * lam ^ 8)
    linarith
  linarith

private lemma gl_blowup_aux {ε₁ η R lam u g0 c_G d₁ d₂ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hη_pos : 0 < η)
    (hlam_ge2 : 2 ≤ lam)
    (hlam_heps : 2 ≤ η * ε₁ * lam) (hlam_eta : 4 ≤ η * lam) (hlam_R : |R| + 1 ≤ lam)
    (hu_eq : u = 1 - ε₁ / 2)
    (hg0_eq : g0 = lam⁻¹ ^ 2 * (u / 2))
    (hcG_eq : c_G = g0 - η * (-(lam ^ 2 * 1) + 2 * lam ^ 4 * 1 ^ 2 * g0))
    (hd1_eq : d₁ = lam - η * (c_G * lam * 1 * (2 * c_G * lam ^ 2 * 1 - 1)))
    (hd2_eq : d₂ = (1 : ℝ) - η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 * 1 - 1))) :
    ∃ Fhat : FactorTriple 2 2 2 2,
      factorDist Fhat refGroundTruth ≤ ε₁ * tensorSigmaMin refGroundTruth.tensor ∧
      factorDist Fhat refGroundTruth < min 1 (tensorSigmaMin refGroundTruth.tensor) ∧
      let Fnext := bmtaStep refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
        refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) η Fhat
      R < tensorFrobNorm (Fnext.tensor - refGroundTruth.tensor) ∧
      R < factorDist Fnext refGroundTruth ∧
      R ^ 2 ≤ factorDistSq Fnext refGroundTruth := by
  have hlam_pos : 0 < lam := by linarith
  have hu_pos : 0 < u := by linarith
  let F_base : FactorTriple 2 2 2 2 := ⟨1, 1, fin2DiagCore (u / 2)⟩
  let Q : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Units.mk (lam • 1) (lam⁻¹ • 1) (gl_scale_mul_fin2 lam hlam_pos.ne').1
      (gl_scale_mul_fin2 lam hlam_pos.ne').2
  let Fhat := groupActFactor Q (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) F_base
  have hFhat_eq : Fhat = ⟨lam • 1, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      fin2DiagCore g0⟩ := by
    simp only [Fhat, groupActFactor_def, F_base, Q, Units.inv_mk, inv_one, Units.val_one,
      Matrix.one_mul]
    have hG := symTuckerProd_diag_one lam⁻¹ 1 (u / 2)
    rw [symTuckerProd_def, one_smul] at hG
    have hlamg0 : lam⁻¹ ^ 2 * 1 * (u / 2) = g0 := by rw [hg0_eq]; ring
    rw [hG, one_smul, hlamg0]
  have hdist_base : factorDist F_base refGroundTruth ≤ Real.sqrt 2 * (ε₁ / 4) := by
    rw [factorDist_def]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (factorDistSq_nonneg F_base refGroundTruth)]
    refine (factorDistSq_le_alignCostSq F_base refGroundTruth 1 1).trans ?_
    rw [alignCostSq_def, groupActFactor_one_one]
    simp only [F_base, refGroundTruth, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, fin2DiagCore_sub]
    rw [tensorFrobNorm_fin2DiagCore, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
    have heq : (u / 2 - 1 / 2) ^ 2 = (ε₁ / 4) ^ 2 := by rw [hu_eq]; ring
    rw [heq, mul_pow, Real.sq_sqrt zero_le_two]
  have hdist_eq : factorDist Fhat refGroundTruth = factorDist F_base refGroundTruth := by
    rw [factorDist_def, factorDist_def, factorDist_groupActFactor]
  have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsmin : tensorSigmaMin refGroundTruth.tensor = 1 / 2 := tensorSigmaMin_refGroundTruth
  have hsmax : tensorSigmaMax refGroundTruth.tensor = 1 / 2 := tensorSigmaMax_refGroundTruth
  have hdist_le : factorDist Fhat refGroundTruth ≤ ε₁ * tensorSigmaMin refGroundTruth.tensor := by
    rw [hdist_eq, hsmin]
    have h1 : Real.sqrt 2 * (ε₁ / 4) < 2 * (ε₁ / 4) :=
      mul_lt_mul_of_pos_right hs2_lt (by positivity)
    linarith
  have hdist_lt :
      factorDist Fhat refGroundTruth < min 1 (tensorSigmaMin refGroundTruth.tensor) := by
    rw [hsmin, show min (1 : ℝ) (1 / 2) = 1 / 2 by norm_num]
    calc factorDist Fhat refGroundTruth
        = factorDist F_base refGroundTruth := hdist_eq
      _ ≤ Real.sqrt 2 * (ε₁ / 4) := hdist_base
      _ < 2 * (ε₁ / 4) := mul_lt_mul_of_pos_right hs2_lt (by positivity)
      _ = ε₁ / 2 := by ring
      _ < 1 / 2 := by linarith
  set Fnext := bmtaStep refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
    refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) η Fhat
  have hFnext_eq : Fnext = ⟨d₁ • 1, d₂ • 1, fin2DiagCore c_G⟩ := by
    dsimp only [Fnext]; rw [hFhat_eq]; exact bmtaStep_diagTriple hcG_eq hd1_eq hd2_eq
  have hcG_lb : (η * ε₁ / 2) * lam ^ 2 ≤ c_G := by
    have hcG_val : c_G = g0 + (η * ε₁ / 2) * lam ^ 2 := by
      rw [hcG_eq, hg0_eq, hu_eq]; field_simp [hlam_pos.ne']; ring
    have hg0_nn : 0 ≤ g0 := by rw [hg0_eq]; positivity
    linarith
  have hprod_lb : 3 * lam ^ 8 ≤ -(d₁ ^ 2 * d₂ * c_G) :=
    blowup_algebra hlam_ge2 hη_pos hε₁_pos hlam_heps hlam_eta hcG_lb
      (by rw [hd1_eq]; ring) (by rw [hd2_eq]; ring)
  have hten_next : Fnext.tensor = fin2DiagCore (d₁ ^ 2 * d₂ * c_G) := by
    rw [hFnext_eq, FactorTriple.tensor_def]
    exact symTuckerProd_diag_one d₁ d₂ c_G
  have hten_norm :
      3 * lam ^ 8 + 1 / 2 ≤ tensorFrobNorm (Fnext.tensor - refGroundTruth.tensor) := by
    rw [hten_next, refGroundTruth_tensor, fin2DiagCore_sub, tensorFrobNorm_fin2DiagCore]
    have hneg : d₁ ^ 2 * d₂ * c_G - 1 / 2 < 0 := by linarith [pow_pos hlam_pos 8]
    rw [abs_of_neg hneg]
    have hs2_ge : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hge : 1 * (3 * lam ^ 8 + 1 / 2) ≤ Real.sqrt 2 * -(d₁ ^ 2 * d₂ * c_G - 1 / 2) :=
      mul_le_mul hs2_ge (by linarith) (by positivity) (Real.sqrt_nonneg 2)
    linarith
  set M : ℝ := |R| + 1
  have hM_ge1 : 1 ≤ M := by have := abs_nonneg R; linarith
  have hM_pos : 0 < M := by linarith
  have hlam4_ge16 : 16 ≤ lam ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ lam ^ 4 := pow_le_pow_left₀ zero_le_two hlam_ge2 4
  have hlam14 : lam ≤ lam ^ 4 := by
    have : 1 ≤ lam ^ 3 := one_le_pow₀ (by linarith); nlinarith
  have hlam24 : lam ^ 2 ≤ lam ^ 4 := by
    have : 1 ≤ lam ^ 2 := one_le_pow₀ (by linarith); nlinarith
  have hlam34 : lam ^ 3 ≤ lam ^ 4 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ lam) (pow_nonneg hlam_pos.le 3)
    linarith
  have hM1 : M ≤ lam ^ 4 := hlam_R.trans hlam14
  have hM2 : M ^ 2 ≤ lam ^ 4 := (pow_le_pow_left₀ hM_pos.le hlam_R 2).trans hlam24
  have hM3 : M ^ 3 ≤ lam ^ 4 := (pow_le_pow_left₀ hM_pos.le hlam_R 3).trans hlam34
  have hM4 : M ^ 4 ≤ lam ^ 4 := pow_le_pow_left₀ hM_pos.le hlam_R 4
  have herr_lt : max (tensorSigmaMax refGroundTruth.tensor) 1 *
      (3 * M + 3 * M ^ 2 + 2 * M ^ 3 + M ^ 4) <
      tensorFrobNorm (Fnext.tensor - refGroundTruth.tensor) := by
    rw [hsmax, show max (1 / 2 : ℝ) 1 = 1 by norm_num, one_mul]
    have h9 : 3 * M + 3 * M ^ 2 + 2 * M ^ 3 + M ^ 4 ≤ 9 * lam ^ 4 := by linarith
    have h48 : 48 * lam ^ 4 ≤ 3 * lam ^ 8 := by
      have := mul_le_mul_of_nonneg_right hlam4_ge16 (by positivity : (0 : ℝ) ≤ 3 * lam ^ 4)
      linarith
    have hlam4_pos : 0 < lam ^ 4 := pow_pos hlam_pos 4
    linarith
  have hinv := factorDist_ge_of_tensor_error isGroundTruthTucker_refGroundTruth hM_pos.le herr_lt
  have hR_lt_M : R < M := by linarith [le_abs_self R]
  have hR_sq_le_M : R ^ 2 ≤ M ^ 2 := by
    have ha : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
    rw [ha]
    exact pow_le_pow_left₀ (abs_nonneg R) (by linarith) 2
  have hM_lt_ten : M < tensorFrobNorm (Fnext.tensor - refGroundTruth.tensor) := by
    rw [hsmax, show max (1 / 2 : ℝ) 1 = 1 by norm_num, one_mul] at herr_lt
    have : M ≤ 3 * M + 3 * M ^ 2 + 2 * M ^ 3 + M ^ 4 := by
      nlinarith [sq_nonneg M, pow_nonneg hM_pos.le 3, pow_nonneg hM_pos.le 4]
    linarith
  exact ⟨Fhat, hdist_le, hdist_lt, hR_lt_M.trans hM_lt_ten, hR_lt_M.trans_le hinv.2,
    hR_sq_le_M.trans hinv.1⟩

private lemma gl_blowup_bmtaStep {ε₁ η : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hη_pos : 0 < η) (R : ℝ) :
    ∃ Fhat : FactorTriple 2 2 2 2,
      factorDist Fhat refGroundTruth ≤ ε₁ * tensorSigmaMin refGroundTruth.tensor ∧
      factorDist Fhat refGroundTruth < min 1 (tensorSigmaMin refGroundTruth.tensor) ∧
      let Fnext := bmtaStep refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
        refGroundTruth.tensor (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) η Fhat
      R < tensorFrobNorm (Fnext.tensor - refGroundTruth.tensor) ∧
      R < factorDist Fnext refGroundTruth ∧
      R ^ 2 ≤ factorDistSq Fnext refGroundTruth := by
  let lam : ℝ := max 2 (max (2 / (η * ε₁)) (max (4 / η) (|R| + 1)))
  have hlam_ge2 : 2 ≤ lam := le_max_left _ _
  have hlam_heps : 2 ≤ η * ε₁ * lam := by
    have h1 : 2 / (η * ε₁) ≤ lam := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (2 / (η * ε₁)) * (η * ε₁) ≤ lam * (η * ε₁) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [div_mul_cancel₀ _ (mul_pos hη_pos hε₁_pos).ne'] at h2
    linarith
  have hlam_eta : 4 ≤ η * lam := by
    have h1 : 4 / η ≤ lam :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : (4 / η) * η ≤ lam * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
    rw [div_mul_cancel₀ _ hη_pos.ne'] at h2
    linarith
  have hlam_R : |R| + 1 ≤ lam :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let u : ℝ := 1 - ε₁ / 2
  let g0 : ℝ := lam⁻¹ ^ 2 * (u / 2)
  let c_G : ℝ := g0 - η * (-(lam ^ 2 * 1) + 2 * lam ^ 4 * 1 ^ 2 * g0)
  let d₁ : ℝ := lam - η * (c_G * lam * 1 * (2 * c_G * lam ^ 2 * 1 - 1))
  let d₂ : ℝ := (1 : ℝ) - η * (c_G * d₁ ^ 2 * (2 * c_G * d₁ ^ 2 * 1 - 1))
  exact gl_blowup_aux hε₁_pos hε₁_lt hη_pos hlam_ge2 hlam_heps hlam_eta hlam_R
    rfl rfl rfl rfl rfl

private lemma sigmaMat1_refGroundTruth_eq :
    sigmaMat1 refGroundTruth = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [sigmaMat1_def, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hsv : (unfold1 refGroundTruth.tensor).singularValue i.1 = 1 / 2 := by
    rw [refGroundTruth_tensor, unfold1_fin2DiagCore,
      refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) i
  split_ifs <;> simp [hsv]

private lemma sigmaMat2_refGroundTruth_eq :
    sigmaMat2 refGroundTruth = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [sigmaMat2_def, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hsv : (unfold2 refGroundTruth.tensor).singularValue i.1 = 1 / 2 := by
    rw [refGroundTruth_tensor, unfold2_fin2DiagCore, unfold1_fin2DiagCore,
      refColEmb_isOrthonormalCols.singularValue_mul_transpose_right]
    exact singularValue_fin2_diag_const (by norm_num) i
  split_ifs <;> simp [hsv]

private lemma sigmaMax_sigmaMat1_refGroundTruth :
    sigmaMax (sigmaMat1 refGroundTruth) = 1 / 2 := by
  rw [sigmaMax_def, ← Matrix.singularValue_zero_eq_spectralNorm, sigmaMat1_refGroundTruth_eq]
  exact singularValue_fin2_diag_const (by norm_num) ⟨0, by decide⟩

private lemma sigmaMax_sigmaMat2_refGroundTruth :
    sigmaMax (sigmaMat2 refGroundTruth) = 1 / 2 := by
  rw [sigmaMax_def, ← Matrix.singularValue_zero_eq_spectralNorm, sigmaMat2_refGroundTruth_eq]
  exact singularValue_fin2_diag_const (by norm_num) ⟨0, by decide⟩

private lemma sigmaMinPos_sigmaMat1_refGroundTruth :
    sigmaMinPos (sigmaMat1 refGroundTruth) = 1 / 2 := by
  have hrk : (sigmaMat1 refGroundTruth).rank = 2 := by
    have hpos : 1 < (sigmaMat1 refGroundTruth).rank := by
      refine (Matrix.singularValue_pos_iff _ 1).mp ?_
      rw [sigmaMat1_refGroundTruth_eq]
      exact singularValue_fin2_diag_const_pos (by norm_num) ⟨1, by decide⟩
    have hle : (sigmaMat1 refGroundTruth).rank ≤ 2 := by
      simpa using (sigmaMat1 refGroundTruth).rank_le_height
    omega
  rw [sigmaMinPos_def, hrk]
  simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one (by decide : 1 ≤ 2), ↓reduceDIte]
  rw [sigmaMat1_refGroundTruth_eq]
  exact singularValue_fin2_diag_const (by norm_num) ⟨1, by decide⟩

private lemma sigmaMinPos_sigmaMat2_refGroundTruth :
    sigmaMinPos (sigmaMat2 refGroundTruth) = 1 / 2 := by
  have hrk : (sigmaMat2 refGroundTruth).rank = 2 := by
    have hpos : 1 < (sigmaMat2 refGroundTruth).rank := by
      refine (Matrix.singularValue_pos_iff _ 1).mp ?_
      rw [sigmaMat2_refGroundTruth_eq]
      exact singularValue_fin2_diag_const_pos (by norm_num) ⟨1, by decide⟩
    have hle : (sigmaMat2 refGroundTruth).rank ≤ 2 := by
      simpa using (sigmaMat2 refGroundTruth).rank_le_height
    omega
  rw [sigmaMinPos_def, hrk]
  simp only [Nat.lt_of_lt_of_le Nat.zero_lt_one (by decide : 1 ≤ 2), ↓reduceDIte]
  rw [sigmaMat2_refGroundTruth_eq]
  exact singularValue_fin2_diag_const (by norm_num) ⟨1, by decide⟩

private lemma multilinearRank_refGroundTruth :
    multilinearRank refGroundTruth.tensor = (2, 2, 2) := by
  have hF := isGroundTruthTucker_refGroundTruth
  rw [isGroundTruthTucker_def] at hF
  have hrk3 : (unfold3 refGroundTruth.tensor).rank = 2 := by
    rw [refGroundTruth_tensor, unfold3_fin2DiagCore, ← refGroundTruth_tensor]
    exact hF.2.2.2.1
  rw [multilinearRank_def, hF.2.2.2.1, hF.2.2.2.2.1, hrk3]

private lemma stepsize_lb_pos_refGroundTruth :
    0 < (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 refGroundTruth) ^ 2)
      (sigmaMinPos (sigmaMat2 refGroundTruth) ^ 2)) := by
  rw [sigmaMinPos_sigmaMat1_refGroundTruth, sigmaMinPos_sigmaMat2_refGroundTruth, min_self]
  have hsqrt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsub : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hsqrt)
  positivity

private lemma stepsize_nonempty_of_le_one_tenth {ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 10) :
    let σmin_mat := min (sigmaMinPos (sigmaMat1 refGroundTruth) ^ 2)
      (sigmaMinPos (sigmaMat2 refGroundTruth) ^ 2)
    let σmax_mat := min (sigmaMax (sigmaMat1 refGroundTruth) ^ 2)
      (sigmaMax (sigmaMat2 refGroundTruth) ^ 2)
    let γ := tensorSigmaMax refGroundTruth.tensor
    let τ := ε₁ * tensorSigmaMin refGroundTruth.tensor
    (1 - 1 / Real.sqrt 2) / (2 * σmin_mat) < (13 / 20 : ℝ) ∧
    (13 / 20 : ℝ) < min (1 / (2 * σmax_mat)) (1 / (1 + γ ^ 2 * (1 + τ) ^ 10)) := by
  dsimp only
  rw [sigmaMinPos_sigmaMat1_refGroundTruth, sigmaMinPos_sigmaMat2_refGroundTruth,
    sigmaMax_sigmaMat1_refGroundTruth, sigmaMax_sigmaMat2_refGroundTruth,
    tensorSigmaMax_refGroundTruth, tensorSigmaMin_refGroundTruth, min_self]
  constructor
  · have hs2 : Real.sqrt 2 < 142 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv : 100 / 142 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [show (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 by norm_num]
    linarith
  · rw [lt_min_iff]
    constructor
    · norm_num
    · have hτ : 0 ≤ ε₁ * (1 / 2) := by positivity
      have hpow : (1 + ε₁ * (1 / 2)) ^ 10 ≤ (21 / 20 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 10
      have hden : 1 + (1 / 2 : ℝ) ^ 2 * (1 + ε₁ * (1 / 2)) ^ 10 < 20 / 13 := by
        have hnum : 1 + (1 / 2 : ℝ) ^ 2 * (21 / 20 : ℝ) ^ 10 < 20 / 13 := by norm_num
        nlinarith
      exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)

private lemma basisCoeffEst_ref_eq (H : Tensor3 2 2 2) :
    basisCoeffEst H (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = H := by
  rw [basisCoeffEst_def, Matrix.pinv_one, Matrix.one_mul, fold2_unfold2, mode2Prod_one_fin2]

private lemma basisCoeffLeastSquares_ref_eq (H : Tensor3 2 2 2) :
    basisCoeffLeastSquares H (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = H := by
  rw [basisCoeffLeastSquares_def, Matrix.mul_one, Matrix.pinv_one, Matrix.one_mul, fold2_unfold2]

private lemma ref_error_term_zero :
    (1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) refGroundTruth.tensor -
        refGroundTruth.tensor) +
      (1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) refGroundTruth.tensor -
        refGroundTruth.tensor) = 0 := by
  rw [mode2Prod_one_fin2, sub_self]
  ext i j
  simp [unfold1_apply]

private lemma sample_complexity_fin2 {ε₂ δ : ℝ} (hε₂ : 0 < ε₂) (hδ : 0 < δ) :
    (2 : ℝ) ^ 2 * (2 : ℝ) / ((2 : ℝ) * (2 : ℝ) + ε₂ * δ * ((2 : ℝ) - 1)) ≤ (2 : ℝ) := by
  have hden : (0 : ℝ) < (2 : ℝ) * (2 : ℝ) + ε₂ * δ * ((2 : ℝ) - 1) := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [mul_pos hε₂ hδ]

private lemma powersetCard_fin2_prob_zero
    (P : { Ω : Finset (Fin 2) // Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 } → Prop)
    [DecidablePred P] (hfail : ∀ Ω, ¬ P Ω) {δ : ℝ} (hδ : δ < 1) :
    (((((Finset.univ : Finset (Fin 2)).powersetCard 2).attach.filter P).card : ℝ) /
      (Nat.choose 2 2 : ℝ)) < 1 - δ := by
  have hempty : ((Finset.univ : Finset (Fin 2)).powersetCard 2).attach.filter P = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun Ω _ ↦ hfail Ω
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  linarith

end ReferenceSystem

section StandingNonVacuity

/-- **Non-vacuity of all standing assumptions (`exists_joint_standing_bmta_instance`)**:
Concrete non-degenerate `2 × 2 × 2` system (`m = n = d = l = r₁ = r₂ = 2`, `multilinearRank =
(2, 2, 2)`) jointly satisfying every standing assumption of `arXiv:2608.05463`:
* `IsGroundTruthTucker refGroundTruth`, positive `σ_min = γ = 1/2`, `ζ = 1`;
* compact SVD `S = U_S Σ_S V_Sᵀ` with orthonormal `U_S, V_S` and invertible `Σ_S`;
* slice sampling matrix `Ψ = rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)` (`d = 2`) with
  `σ_min²(Ψ U_S) ≥ 1/√2`, `κ = 1 ∈ (0, 1]`, and `d ≥ n² l / (n l + ε₂ δ (n - 1))`;
* coincidence `basisCoeffLeastSquares C Psi S = Qhat` of the repaired Eq. (7) least-squares
  estimator and the printed Eq. (7) formula with zero representation errors `E_{Q̂S} = 0` and
  `E_{CΛ̂_Ω} = 0`;
* `γ (1 + ε₁ σ_min) ≤ 1` and step size `η = 13/20` inside BOTH the paper's `max` interval and
  the stricter `min` step-size interval. -/
theorem exists_joint_standing_bmta_instance :
    let F := refGroundTruth
    let H := F.tensor
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U_S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Sigma_S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V_S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Finset (Fin 2) := Finset.univ
    let hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 := by simp [Ω]
    let Psi := rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)
    let C := sampledLateralSlices H Psi
    let Qhat := basisCoeffEst C Psi S
    let Lambda : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let κ : ℝ := 1
    let ε₁ : ℝ := 1 / 10
    let ε₂ : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let η : ℝ := 13 / 20
    IsGroundTruthTucker F ∧
    multilinearRank H = (2, 2, 2) ∧
    0 < tensorSigmaMin H ∧
    S = U_S * Sigma_S * V_Sᵀ ∧
    U_S.IsOrthonormalCols ∧
    V_S.IsOrthonormalCols ∧
    IsUnit Sigma_S ∧
    1 / Real.sqrt 2 ≤ (Matrix.singularValue (Psi * U_S) (2 - 1)) ^ 2 ∧
    0 < κ ∧ κ ≤ 1 ∧
    κ * ‖unfold2 H‖ = ‖U_S * U_Sᵀ * unfold2 H‖ ∧
    basisCoeffLeastSquares C Psi S = Qhat ∧
    mode2Prod S Qhat - H = 0 ∧
    mode2Prod Lambda C - H = 0 ∧
    0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
    0 < ε₁ ∧ ε₁ < 1 ∧ 0 < ε₂ ∧ ε₂ < 1 ∧ 0 < δ ∧ δ < 1 ∧
    ((2 : ℝ) ^ 2 * (2 : ℝ) / ((2 : ℝ) * (2 : ℝ) + ε₂ * δ * ((2 : ℝ) - 1)) ≤ (2 : ℝ)) ∧
    tensorSigmaMax H * (1 + ε₁ * tensorSigmaMin H) ≤ 1 ∧
    (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 F) ^ 2)
      (sigmaMinPos (sigmaMat2 F) ^ 2)) < η ∧
    η < min (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
      (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10)) ∧
    η < max (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
      (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10)) := by
  dsimp only
  have hΩ : (Finset.univ : Finset (Fin 2)) ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2 := by
    simp
  have hPsi : rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := rescaledSliceSamplingMatrix_canon_fin2 hΩ
  have hC : sampledLateralSlices refGroundTruth.tensor
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ)) = refGroundTruth.tensor := by
    rw [hPsi, sampledLateralSlices_def, Matrix.one_mul, fold2_unfold2]
  have hQ : basisCoeffEst (sampledLateralSlices refGroundTruth.tensor
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ)))
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = refGroundTruth.tensor := by
    rw [hC, hPsi]; exact basisCoeffEst_ref_eq _
  have hQls : basisCoeffLeastSquares (sampledLateralSlices refGroundTruth.tensor
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ)))
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = refGroundTruth.tensor := by
    rw [hC, hPsi]; exact basisCoeffLeastSquares_ref_eq _
  have hsv_psi : (Matrix.singularValue
      (rescaledSliceSamplingMatrix Finset.univ (canonSliceEnum hΩ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) (2 - 1)) ^ 2 = 1 := by
    rw [hPsi, Matrix.one_mul]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).singularValue (2 - 1) = 1 := by
      simpa using singularValue_fin2_diag_const (c := 1) zero_le_one ⟨1, by decide⟩
    rw [h1, one_pow]
  have hs2 : 1 / Real.sqrt 2 ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsteps := stepsize_nonempty_of_le_one_tenth (ε₁ := 1 / 10) (by norm_num) le_rfl
  dsimp only at hsteps
  refine ⟨isGroundTruthTucker_refGroundTruth, multilinearRank_refGroundTruth, ?_,
    by simp, Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, isUnit_one,
    ?_, zero_lt_one, le_rfl, by simp, hQls.trans hQ.symm, ?_, ?_,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    sample_complexity_fin2 (by norm_num) (by norm_num), ?_, hsteps.1, hsteps.2,
    hsteps.2.trans_le (le_trans (min_le_left _ _) (le_max_left _ _))⟩
  · rw [tensorSigmaMin_refGroundTruth]; norm_num
  · rw [hsv_psi]; exact hs2
  · rw [hQ, mode2Prod_one_fin2, sub_self]
  · rw [hC, mode2Prod_one_fin2, sub_self]
  · rw [tensorSigmaMax_refGroundTruth, tensorSigmaMin_refGroundTruth]; norm_num

end StandingNonVacuity

section HeadlineRefutations

/-- **Refutation of Lemma 1 (`lem:contraction`,
`Sections/06-Proof_Sketch.tex:16-24`, `Sections/10-Appendix3.tex:287-846`) under standard Lean
axioms**:
On the ground-truth system `F = refGroundTruth` (`Q̂ = H`, `S = I₂`, `C = H`, `Λ = I₂`,
`α = β = 1/2`), which satisfies every standing assumption with zero basis and interpolation
errors, for EVERY `ε₁ ∈ (0, 1)`, EVERY step size `η` in Lemma 1's `max` interval, EVERY
contraction rate `ρ ∈ (0, 1)`, and EVERY `O(·)` constant `K : ℝ`, there exists an initial
factor triple `F̂` satisfying `factorDist F̂ F ≤ ε₁ σ_min` (and `< min 1 σ_min`) such that one
step `F_next = bmtaStep ... F̂` violates Lemma 1 (`factorDistSq F_next F > ρ factorDistSq F̂ F +
K (ε₁² + ‖α E_{Q̂S,(1)} + β E_{CΛ̂_Ω,(1)}‖_F²)`). -/
theorem refute_lem_contraction_all_hypotheses :
    let F := refGroundTruth
    let H := F.tensor
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C := H
    let Qhat := H
    let Lambda : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ < 1 →
    tensorSigmaMax H * (1 + ε₁ * tensorSigmaMin H) ≤ 1 →
    ∀ {η : ℝ},
      (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 F) ^ 2)
        (sigmaMinPos (sigmaMat2 F) ^ 2)) < η →
      η < max (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
        (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10)) →
    ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
    ∀ (K : ℝ),
      ∃ Fhat : FactorTriple 2 2 2 2,
        factorDist Fhat F ≤ ε₁ * tensorSigmaMin H ∧
        factorDist Fhat F < min 1 (tensorSigmaMin H) ∧
        let Fnext := bmtaStep Qhat S C Lambda α η Fhat
        ρ * factorDistSq Fhat F + K * (ε₁ ^ 2 +
          ‖α • unfold1 (mode2Prod S Qhat - H) + β • unfold1 (mode2Prod Lambda C - H)‖ ^ 2) <
          factorDistSq Fnext F := by
  dsimp only
  intro ε₁ hε₁_pos hε₁_lt _ η hη_lb _ ρ hρ_pos _ K
  have hη_pos : 0 < η := lt_trans stepsize_lb_pos_refGroundTruth hη_lb
  set B : ℝ := max (ρ * (ε₁ * (1 / 2)) ^ 2 + K * ε₁ ^ 2) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  set R : ℝ := Real.sqrt B + 1
  have hB_lt : B < R ^ 2 := by
    have h0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt hB_nn]
  obtain ⟨Fhat, hdist_le, hdist_lt, _, _, hdistSq_ge⟩ :=
    gl_blowup_bmtaStep hε₁_pos hε₁_lt hη_pos R
  refine ⟨Fhat, hdist_le, hdist_lt, ?_⟩
  have hdistSq_le : factorDistSq Fhat refGroundTruth ≤ (ε₁ * (1 / 2)) ^ 2 := by
    rw [← tensorSigmaMin_refGroundTruth]
    have h1 := pow_le_pow_left₀ (factorDist_nonneg Fhat refGroundTruth) hdist_le 2
    rwa [factorDist_def, Real.sq_sqrt (factorDistSq_nonneg Fhat refGroundTruth)] at h1
  have hrhs1 : ρ * factorDistSq Fhat refGroundTruth ≤ ρ * (ε₁ * (1 / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hdistSq_le hρ_pos.le
  rw [ref_error_term_zero, norm_zero, zero_pow two_ne_zero, add_zero]
  have hB_ge : ρ * (ε₁ * (1 / 2)) ^ 2 + K * ε₁ ^ 2 ≤ B := le_max_left _ _
  linarith

/-- **Refutation of Theorem 1 (`thm:main`, `Sections/05-Analysis.tex:47-88`)
under standard Lean axioms**:
On the `2 × 2 × 2` system `F = refGroundTruth` (`n = d = l = 2`, `S = I₂`, uniform random
sampling over `Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2`), every `0 < ε₁, ε₂, δ < 1`
with `γ (1 + ε₁ σ_min) ≤ 1`, every `η` in Theorem 1's `max` interval, every `ρ ∈ (0, 1)`, and
every `O(·)` constant `K : ℝ` admit an initialization `F̂₀` with `factorDist F̂₀ F ≤ ε₁ σ_min`
(and `< min 1 σ_min`) such that under the repaired Eq. (7) least-squares estimator
`Q̂_ls = basisCoeffLeastSquares C Ψ S`, at `t = 1 > 0` the deterministic bound fails for every
sample subset `Ω` (with zero representation errors), so the empirical probability of Theorem 1's
inequality holding is `0 < 1 - δ`. -/
theorem refute_thm_main_gl_scaling :
    let F := refGroundTruth
    let H := F.tensor
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Lambda : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let ζ := max (tensorSigmaMax H) 1
    ∀ {ε₁ ε₂ δ : ℝ}, 0 < ε₁ → ε₁ < 1 → 0 < ε₂ → ε₂ < 1 → 0 < δ → δ < 1 →
    tensorSigmaMax H * (1 + ε₁ * tensorSigmaMin H) ≤ 1 →
    ∀ {η : ℝ},
      (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 F) ^ 2)
        (sigmaMinPos (sigmaMat2 F) ^ 2)) < η →
      η < max (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
        (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10)) →
    ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
    ∀ (K : ℝ),
      (2 : ℝ) ^ 2 * (2 : ℝ) / ((2 : ℝ) * (2 : ℝ) + ε₂ * δ * ((2 : ℝ) - 1)) ≤ (2 : ℝ) ∧
      ∃ Fhat₀ : FactorTriple 2 2 2 2,
        factorDist Fhat₀ F ≤ ε₁ * tensorSigmaMin H ∧
        factorDist Fhat₀ F < min 1 (tensorSigmaMin H) ∧
        (∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2),
          let Psi := rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)
          let C := sampledLateralSlices H Psi
          let Qhat := basisCoeffLeastSquares C Psi S
          let F₁ := bmtaIterate Qhat S C Lambda α η Fhat₀ 1
          (4 / 3 : ℝ) * (1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ * Real.sqrt ρ * factorDist Fhat₀ F +
            K * (((1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
              (ε₁ + ‖α • unfold1 (mode2Prod S Qhat - H) +
                β • unfold1 (mode2Prod Lambda C - H)‖)) <
            tensorFrobNorm (F₁.tensor - H)) ∧
        ((((Finset.univ : Finset (Fin 2)).powersetCard 2).attach.filter fun Ω ↦
          let Psi := rescaledSliceSamplingMatrix Ω.1 (canonSliceEnum Ω.2)
          let C := sampledLateralSlices H Psi
          let Qhat := basisCoeffLeastSquares C Psi S
          let F₁ := bmtaIterate Qhat S C Lambda α η Fhat₀ 1
          tensorFrobNorm (F₁.tensor - H) ≤
            (4 / 3 : ℝ) * (1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ * Real.sqrt ρ *
              factorDist Fhat₀ F +
            K * (((1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
              (ε₁ + ‖α • unfold1 (mode2Prod S Qhat - H) +
                β • unfold1 (mode2Prod Lambda C - H)‖))).card : ℝ) /
          (Nat.choose 2 2 : ℝ) < 1 - δ := by
  dsimp only
  intro ε₁ ε₂ δ hε₁_pos hε₁_lt hε₂_pos _ hδ_pos hδ_lt _ η hη_lb _ ρ hρ_pos _ K
  have hη_pos : 0 < η := lt_trans stepsize_lb_pos_refGroundTruth hη_lb
  set hsmin := tensorSigmaMin refGroundTruth.tensor
  set hsmax := tensorSigmaMax refGroundTruth.tensor
  set ζ := max hsmax 1
  set tail := ((1 + ε₁ * hsmin) ^ 3 * ζ / Real.sqrt (1 - ρ)) * ε₁
  set R : ℝ := (4 / 3 : ℝ) * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ * (ε₁ * hsmin) +
    max (K * tail) 0
  obtain ⟨Fhat₀, hdist_le, hdist_lt, hten_gt, _, _⟩ :=
    gl_blowup_bmtaStep hε₁_pos hε₁_lt hη_pos R
  have hstep_gt : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2),
      let Psi := rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)
      let C := sampledLateralSlices refGroundTruth.tensor Psi
      let Qhat := basisCoeffLeastSquares C Psi (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let F₁ := bmtaIterate Qhat (1 : Matrix (Fin 2) (Fin 2) ℝ) C
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) η Fhat₀ 1
      (4 / 3 : ℝ) * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ * factorDist Fhat₀ refGroundTruth +
        K * (((1 + ε₁ * hsmin) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
          (ε₁ + ‖(1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) Qhat -
            refGroundTruth.tensor) +
            (1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) C -
            refGroundTruth.tensor)‖)) <
        tensorFrobNorm (F₁.tensor - refGroundTruth.tensor) := by
    intro Ω hΩ
    dsimp only
    rw [rescaledSliceSamplingMatrix_canon_fin2 hΩ, sampledLateralSlices_def, Matrix.one_mul,
      fold2_unfold2, basisCoeffLeastSquares_ref_eq, bmtaIterate_succ, bmtaIterate_zero,
      ref_error_term_zero, norm_zero, add_zero]
    have hcoeff : 0 ≤ (4 / 3 : ℝ) * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ := by
      have hsmin_nn : 0 ≤ hsmin := by
        dsimp [hsmin]; rw [tensorSigmaMin_refGroundTruth]; norm_num
      have hζ_nn : 0 ≤ ζ := le_trans zero_le_one (le_max_right _ _)
      positivity
    have h1 : (4 / 3 : ℝ) * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ *
        factorDist Fhat₀ refGroundTruth ≤
        (4 / 3 : ℝ) * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ * (ε₁ * hsmin) :=
      mul_le_mul_of_nonneg_left hdist_le hcoeff
    have h2 : K * tail ≤ max (K * tail) 0 := le_max_left _ _
    dsimp only [tail] at h2
    dsimp only [R, tail] at hten_gt
    linarith
  refine ⟨sample_complexity_fin2 hε₂_pos hδ_pos, Fhat₀, hdist_le, hdist_lt, hstep_gt, ?_⟩
  exact powersetCard_fin2_prob_zero _ (fun Ω hle ↦ (hstep_gt Ω.1 Ω.2).not_ge hle) hδ_lt

/-- **Stronger robustness refutation**: Even when `max` in Theorem 1's step-size condition
is tightened to the non-empty `min` interval (for `0 < ε₁ ≤ 1/10`, jointly inhabited by `η = 13/20`)
and the printed constant `4/3` in Lemma 2 is replaced by ANY lifting constant `C_lift : ℝ`,
Theorem 1 still fails under standard Lean axioms (`prob = 0 < 1 - δ`) for all `C_lift, K : ℝ`
even under the repaired Eq. (7) least-squares estimator `basisCoeffLeastSquares C Ψ S`. -/
theorem refute_thm_main_stricter_min_stepsize :
    let F := refGroundTruth
    let H := F.tensor
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Lambda : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let ζ := max (tensorSigmaMax H) 1
    ∀ {ε₁ ε₂ δ : ℝ}, 0 < ε₁ → ε₁ ≤ 1 / 10 → 0 < ε₂ → ε₂ < 1 → 0 < δ → δ < 1 →
    (∃ η : ℝ,
      (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 F) ^ 2)
        (sigmaMinPos (sigmaMat2 F) ^ 2)) < η ∧
      η < min (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
        (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10))) ∧
    ∀ {η : ℝ},
      (1 - 1 / Real.sqrt 2) / (2 * min (sigmaMinPos (sigmaMat1 F) ^ 2)
        (sigmaMinPos (sigmaMat2 F) ^ 2)) < η →
      η < min (1 / (2 * min (sigmaMax (sigmaMat1 F) ^ 2) (sigmaMax (sigmaMat2 F) ^ 2)))
        (1 / (1 + tensorSigmaMax H ^ 2 * (1 + ε₁ * tensorSigmaMin H) ^ 10)) →
    ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
    ∀ (C_lift K : ℝ),
      ∃ Fhat₀ : FactorTriple 2 2 2 2,
        factorDist Fhat₀ F ≤ ε₁ * tensorSigmaMin H ∧
        factorDist Fhat₀ F < min 1 (tensorSigmaMin H) ∧
        (∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2),
          let Psi := rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)
          let C := sampledLateralSlices H Psi
          let Qhat := basisCoeffLeastSquares C Psi S
          let F₁ := bmtaIterate Qhat S C Lambda α η Fhat₀ 1
          C_lift * (1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ * Real.sqrt ρ * factorDist Fhat₀ F +
            K * (((1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
              (ε₁ + ‖α • unfold1 (mode2Prod S Qhat - H) +
                β • unfold1 (mode2Prod Lambda C - H)‖)) <
            tensorFrobNorm (F₁.tensor - H)) ∧
        ((((Finset.univ : Finset (Fin 2)).powersetCard 2).attach.filter fun Ω ↦
          let Psi := rescaledSliceSamplingMatrix Ω.1 (canonSliceEnum Ω.2)
          let C := sampledLateralSlices H Psi
          let Qhat := basisCoeffLeastSquares C Psi S
          let F₁ := bmtaIterate Qhat S C Lambda α η Fhat₀ 1
          tensorFrobNorm (F₁.tensor - H) ≤
            C_lift * (1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ * Real.sqrt ρ *
              factorDist Fhat₀ F +
            K * (((1 + ε₁ * tensorSigmaMin H) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
              (ε₁ + ‖α • unfold1 (mode2Prod S Qhat - H) +
                β • unfold1 (mode2Prod Lambda C - H)‖))).card : ℝ) /
          (Nat.choose 2 2 : ℝ) < 1 - δ := by
  dsimp only
  intro ε₁ ε₂ δ hε₁_pos hε₁_le _ _ _ hδ_lt
  refine ⟨⟨13 / 20, stepsize_nonempty_of_le_one_tenth hε₁_pos hε₁_le⟩, ?_⟩
  intro η hη_lb _ ρ hρ_pos _ C_lift K
  have hη_pos : 0 < η := lt_trans stepsize_lb_pos_refGroundTruth hη_lb
  set hsmin := tensorSigmaMin refGroundTruth.tensor
  set hsmax := tensorSigmaMax refGroundTruth.tensor
  set ζ := max hsmax 1
  set tail := ((1 + ε₁ * hsmin) ^ 3 * ζ / Real.sqrt (1 - ρ)) * ε₁
  set front := C_lift * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ
  set R : ℝ := max (front * 0) (front * (ε₁ * hsmin)) + max (K * tail) 0
  have hε₁_lt : ε₁ < 1 := by linarith
  obtain ⟨Fhat₀, hdist_le, hdist_lt, hten_gt, _, _⟩ :=
    gl_blowup_bmtaStep hε₁_pos hε₁_lt hη_pos R
  have hfront_le : front * factorDist Fhat₀ refGroundTruth ≤
      max (front * 0) (front * (ε₁ * hsmin)) := by
    have hnn := factorDist_nonneg Fhat₀ refGroundTruth
    rcases le_total 0 front with hfp | hfn
    · exact le_trans (mul_le_mul_of_nonneg_left hdist_le hfp) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hnn hfn) (le_max_left _ _)
  have hstep_gt : ∀ Ω (hΩ : Ω ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2),
      let Psi := rescaledSliceSamplingMatrix Ω (canonSliceEnum hΩ)
      let C := sampledLateralSlices refGroundTruth.tensor Psi
      let Qhat := basisCoeffLeastSquares C Psi (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let F₁ := bmtaIterate Qhat (1 : Matrix (Fin 2) (Fin 2) ℝ) C
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) η Fhat₀ 1
      C_lift * (1 + ε₁ * hsmin) ^ 3 * ζ * Real.sqrt ρ * factorDist Fhat₀ refGroundTruth +
        K * (((1 + ε₁ * hsmin) ^ 3 * ζ / Real.sqrt (1 - ρ)) *
          (ε₁ + ‖(1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) Qhat -
            refGroundTruth.tensor) +
            (1 / 2 : ℝ) • unfold1 (mode2Prod (1 : Matrix (Fin 2) (Fin 2) ℝ) C -
            refGroundTruth.tensor)‖)) <
        tensorFrobNorm (F₁.tensor - refGroundTruth.tensor) := by
    intro Ω hΩ
    dsimp only
    rw [rescaledSliceSamplingMatrix_canon_fin2 hΩ, sampledLateralSlices_def, Matrix.one_mul,
      fold2_unfold2, basisCoeffLeastSquares_ref_eq, bmtaIterate_succ, bmtaIterate_zero,
      ref_error_term_zero, norm_zero, add_zero]
    have h2 : K * tail ≤ max (K * tail) 0 := le_max_left _ _
    dsimp only [tail, front] at h2 hfront_le
    dsimp only [R, tail, front] at hten_gt
    linarith
  refine ⟨Fhat₀, hdist_le, hdist_lt, hstep_gt, ?_⟩
  exact powersetCard_fin2_prob_zero _ (fun Ω hle ↦ (hstep_gt Ω.1 Ω.2).not_ge hle) hδ_lt

end HeadlineRefutations

end Papers.arxiv_2608_05463

end
