module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_03831.GaussianMatrixNorm
import Papers.arxiv_2604_03831.TermLemmas

/-!
# Main Algorithmic Guarantees (Lemma 2.1, Corollary 2.8, Theorem 1.1, and Section 2.3 K-NN)

Establishes the main algorithmic theorems of *SVD Provably Denoises Nearest Neighbor Data*
(`arXiv:2604.03831`) unconditionally under standard Lean axioms:

* **Lemma 2.1** (`lemma_norm_estimation_first`, `lemma_norm_estimation_second`,
  `lemma_norm_estimation`, `main.tex:188-201`): per-index quadratic norm estimation error
  bound with probability at least `1 - 1 / n²` for all even `n = 2m ≥ 4`, `d ≤ n`, `k ≥ ln n`,
  with the corrected singular-value half hypothesis (`rank (secondHalfData B) = k` for the first
  half and `rank (firstHalfData B) = k` for the second half; see `Counterexamples.lean`).
* **Corollary 2.8** (`corollary_sigma_limit_first`, `corollary_sigma_limit_second`,
  `corollary_sigma_limit`, `main.tex:266-273`): simultaneous `(1 ± ε/3)` squared-distance
  approximation for all `1 ≤ j ≤ n/2` with probability at least `1 - 1 / (2 n)`, holding for
  all `ε > 0` and all even `n = 2m ≥ 4` with the paper's exact constants `240`, `75`, `36`.
* **Theorem 1.1** (`thm_main`, `main.tex:150-155`): with probability at least `1 - 1 / n`,
  Algorithm 1 (`svdNNS`) returns a `(1 + ε)`-approximate nearest neighbor for all even
  `n = 2m ≥ 4`, `d ≤ n`, `k ≥ ln n`, and `0 < ε` satisfying `ε² - ε ≤ 4` (i.e.
  `ε ≤ (1 + √17) / 2`, covering all `0 < ε ≤ 2`; see `Counterexamples.lean` for large `ε`).
* **Section 2.3 K-NN Theorem** (`thm_knn`, `main.tex:319-332`): simultaneous `(1 ± ε/3)`
  squared-distance estimation and `(1 + ε)` nearest-neighbor order preservation across all `n`
  points with probability at least `1 - 1 / n`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section 1: Half-Swap Column Symmetry and Projection Perturbation Helpers -/

section Helpers

private def swapColFun (m : ℕ) (j : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : j.1 < m then ⟨j.1 + m, by omega⟩
  else if h2 : j.1 < 2 * m then ⟨j.1 - m, by omega⟩
  else j

private theorem swapColFun_invol (m : ℕ) (j : Fin (2 * m + 1)) :
    swapColFun m (swapColFun m j) = j := by
  apply Fin.ext
  by_cases h1 : j.1 < m
  · have hnot : ¬ j.1 + m < m := by omega
    have hlt : j.1 + m < 2 * m := by omega
    simp [swapColFun, h1, hnot, hlt]
  · by_cases h2 : j.1 < 2 * m
    · have hlt : j.1 - m < m := by omega
      simp only [swapColFun, h1, h2, ↓reduceDIte, hlt]
      omega
    · simp [swapColFun, h1, h2]

private def swapColEquiv (m : ℕ) : Fin (2 * m + 1) ≃ Fin (2 * m + 1) where
  toFun := swapColFun m
  invFun := swapColFun m
  left_inv := swapColFun_invol m
  right_inv := swapColFun_invol m

private def swapHalfCols {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    Matrix (Fin d) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun i j ↦ M i (swapColEquiv m j)

private theorem swapHalfCols_add {d m : ℕ} (A B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    swapHalfCols (A + B) = swapHalfCols A + swapHalfCols B := by
  ext i j; rfl

private theorem secondHalfData_swapHalfCols {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    secondHalfData (swapHalfCols M) = firstHalfData M := by
  ext i j
  rw [secondHalfData_apply, firstHalfData_apply]
  have hnot : ¬ j.1 + m < m := by omega
  have hlt : j.1 + m < 2 * m := by omega
  simp [swapHalfCols, swapColEquiv, swapColFun, hnot, hlt]

private theorem firstHalf_swapHalfCols {d m : ℕ} (M : Matrix (Fin d) (Fin (2 * m + 1)) ℝ) :
    firstHalf (swapHalfCols M) = secondHalf M := by
  ext i j
  rw [firstHalf_apply, secondHalf_apply]
  by_cases hj : j.1 < m
  · simp [swapHalfCols, swapColEquiv, swapColFun, hj]
  · have hnot1 : ¬ 2 * m < m := by omega
    simp [swapHalfCols, swapColEquiv, swapColFun, hj, hnot1]

private theorem cols_mem_swapHalfCols {d m : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (j : Fin (2 * m + 1)) :
    WithLp.toLp 2 (fun i ↦ swapHalfCols B i j) ∈ V :=
  hV (swapColEquiv m j)

private theorem hasLaw_swapHalfCols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {σ : ℝ} {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ swapHalfCols (C w) p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let e : Fin d × Fin (2 * m + 1) ≃ Fin d × Fin (2 * m + 1) :=
    Equiv.prodCongr (Equiv.refl (Fin d)) (swapColEquiv m)
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v) e.symm
  have hcomp : (fun w (p : Fin d × Fin (2 * m + 1)) ↦ swapHalfCols (C w) p.1 p.2) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm) ∘ (fun w p ↦ C w p.1 p.2) := by
    ext w p
    simp [swapHalfCols, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (MeasurableEquiv.piCongrLeft _ e.symm).measurable.comp_aemeasurable hC.aemeasurable
  · rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.piCongrLeft _ e.symm).measurable.aemeasurable hC.aemeasurable,
      hC.map_eq, hmp.map_eq]

/-- Deterministic Wedin + `sinΘ ≤ 1` bound for the projection difference `P_{U^{(2)}} - P_V`. -/
private theorem proj_sub_opNorm_bounds {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    (C_mat : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {M : ℝ} (hM : spectralOpNorm (secondHalfData C_mat) ≤ M) :
    let U₂ := topLeftSingularSubspace (secondHalfData (B + C_mat)) k hkm
    spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤ 1 ∧
    spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤
      2 * M / kthSingVal (secondHalfData B) k := by
  intro U₂
  set B₂ := secondHalfData B
  set E₂ := secondHalfData C_mat
  have hB2_spec := topSingularSubspacePair_spec B₂ hkm
  have hU_B_eq : topLeftSingularSubspace B₂ k hkm = V :=
    leftSubspace_eq_of_rank_eq hdimV (cols_mem_secondHalfData hV) hrank hB2_spec
  have hsk_pos : 0 < kthSingVal B₂ k := (kthSingVal_pos_iff B₂ hk1).mpr hrank.ge
  have hsk1_zero : kthSingVal B₂ (k + 1) = 0 := kthSingVal_eq_zero_of_rank_lt B₂ (by omega)
  have hgap : kthSingVal B₂ (k + 1) < kthSingVal B₂ k := by linarith
  have hA_pair : IsTopSingularSubspacePair (B₂ + E₂) k U₂
      (topRightSingularSubspace (secondHalfData (B + C_mat)) k hkm) := by
    rw [← secondHalfData_add]
    exact topSingularSubspacePair_spec (secondHalfData (B + C_mat)) hkm
  have hdimU₂ : Module.finrank ℝ U₂ = k := hA_pair.2.1
  have hle1 : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤ 1 := by
    rw [← sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq (hdimU₂.trans hdimV.symm)]
    exact sinThetaOpDist_le_one U₂ V
  have hpert := (lemma_perturb_spectral_bound B₂ E₂ hk1 hrank.ge hgap hB2_spec hA_pair).1.2
  rw [hU_B_eq, hsk1_zero, sub_zero] at hpert
  have hneg : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) =
      spectralOpNorm (orthProjMatrix V - orthProjMatrix U₂) := by
    rw [show orthProjMatrix U₂ - orthProjMatrix V = -(orthProjMatrix V - orthProjMatrix U₂) by
      abel, spectralOpNorm_neg]
  have hle2 : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤ 2 * M / kthSingVal B₂ k := by
    rw [hneg]
    exact hpert.trans (div_le_div_of_nonneg_right (by linarith) hsk_pos.le)
  exact ⟨hle1, hle2⟩

/-- Pointwise quadratic decomposition error bound derived from Equation (121)
(`norm_sq_proj_add_decomp.2`). -/
private theorem abs_proj_norm_sq_sub_le {d : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ V)
    (z : EuclideanSpace ℝ (Fin d)) (shift : ℝ) :
    |‖U.starProjection (w + z)‖ ^ 2 - shift - ‖w‖ ^ 2| ≤
      ‖U.starProjection w - V.starProjection w‖ ^ 2 +
        |‖U.starProjection z‖ ^ 2 - shift| + 2 * |⟪w, U.starProjection z⟫| := by
  have hdecomp := (norm_sq_proj_add_decomp U V hw z).2
  have hrew : ‖U.starProjection (w + z)‖ ^ 2 - shift - ‖w‖ ^ 2 =
      -‖U.starProjection w - V.starProjection w‖ ^ 2 +
        (‖U.starProjection z‖ ^ 2 - shift) + 2 * ⟪w, U.starProjection z⟫ := by
    linarith
  rw [hrew]
  calc |-‖U.starProjection w - V.starProjection w‖ ^ 2 +
          (‖U.starProjection z‖ ^ 2 - shift) + 2 * ⟪w, U.starProjection z⟫|
      ≤ |-‖U.starProjection w - V.starProjection w‖ ^ 2 + (‖U.starProjection z‖ ^ 2 - shift)| +
          |2 * ⟪w, U.starProjection z⟫| := abs_add_le _ _
    _ ≤ (|-‖U.starProjection w - V.starProjection w‖ ^ 2| +
          |‖U.starProjection z‖ ^ 2 - shift|) + |2 * ⟪w, U.starProjection z⟫| := by
        gcongr; exact abs_add_le _ _
    _ = ‖U.starProjection w - V.starProjection w‖ ^ 2 +
          |‖U.starProjection z‖ ^ 2 - shift| + 2 * |⟪w, U.starProjection z⟫| := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end Helpers

/-! ### Section 2: Lemma 2.1 (`lemma:norm-estimation`, `main.tex:188-201`) -/

section Lemma21

/-- **Lemma 2.1, First Half** (`lemma:norm-estimation`, `main.tex:188-192`):
assuming `n = 2m ≥ 4`, `d ≤ n`, `1 ≤ k ≤ min d m`, `ln n ≤ k`, `0 < σ`, all columns of `B` lie in
the `k`-dimensional subspace `V`, and `rank (secondHalfData B) = k`, then for every `j : Fin m`,
with probability at least `1 - 1 / n²`,
`|‖P_{U^{(2)}} A^{(1)} x_j‖² - 2kσ² - ‖B^{(1)} x_j‖²| ≤
  (100 σ² n / s_k(B^{(2)})²) ‖B^{(1)} x_j‖² + (40 σ √n / s_k(B^{(2)})) ‖B^{(1)} x_j‖² +
  20 σ ‖B^{(1)} x_j‖ √(ln n) + 40 σ² √(k ln n)`. -/
theorem lemma_norm_estimation_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {σ : ℝ} (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) :
    1 - 1 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      P.real {w |
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2| ≤
        (100 * σ ^ 2 * ((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k ^ 2) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 +
        (40 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 +
        20 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) +
        40 * σ ^ 2 * √((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ))} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_ge4 : (4 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast (by omega : 4 ≤ 2 * m)
  have hn_pos : 0 < nR := by linarith
  have hlog_nn : 0 ≤ Real.log nR := Real.log_nonneg (by linarith)
  set x : ℝ := 6 * Real.log nR
  have hx_nn : 0 ≤ x := by positivity
  set Bad₁ : Set Ω := {w | 4 * σ * √nR < spectralOpNorm (secondHalfData (C w))}
  set Bad₂ : Set Ω := {w | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
      |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
        2 * (k : ℝ) * σ ^ 2|}
  set Bad₃ : Set Ω := {w | 3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
        √(Real.log nR) <
      |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
        (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|}
  have hB1 : P.real Bad₁ ≤ 1 / (4 * nR ^ 2) :=
    prob_secondHalfData_spectralOpNorm_gt_four_le (by omega) hd hσ hC
  have hB2 : P.real Bad₂ ≤ 1 / (4 * nR ^ 2) := by
    refine (prob_firstHalf_proj_noise_norm_sq_single_bad_le hk1 hkm hσ B hC j hx_nn).trans ?_
    have hexp : Real.exp (-x) = (nR ^ 6)⁻¹ := by
      dsimp only [x]
      rw [show -(6 * Real.log nR) = -((6 : ℕ) * Real.log nR) by norm_num,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos 6)]
    rw [hexp, one_div, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hn_pos 6),
      mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * nR ^ 2)]
    have hn2 : (16 : ℝ) ≤ nR ^ 2 := by nlinarith
    have hn4 : (8 : ℝ) ≤ nR ^ 4 := by nlinarith
    have : nR ^ 6 = nR ^ 2 * nR ^ 4 := by ring
    nlinarith [sq_nonneg nR]
  have hB3 : P.real Bad₃ ≤ 1 / (4 * nR ^ 2) :=
    prob_firstHalf_inner_noise_bad_le hm hk1 hkm hσ B hC j
  have hBad : P.real (Bad₁ ∪ (Bad₂ ∪ Bad₃)) ≤ 1 / nR ^ 2 := by
    calc P.real (Bad₁ ∪ (Bad₂ ∪ Bad₃))
        ≤ P.real Bad₁ + P.real (Bad₂ ∪ Bad₃) := measureReal_union_le Bad₁ (Bad₂ ∪ Bad₃)
      _ ≤ P.real Bad₁ + (P.real Bad₂ + P.real Bad₃) :=
          add_le_add le_rfl (measureReal_union_le Bad₂ Bad₃)
      _ ≤ 1 / (4 * nR ^ 2) + (1 / (4 * nR ^ 2) + 1 / (4 * nR ^ 2)) := by linarith
      _ ≤ 1 / nR ^ 2 := by
          have : 0 < nR ^ 2 := by positivity
          field_simp [this.ne']; norm_num
  refine probReal_ge_of_bad_compl_subset ?_ hBad
  intro w hw
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hw
  rcases hw with ⟨hw1, hw2, hw3⟩
  simp only [Bad₁, Bad₂, Bad₃, Set.mem_ofPred_eq, not_lt] at hw1 hw2 hw3
  set U₂ := topLeftSingularSubspace (secondHalfData (B + C w)) k hkm
  set wj := Matrix.toEuclideanLin (firstHalf B) (diffVec m j)
  set zj := Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)
  have hwj_mem : wj ∈ V := mem_of_cols_mem (cols_mem_firstHalf hV) (diffVec m j)
  have hadd : Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j) = wj + zj := by
    rw [firstHalf_add, map_add, LinearMap.add_apply]
  change |‖U₂.starProjection (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
      2 * (k : ℝ) * σ ^ 2 - ‖wj‖ ^ 2| ≤ _
  rw [hadd]
  refine (abs_proj_norm_sq_sub_le U₂ V hwj_mem zj (2 * (k : ℝ) * σ ^ 2)).trans ?_
  -- Term 1: `‖(P_{U₂} - P_V) wj‖² ≤ (100 σ² n / s_k²) ‖wj‖²`.
  have hop := (proj_sub_opNorm_bounds hk1 hkm hdimV hV hrank (C w) hw1).2
  have hsk_pos : 0 < kthSingVal (secondHalfData B) k :=
    (kthSingVal_pos_iff (secondHalfData B) hk1).mpr hrank.ge
  have hop10 : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤
      10 * σ * √nR / kthSingVal (secondHalfData B) k := by
    refine hop.trans (div_le_div_of_nonneg_right ?_ hsk_pos.le)
    have : 0 ≤ √nR := Real.sqrt_nonneg nR
    nlinarith
  have hterm1 : ‖U₂.starProjection wj - V.starProjection wj‖ ^ 2 ≤
      (100 * σ ^ 2 * nR / kthSingVal (secondHalfData B) k ^ 2) * ‖wj‖ ^ 2 := by
    have hdiff : U₂.starProjection wj - V.starProjection wj =
        Matrix.toEuclideanLin (orthProjMatrix U₂ - orthProjMatrix V) wj := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_orthProjMatrix,
        toEuclideanLin_orthProjMatrix]
      rfl
    have hle : ‖U₂.starProjection wj - V.starProjection wj‖ ≤
        (10 * σ * √nR / kthSingVal (secondHalfData B) k) * ‖wj‖ := by
      rw [hdiff]
      exact (norm_toEuclideanLin_le_spectralOpNorm_mul _ wj).trans
        (mul_le_mul_of_nonneg_right hop10 (norm_nonneg wj))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  -- Term 2: `|‖P_{U₂} zj‖² - 2kσ²| ≤ 40 σ² √(k ln n)`.
  have hterm2 : |‖U₂.starProjection zj‖ ^ 2 - 2 * (k : ℝ) * σ ^ 2| ≤
      40 * σ ^ 2 * √((k : ℝ) * Real.log nR) := by
    refine hw2.trans ?_
    have hlog_le_sqrt : Real.log nR ≤ √((k : ℝ) * Real.log nR) := by
      calc Real.log nR
          = √(Real.log nR * Real.log nR) := (Real.sqrt_mul_self hlog_nn).symm
        _ ≤ √((k : ℝ) * Real.log nR) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hklog hlog_nn)
    have hsqrt_kx : √((k : ℝ) * x) = √6 * √((k : ℝ) * Real.log nR) := by
      dsimp only [x]
      rw [show (k : ℝ) * (6 * Real.log nR) = 6 * ((k : ℝ) * Real.log nR) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hsqrt6 : √6 ≤ 4 := by
      have : (6 : ℝ) ≤ 4 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4))
    have hbase : 4 * (√((k : ℝ) * x) + x) ≤ 40 * √((k : ℝ) * Real.log nR) := by
      rw [hsqrt_kx]; dsimp only [x]
      have : 0 ≤ √((k : ℝ) * Real.log nR) := Real.sqrt_nonneg _
      nlinarith
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith
  -- Term 3: `2 |⟪wj, P_{U₂} zj⟫| ≤ 20 σ ‖wj‖ √(ln n)`.
  have hterm3 : 2 * |⟪wj, U₂.starProjection zj⟫| ≤ 20 * σ * ‖wj‖ * √(Real.log nR) := by
    have : 0 ≤ σ * ‖wj‖ * √(Real.log nR) := by positivity
    nlinarith
  have hnonneg4 : 0 ≤ (40 * σ * √nR / kthSingVal (secondHalfData B) k) * ‖wj‖ ^ 2 := by
    positivity
  linarith

/-- **Lemma 2.1, Second Half** (`lemma:norm-estimation`, `main.tex:193-198`):
exact symmetric twin of `lemma_norm_estimation_first` with halves `(1)` and `(2)` exchanged. -/
theorem lemma_norm_estimation_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {σ : ℝ} (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (firstHalfData B).rank = k)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) :
    1 - 1 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      P.real {w |
        |‖(topLeftSingularSubspace (firstHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (secondHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2| ≤
        (100 * σ ^ 2 * ((2 * m : ℕ) : ℝ) / kthSingVal (firstHalfData B) k ^ 2) *
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2 +
        (40 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal (firstHalfData B) k) *
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2 +
        20 * σ * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) +
        40 * σ ^ 2 * √((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ))} := by
  have h1 := lemma_norm_estimation_first hm hd hk1 hkm hklog hσ hdimV
    (B := swapHalfCols B) (cols_mem_swapHalfCols hV)
    (by rw [secondHalfData_swapHalfCols]; exact hrank)
    (C := fun w ↦ swapHalfCols (C w)) (hasLaw_swapHalfCols hC) j
  simpa only [← swapHalfCols_add, secondHalfData_swapHalfCols, firstHalf_swapHalfCols] using h1

/-- **Lemma 2.1** (`lemma:norm-estimation`, `main.tex:188-201`): combined first- and second-half
quadratic norm estimation guarantees. -/
theorem lemma_norm_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {σ : ℝ} (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank₁ : (firstHalfData B).rank = k) (hrank₂ : (secondHalfData B).rank = k)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) :
    (1 - 1 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      P.real {w |
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2| ≤
        (100 * σ ^ 2 * ((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k ^ 2) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 +
        (40 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 +
        20 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) +
        40 * σ ^ 2 * √((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ))}) ∧
    (1 - 1 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      P.real {w |
        |‖(topLeftSingularSubspace (firstHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (secondHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2| ≤
        (100 * σ ^ 2 * ((2 * m : ℕ) : ℝ) / kthSingVal (firstHalfData B) k ^ 2) *
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2 +
        (40 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal (firstHalfData B) k) *
          ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2 +
        20 * σ * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) +
        40 * σ ^ 2 * √((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ))}) :=
  ⟨lemma_norm_estimation_first hm hd hk1 hkm hklog hσ hdimV hV hrank₂ hC j,
   lemma_norm_estimation_second hm hd hk1 hkm hklog hσ hdimV hV hrank₁ hC j⟩

end Lemma21

/-! ### Section 3: Corollary 2.8 (`corollary:sigma-limit`, `main.tex:266-273`) -/

section Corollary28

/-- Sharp `1 / (8 n)` spectral-norm tail for `secondHalfData (C w)` used in Corollary 2.8:
for all even `n = 2m ≥ 4`, `d ≤ n`, and `0 < σ`,
`P.real {w | (306 / 100) * σ * √n < spectralOpNorm (secondHalfData (C w))} ≤ 1 / (8 n)`. -/
private theorem prob_secondHalfData_spectralOpNorm_gt_306_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) {σ : ℝ} (hσ : 0 < σ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {w | (306 / 100 : ℝ) * σ * √((2 * m : ℕ) : ℝ) <
        spectralOpNorm (secondHalfData (C w))} ≤
      1 / (8 * ((2 * m : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_ge4 : (4 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast (by omega : 4 ≤ 2 * m)
  have hn_pos : 0 < nR := by linarith
  have h8n_pos : 0 < 8 * nR := by positivity
  have hlog_nn : 0 ≤ Real.log (8 * nR) := Real.log_nonneg (by linarith)
  set t : ℝ := σ * √(2 * Real.log (8 * nR))
  have ht_nn : 0 ≤ t := by positivity
  have hlog_le : Real.log (8 * nR) ≤ (9 / 10 : ℝ) * nR := by
    have hsplit : Real.log (8 * nR) = 5 * Real.log 2 + Real.log (nR / 4) := by
      have heq : 8 * nR = (2 : ℝ) ^ (5 : ℕ) * (nR / 4) := by ring
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    have hlogq : Real.log (nR / 4) ≤ nR / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have ht_le : √(2 * Real.log (8 * nR)) ≤ (135 / 100 : ℝ) * √nR := by
    have hsq : 2 * Real.log (8 * nR) ≤ ((135 / 100 : ℝ) * √nR) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsm_le : √(m : ℝ) ≤ (71 / 100 : ℝ) * √nR := by
    have hsq : (m : ℝ) ≤ ((71 / 100 : ℝ) * √nR) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have h2m : 2 * (m : ℝ) = nR := by dsimp only [nR]; push_cast; ring
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hsd_le : √(d : ℝ) ≤ √nR :=
    Real.sqrt_le_sqrt (by dsimp only [nR]; exact_mod_cast hd)
  have hthresh : σ * (√(m : ℝ) + √(d : ℝ)) + t ≤ (306 / 100 : ℝ) * σ * √nR := by
    have ht_mul : t ≤ (135 / 100 : ℝ) * σ * √nR := by dsimp only [t]; nlinarith
    nlinarith
  have hsub : {w | (306 / 100 : ℝ) * σ * √nR < spectralOpNorm (secondHalfData (C w))} ⊆
      {w | σ * (√(m : ℝ) + √(d : ℝ)) + t < spectralOpNorm (secondHalfData (C w))} :=
    fun _ hw ↦ lt_of_le_of_lt hthresh hw
  have htail := gaussian_matrix_spectralOpNorm_tail_sharp hσ (hasLaw_secondHalfData hC) ht_nn
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  have hexp_arg : -t ^ 2 / (2 * σ ^ 2) = -Real.log (8 * nR) := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_log h8n_pos, one_div]

/-- Internal bad-set formulation of Corollary 2.8 (first half), returning a concrete bad event of
probability at most `1 / (2 n)` whose complement satisfies the simultaneous `(1 ± ε/3)` bound for
all `j : Fin m`. Used directly by `corollary_sigma_limit_first`, `thm_main`, and `thm_knn`. -/
private theorem exists_bad_corollary_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * kthSingVal (secondHalfData B) k / (75 * √((2 * m : ℕ) : ℝ)))
          (ε * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∃ Bad : Set Ω,
      P.real Bad ≤ 1 / (2 * ((2 * m : ℕ) : ℝ)) ∧
      Badᶜ ⊆ {w | ∀ j : Fin m,
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2| ≤
        (ε / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_ge4 : (4 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast (by omega : 4 ≤ 2 * m)
  have hn_pos : 0 < nR := by linarith
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log nR := hlog_pos.le
  set x : ℝ := Real.log (4 * nR ^ 2)
  have hx_nn : 0 ≤ x := Real.log_nonneg (by nlinarith)
  set Bad₁ : Set Ω := {w | (306 / 100 : ℝ) * σ * √nR < spectralOpNorm (secondHalfData (C w))}
  set Bad₂ : Set Ω := {w | ∃ j : Fin m,
      4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2|}
  set Bad₃ : Set Ω := {w | ∃ j : Fin m,
      3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ * √(Real.log nR) <
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|}
  refine ⟨Bad₁ ∪ (Bad₂ ∪ Bad₃), ?_, ?_⟩
  · have hB1 : P.real Bad₁ ≤ 1 / (8 * nR) :=
      prob_secondHalfData_spectralOpNorm_gt_306_le hm hd hσ hC
    have hB2 : P.real Bad₂ ≤ 1 / (4 * nR) := by
      refine (prob_firstHalf_proj_noise_norm_sq_bad_le hk1 hkm hσ B hC hx_nn).trans_eq ?_
      have h4n2 : 0 < 4 * nR ^ 2 := by positivity
      rw [show -x = -Real.log (4 * nR ^ 2) from rfl, Real.exp_neg, Real.exp_log h4n2]
      have h2m : 2 * (m : ℝ) = nR := by dsimp only [nR]; push_cast; ring
      rw [h2m]
      field_simp [hn_pos.ne']
    have hB3 : P.real Bad₃ ≤ 1 / (8 * nR) :=
      prob_firstHalf_inner_noise_any_bad_le hm hk1 hkm hσ B hC
    calc P.real (Bad₁ ∪ (Bad₂ ∪ Bad₃))
        ≤ P.real Bad₁ + P.real (Bad₂ ∪ Bad₃) := measureReal_union_le Bad₁ (Bad₂ ∪ Bad₃)
      _ ≤ P.real Bad₁ + (P.real Bad₂ + P.real Bad₃) :=
          add_le_add le_rfl (measureReal_union_le Bad₂ Bad₃)
      _ ≤ 1 / (8 * nR) + (1 / (4 * nR) + 1 / (8 * nR)) := by linarith
      _ = 1 / (2 * nR) := by field_simp [hn_pos.ne']; ring
  · intro w hw j
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hw
    rcases hw with ⟨hw1, hw2, hw3⟩
    simp only [Bad₁, Bad₂, Bad₃, Set.mem_ofPred_eq, not_exists, not_lt] at hw1 hw2 hw3
    set U₂ := topLeftSingularSubspace (secondHalfData (B + C w)) k hkm
    set wj := Matrix.toEuclideanLin (firstHalf B) (diffVec m j)
    set zj := Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j)
    have hwj_mem : wj ∈ V := mem_of_cols_mem (cols_mem_firstHalf hV) (diffVec m j)
    have hadd : Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j) = wj + zj := by
      rw [firstHalf_add, map_add, LinearMap.add_apply]
    change |‖U₂.starProjection (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
        2 * (k : ℝ) * σ ^ 2 - ‖wj‖ ^ 2| ≤ (ε / 3) * ‖wj‖ ^ 2
    rw [hadd]
    refine (abs_proj_norm_sq_sub_le U₂ V hwj_mem zj (2 * (k : ℝ) * σ ^ 2)).trans ?_
    have hσ_j := hσ_le j
    have hσ1 : σ ≤ √(ε / 240) * ‖wj‖ / ((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ) :=
      hσ_j.trans (min_le_left _ _)
    have hσ2 : σ ≤ ε * kthSingVal (secondHalfData B) k / (75 * √nR) :=
      (hσ_j.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hσ3 : σ ≤ ε * ‖wj‖ / (36 * √(Real.log nR)) :=
      (hσ_j.trans (min_le_right _ _)).trans (min_le_right _ _)
    -- Term 1: `‖(P_{U₂} - P_V) wj‖² ≤ (612 / 7500) ε ‖wj‖²` (for all `ε > 0` via `‖P - P‖ ≤ 1`).
    have hterm1 : ‖U₂.starProjection wj - V.starProjection wj‖ ^ 2 ≤
        (612 / 7500 : ℝ) * ε * ‖wj‖ ^ 2 := by
      obtain ⟨hop1, hop2⟩ := proj_sub_opNorm_bounds hk1 hkm hdimV hV hrank (C w) hw1
      have hsk_pos : 0 < kthSingVal (secondHalfData B) k :=
        (kthSingVal_pos_iff (secondHalfData B) hk1).mpr hrank.ge
      have hσ_mul : σ * √nR ≤ ε * kthSingVal (secondHalfData B) k / 75 := by
        have h1 : σ * (75 * √nR) ≤ ε * kthSingVal (secondHalfData B) k :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 75 * √nR)).mp hσ2
        linarith
      have hop_eps : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤
          (612 / 7500 : ℝ) * ε := by
        refine hop2.trans ?_
        rw [div_le_iff₀ hsk_pos]
        have : 2 * ((306 / 100 : ℝ) * σ * √nR) = (612 / 100 : ℝ) * (σ * √nR) := by ring
        rw [this]
        have hmul := mul_le_mul_of_nonneg_left hσ_mul (by norm_num : (0 : ℝ) ≤ 612 / 100)
        linarith
      have hdiff : U₂.starProjection wj - V.starProjection wj =
          Matrix.toEuclideanLin (orthProjMatrix U₂ - orthProjMatrix V) wj := by
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_orthProjMatrix,
          toEuclideanLin_orthProjMatrix]
        rfl
      have hnorm : ‖U₂.starProjection wj - V.starProjection wj‖ ≤
          spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) * ‖wj‖ := by
        rw [hdiff]; exact norm_toEuclideanLin_le_spectralOpNorm_mul _ wj
      have hsq : ‖U₂.starProjection wj - V.starProjection wj‖ ^ 2 ≤
          spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ^ 2 * ‖wj‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rwa [mul_pow] at this
      have hop_sq : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ^ 2 ≤
          (612 / 7500 : ℝ) * ε := by
        have hop_nn : 0 ≤ spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) :=
          spectralOpNorm_nonneg _
        calc spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ^ 2
            = spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) *
                spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) := sq _
          _ ≤ 1 * ((612 / 7500 : ℝ) * ε) := mul_le_mul hop1 hop_eps hop_nn zero_le_one
          _ = (612 / 7500 : ℝ) * ε := one_mul _
      exact hsq.trans (mul_le_mul_of_nonneg_right hop_sq (sq_nonneg _))
    -- Term 2: `|‖P_{U₂} zj‖² - 2kσ²| ≤ (1896 / 24000) ε ‖wj‖²`.
    have hterm2 : |‖U₂.starProjection zj‖ ^ 2 - 2 * (k : ℝ) * σ ^ 2| ≤
        (1896 / 24000 : ℝ) * ε * ‖wj‖ ^ 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkl_pos : 0 < (k : ℝ) * Real.log nR := mul_pos hk_pos hlog_pos
      have hx_le : x ≤ 3 * Real.log nR := by
        dsimp only [x]
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h4 : Real.log 4 ≤ Real.log nR := Real.log_le_log (by norm_num) hn_ge4
        push_cast; linarith
      have hlog_le_sqrt : Real.log nR ≤ √((k : ℝ) * Real.log nR) :=
        calc Real.log nR
            = √(Real.log nR * Real.log nR) := (Real.sqrt_mul_self hlog_nn).symm
          _ ≤ √((k : ℝ) * Real.log nR) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hklog hlog_nn)
      have hsqrt_kx : √((k : ℝ) * x) ≤ (174 / 100 : ℝ) * √((k : ℝ) * Real.log nR) := by
        have hsq : (k : ℝ) * x ≤ ((174 / 100 : ℝ) * √((k : ℝ) * Real.log nR)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hkl_pos.le]
          have : (k : ℝ) * x ≤ 3 * ((k : ℝ) * Real.log nR) := by nlinarith
          nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hsum_le : 4 * (√((k : ℝ) * x) + x) ≤ (1896 / 100 : ℝ) * √((k : ℝ) * Real.log nR) := by
        linarith
      have hσ2_sqrt : σ ^ 2 * √((k : ℝ) * Real.log nR) ≤ (ε / 240) * ‖wj‖ ^ 2 := by
        have hrpow_pos : 0 < ((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ) :=
          Real.rpow_pos_of_pos hkl_pos _
        have hmul : σ * ((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ) ≤ √(ε / 240) * ‖wj‖ :=
          (le_div_iff₀ hrpow_pos).mp hσ1
        have hsq := pow_le_pow_left₀ (by positivity) hmul 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ε / 240)] at hsq
        have hr2 : (((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ)) ^ 2 = √((k : ℝ) * Real.log nR) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hkl_pos.le, Real.sqrt_eq_rpow]
          norm_num
        rwa [hr2] at hsq
      calc |‖U₂.starProjection zj‖ ^ 2 - 2 * (k : ℝ) * σ ^ 2|
          ≤ 4 * σ ^ 2 * (√((k : ℝ) * x) + x) := hw2 j
        _ = σ ^ 2 * (4 * (√((k : ℝ) * x) + x)) := by ring
        _ ≤ σ ^ 2 * ((1896 / 100 : ℝ) * √((k : ℝ) * Real.log nR)) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg σ)
        _ = (1896 / 100 : ℝ) * (σ ^ 2 * √((k : ℝ) * Real.log nR)) := by ring
        _ ≤ (1896 / 100 : ℝ) * ((ε / 240) * ‖wj‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hσ2_sqrt (by norm_num)
        _ = (1896 / 24000 : ℝ) * ε * ‖wj‖ ^ 2 := by ring
    -- Term 3: `2 |⟪wj, P_{U₂} zj⟫| ≤ (1 / 6) ε ‖wj‖²`.
    have hterm3 : 2 * |⟪wj, U₂.starProjection zj⟫| ≤ (1 / 6 : ℝ) * ε * ‖wj‖ ^ 2 := by
      have hmul : σ * (36 * √(Real.log nR)) ≤ ε * ‖wj‖ :=
        (le_div_iff₀ (by positivity : 0 < 36 * √(Real.log nR))).mp hσ3
      have h1 : 6 * σ * √(Real.log nR) ≤ (1 / 6 : ℝ) * ε * ‖wj‖ := by linarith
      have h2 : 6 * σ * ‖wj‖ * √(Real.log nR) ≤ (1 / 6 : ℝ) * ε * ‖wj‖ ^ 2 := by
        calc 6 * σ * ‖wj‖ * √(Real.log nR)
            = (6 * σ * √(Real.log nR)) * ‖wj‖ := by ring
          _ ≤ ((1 / 6 : ℝ) * ε * ‖wj‖) * ‖wj‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg wj)
          _ = (1 / 6 : ℝ) * ε * ‖wj‖ ^ 2 := by ring
      linarith [hw3 j]
    have hεw : 0 ≤ ε * ‖wj‖ ^ 2 := by positivity
    nlinarith

/-- **Corollary 2.8, First Half** (`corollary:sigma-limit`, `main.tex:266-271`):
for all even `n = 2m ≥ 4`, `d ≤ n`, `1 ≤ k ≤ min d m`, `ln n ≤ k`, any `ε > 0`, and `0 < σ`
satisfying the exact 3-term noise bound with corrected `s_k(B^{(2)})`, with probability at least
`1 - 1 / (2 n)`, simultaneously for all `j : Fin m`,
`‖P_{U^{(2)}} A^{(1)} x_j‖² - 2kσ² ∈ [(1 - ε/3) ‖B^{(1)} x_j‖², (1 + ε/3) ‖B^{(1)} x_j‖²]`. -/
theorem corollary_sigma_limit_first {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * kthSingVal (secondHalfData B) k / (75 * √((2 * m : ℕ) : ℝ)))
          (ε * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / (2 * ((2 * m : ℕ) : ℝ)) ≤
      P.real {w | ∀ j : Fin m,
        (1 - ε / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 ≤
          ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ∧
        ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ≤
          (1 + ε / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  obtain ⟨Bad, hBad, hsub⟩ :=
    exists_bad_corollary_first hm hd hk1 hkm hklog hε hσ hdimV hV hrank hσ_le hC
  refine probReal_ge_of_bad_compl_subset ?_ hBad
  intro w hw j
  have h := abs_le.mp (hsub hw j)
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 2.8, Second Half** (`corollary:sigma-limit`, `main.tex:271`):
exact symmetric twin of `corollary_sigma_limit_first` for `A^{(2)}` and `B^{(2)}`. -/
theorem corollary_sigma_limit_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (firstHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * kthSingVal (firstHalfData B) k / (75 * √((2 * m : ℕ) : ℝ)))
          (ε * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / (2 * ((2 * m : ℕ) : ℝ)) ≤
      P.real {w | ∀ j : Fin m,
        (1 - ε / 3) * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2 ≤
          ‖(topLeftSingularSubspace (firstHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (secondHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ∧
        ‖(topLeftSingularSubspace (firstHalfData (B + C w)) k hkm).starProjection
          (Matrix.toEuclideanLin (secondHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ≤
          (1 + ε / 3) * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ ^ 2} := by
  have h1 := corollary_sigma_limit_first hm hd hk1 hkm hklog hε hσ hdimV
    (B := swapHalfCols B) (cols_mem_swapHalfCols hV)
    (by rw [secondHalfData_swapHalfCols]; exact hrank)
    (by simpa only [secondHalfData_swapHalfCols, firstHalf_swapHalfCols] using hσ_le)
    (C := fun w ↦ swapHalfCols (C w)) (hasLaw_swapHalfCols hC)
  simpa only [← swapHalfCols_add, secondHalfData_swapHalfCols, firstHalf_swapHalfCols] using h1

end Corollary28

/-! ### Section 4: Theorem 1.1 (`thm:main`) and Section 2.3 K-NN Guarantee -/

section MainTheorems

/-- Simultaneous all-`n` bad-set union combining both halves of Corollary 2.8 with total failure
probability at most `1 / n`. -/
private theorem exists_bad_all_indices {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank₁ : (firstHalfData B).rank = k) (hrank₂ : (secondHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) *
          min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
              ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * min (kthSingVal (firstHalfData B) k) (kthSingVal (secondHalfData B) k) /
            (75 * √((2 * m : ℕ) : ℝ)))
          (ε * min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
                   ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∃ Bad : Set Ω,
      P.real Bad ≤ 1 / ((2 * m : ℕ) : ℝ) ∧
      Badᶜ ⊆ {w | ∀ i : Fin (2 * m),
        |svdProjectedNormSq (B + C w) k hkm i - 2 * (k : ℝ) * σ ^ 2 -
          ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖ ^ 2| ≤
        (ε / 3) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_pos : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by dsimp only [nR]; exact_mod_cast (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_first : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ))
        (min
          (ε * kthSingVal (secondHalfData B) k / (75 * √nR))
          (ε * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
            (36 * √(Real.log nR)))) := fun j ↦ by
    have h := hσ_le j
    refine le_min ?_ (le_min ?_ ?_)
    · refine (h.trans (min_le_left _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by positivity) _)
    · refine ((h.trans (min_le_right _ _)).trans (min_le_left _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le) (by positivity)
    · refine ((h.trans (min_le_right _ _)).trans (min_le_right _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le) (by positivity)
  have hσ_second : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log nR) ^ (1 / 4 : ℝ))
        (min
          (ε * kthSingVal (firstHalfData B) k / (75 * √nR))
          (ε * ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            (36 * √(Real.log nR)))) := fun j ↦ by
    have h := hσ_le j
    refine le_min ?_ (le_min ?_ ?_)
    · refine (h.trans (min_le_left _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by positivity) _)
    · refine ((h.trans (min_le_right _ _)).trans (min_le_left _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le) (by positivity)
    · refine ((h.trans (min_le_right _ _)).trans (min_le_right _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le) (by positivity)
  obtain ⟨Bad₁, hBad₁, hsub₁⟩ :=
    exists_bad_corollary_first hm hd hk1 hkm hklog hε hσ hdimV hV hrank₂ hσ_first hC
  obtain ⟨Bad₂, hBad₂, hsub₂⟩ :=
    exists_bad_corollary_first hm hd hk1 hkm hklog hε hσ hdimV
      (B := swapHalfCols B) (cols_mem_swapHalfCols hV)
      (by rw [secondHalfData_swapHalfCols]; exact hrank₁)
      (by simpa only [secondHalfData_swapHalfCols, firstHalf_swapHalfCols] using hσ_second)
      (C := fun w ↦ swapHalfCols (C w)) (hasLaw_swapHalfCols hC)
  refine ⟨Bad₁ ∪ Bad₂, ?_, ?_⟩
  · calc P.real (Bad₁ ∪ Bad₂)
        ≤ P.real Bad₁ + P.real Bad₂ := measureReal_union_le Bad₁ Bad₂
      _ ≤ 1 / (2 * nR) + 1 / (2 * nR) := add_le_add hBad₁ hBad₂
      _ = 1 / nR := by field_simp [hn_pos.ne']; ring
  · intro w hw i
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hw
    by_cases hi : i.1 < m
    · rw [svdProjectedNormSq_of_lt _ _ _ hi]
      have h1 := hsub₁ hw.1 ⟨i.1, hi⟩
      rwa [toEuclideanLin_firstHalf_diffVec B] at h1
    · rw [svdProjectedNormSq_of_ge _ _ _ hi]
      have h2 := hsub₂ hw.2 ⟨i.1 - m, by omega⟩
      simp only [← swapHalfCols_add, secondHalfData_swapHalfCols, firstHalf_swapHalfCols] at h2
      rw [toEuclideanLin_secondHalf_diffVec B] at h2
      have hidx : (⟨i.1 - m + m, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
      rwa [hidx] at h2

/-- **Theorem 1.1** (`thm:main`, `main.tex:150-155`):
in the semi-random model with `n = 2m ≥ 4` data points and a query in a `k`-dimensional subspace
`V ⊆ ℝ^d` (`d ≤ n`, `1 ≤ k ≤ min d m`, `ln n ≤ k`, both data halves of rank `k`), i.i.d.
`N(0, σ²)` noise (`σ > 0`), and `0 < ε` satisfying `ε² - ε ≤ 4` (i.e. `ε ≤ (1 + √17) / 2`,
including all `0 < ε ≤ 2`), if `σ` satisfies the exact three-term threshold of Theorem 1.1, then
Algorithm 1 (`svdNNS`) returns a `(1 + ε)`-approximate nearest neighbor with probability at least
`1 - 1 / n`. -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hε_le : ε ^ 2 - ε ≤ 4) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank₁ : (firstHalfData B).rank = k) (hrank₂ : (secondHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) *
          min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
              ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * min (kthSingVal (firstHalfData B) k) (kthSingVal (secondHalfData B) k) /
            (75 * √((2 * m : ℕ) : ℝ)))
          (ε * min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
                   ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / ((2 * m : ℕ) : ℝ) ≤
      P.real {w | ∀ i : Fin (2 * m),
        ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) (svdNNS (B + C w) k hkm (by omega)))‖ ≤
          (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  obtain ⟨Bad, hBad, hsub⟩ :=
    exists_bad_all_indices hm hd hk1 hkm hklog hε hσ hdimV hV hrank₁ hrank₂ hσ_le hC
  refine probReal_ge_of_bad_compl_subset ?_ hBad
  intro w hw i
  exact approx_nn_of_sq_dist_bounds hε hε_le (fun r ↦ norm_nonneg _) (hsub hw)
    (svdProjectedNormSq_svdNNS_le (B + C w) k hkm (by omega)) i

/-- **Section 2.3 K-Nearest Neighbors Guarantee** (`About K-nearest neighbors`,
`main.tex:319-332`): under the same hypotheses as Theorem 1.1, with probability at least
`1 - 1 / n`, simultaneously across all `n = 2m` points:
1. every shifted projected squared distance `svdProjectedNormSq (B + C w) k hkm j - 2kσ²` lies in
   `[(1 - ε/3) ‖B x'_j‖², (1 + ε/3) ‖B x'_j‖²]`, and
2. for every pair `i, j : Fin (2 * m)` with `svdProjectedNormSq (B + C w) k hkm i ≤
   svdProjectedNormSq (B + C w) k hkm j`, the latent distances satisfy
   `‖B x'_i‖ ≤ (1 + ε) ‖B x'_j‖` (preserving any `K`-NN set and ordering up to `1 + ε`). -/
theorem thm_knn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {ε σ : ℝ} (hε : 0 < ε) (hε_le : ε ^ 2 - ε ≤ 4) (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank₁ : (firstHalfData B).rank = k) (hrank₂ : (secondHalfData B).rank = k)
    (hσ_le : ∀ j : Fin m,
      σ ≤ min
        (√(ε / 240) *
          min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
              ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
          ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
        (min
          (ε * min (kthSingVal (firstHalfData B) k) (kthSingVal (secondHalfData B) k) /
            (75 * √((2 * m : ℕ) : ℝ)))
          (ε * min ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖
                   ‖Matrix.toEuclideanLin (secondHalf B) (diffVec m j)‖ /
            (36 * √(Real.log ((2 * m : ℕ) : ℝ))))))
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / ((2 * m : ℕ) : ℝ) ≤
      P.real {w |
        (∀ j : Fin (2 * m),
          (1 - ε / 3) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) j)‖ ^ 2 ≤
            svdProjectedNormSq (B + C w) k hkm j - 2 * (k : ℝ) * σ ^ 2 ∧
          svdProjectedNormSq (B + C w) k hkm j - 2 * (k : ℝ) * σ ^ 2 ≤
            (1 + ε / 3) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) j)‖ ^ 2) ∧
        (∀ i j : Fin (2 * m),
          svdProjectedNormSq (B + C w) k hkm i ≤ svdProjectedNormSq (B + C w) k hkm j →
          ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) i)‖ ≤
            (1 + ε) * ‖Matrix.toEuclideanLin B (fullDiffVec (2 * m) j)‖)} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  obtain ⟨Bad, hBad, hsub⟩ :=
    exists_bad_all_indices hm hd hk1 hkm hklog hε hσ hdimV hV hrank₁ hrank₂ hσ_le hC
  refine probReal_ge_of_bad_compl_subset ?_ hBad
  intro w hw
  have hest := hsub hw
  refine ⟨fun j ↦ ?_, fun i j hij ↦
    knn_order_approx_of_sq_dist_bounds hε hε_le (fun r ↦ norm_nonneg _) hest hij⟩
  have h := abs_le.mp (hest j)
  exact ⟨by linarith, by linarith⟩

end MainTheorems

end Papers.arxiv_2604_03831
