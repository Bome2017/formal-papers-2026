module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Fang, Feng Guo, Aman Mishra, P.
   Muthukumar, "Critical Norm Profiles for Finite-Prime Composition Operators on the Hardy Space
   of Dirichlet Series", arXiv:2608.26041 (v1), https://arxiv.org/abs/2608.26041. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedComposition.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Weighted Hankel Operators and Exact Operator Norms

This module formalizes symmetric Schur's test on `ℓ²(ℕ₀)`, the one-parameter family of weighted
Hankel operators `H_t` (`0 ≤ t ≤ 1 / 2`) on `ℓ²(ℕ₀)`, their boundedness, self-adjointness, and
Hilbert-space positivity via Vandermonde's identity, their exact operator norm
`‖H_t‖ = 2 / (1 + √(1 - 4 * t ^ 2))`, the unitary conjugation of the signed Hankel operator
`H̃_t = U H_t U`, and the isometric identification of `H_t` with the weighted composition operator
`W_{ψ_t, φ_t}` on the Hardy space `H²(𝔻)` for `φ_t(z) = t / (1 - t * z)` and
`ψ_t(z) = 1 / (1 - t * z)`.

## Main declarations

- `Papers.«arxiv-2608.26041».schurTestOp`, `Papers.«arxiv-2608.26041».isSelfAdjoint_schurTestOp`,
  `Papers.«arxiv-2608.26041».norm_schurTestOp_le`: symmetric nonnegative Schur's test on `ℓ²(ℕ₀)`.
- `Papers.«arxiv-2608.26041».weightedHankelOp`,
  `Papers.«arxiv-2608.26041».isSelfAdjoint_weightedHankelOp`,
  `Papers.«arxiv-2608.26041».isPositive_weightedHankelOp`: boundedness, self-adjointness, and
  positivity of `H_t` for `0 ≤ t ≤ 1 / 2`.
- `Papers.«arxiv-2608.26041».hankelNormProfile`, `Papers.«arxiv-2608.26041».norm_weightedHankelOp`,
  `Papers.«arxiv-2608.26041».norm_weightedHankelOp_eq_hankelNormProfile`: exact norm of `H_t`.
- `Papers.«arxiv-2608.26041».parityUnitary`, `Papers.«arxiv-2608.26041».signedHankelOp`,
  `Papers.«arxiv-2608.26041».signedHankelOp_eq_conj`,
  `Papers.«arxiv-2608.26041».norm_signedHankelOp`: signed Hankel conjugation and exact norm.
- `Papers.«arxiv-2608.26041».hankelDiskSelfMap`, `Papers.«arxiv-2608.26041».hankelDiskWeight`,
  `Papers.«arxiv-2608.26041».weightedCompositionOp_hankelDisk_eq_conj`,
  `Papers.«arxiv-2608.26041».norm_weightedCompositionOp_hankelDisk`: exact norm of `W_{ψ_t, φ_t}`
  on `TauCeti.HardySpace`.

## Source correspondence

In `arXiv:2608.26041v1` (`Affine26Aug2026.tex`, Section 2):
- Lemma 2.2: `schurTestOp`, `summable_schurTestOp_row`, `schurTestOp_def`,
  `schurTestOp_apply`, `isSelfAdjoint_schurTestOp`, `norm_schurTestOp_le`.
- Proposition 2.1: `weightedHankelOp`, `summable_weightedHankel_row`, `weightedHankelOp_def`,
  `weightedHankelOp_apply`, `isSelfAdjoint_weightedHankelOp`, `isPositive_weightedHankelOp`.
- Theorem 2.3: `hankelNormProfile`, `hankelNormProfile_def`, `hankelNormProfile_zero`,
  `hankelNormProfile_one`, `norm_weightedHankelOp`, `norm_weightedHankelOp_eq_hankelNormProfile`.
- Corollary 2.4: `parityUnitary`, `parityUnitary_apply`, `signedHankelOp`,
  `summable_signedHankel_row`, `signedHankelOp_def`, `signedHankelOp_apply`,
  `signedHankelOp_eq_conj`, `isSelfAdjoint_signedHankelOp`, `norm_signedHankelOp`,
  `norm_signedHankelOp_eq_hankelNormProfile`.
- Corollary 2.5: `hankelDiskSelfMap`, `hankelDiskSelfMap_def`, `hankelDiskWeight`,
  `hankelDiskWeight_def`, `differentiableOn_hankelDiskSelfMap`, `mapsTo_hankelDiskSelfMap`,
  `isBoundedHolomorphicOn_hankelDiskWeight`, `weightedCompositionOp_hankelDisk_eq_conj`,
  `norm_weightedCompositionOp_hankelDisk`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2608_26041

/-! ### Helper Lemmas on `ℓ²(ℕ₀)` and Isometric Conjugations -/

private lemma summable_norm_sq_lp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun k : ℕ ↦ ‖x k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by norm_num)

private lemma tsum_norm_sq_lp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma single_eq_smul_one (k : ℕ) (c : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 k c = c • lp.single 2 k 1 := by
  ext j; simp [lp.single_apply, Pi.single_apply]

private lemma clm_lp_ext_single {S T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (h : ∀ j k : ℕ, S (lp.single 2 k 1) j = T (lp.single 2 k 1) j) : S = T := by
  have hsingle : ∀ k : ℕ, S (lp.single 2 k 1) = T (lp.single 2 k 1) := fun k ↦ by ext j; exact h j k
  ext x j
  have hx : HasSum (fun k : ℕ ↦ x k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1) x := by
    simpa only [← single_eq_smul_one] using lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
  have heq : S x = T x := (hx.mapL S).unique (by simpa only [map_smul, hsingle] using hx.mapL T)
  rw [heq]

private lemma clm_lp_adjoint_single (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (j k : ℕ) :
    T.adjoint (lp.single 2 k 1) j = starRingEnd ℂ (T (lp.single 2 j 1) k) := by
  have h1 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 j 1, T.adjoint (lp.single 2 k 1)⟫_ℂ =
      T.adjoint (lp.single 2 k 1) j := by rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  have h2 : ⟪T (lp.single 2 j 1), lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1⟫_ℂ =
      starRingEnd ℂ (T (lp.single 2 j 1) k) := by
    rw [lp.inner_single_right]; simp [RCLike.inner_apply]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, h2]

private lemma opNorm_conj_linearIsometryEquiv {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (U : E₂ ≃ₗᵢ[ℂ] E₃) (V : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₂ →L[ℂ] E₂) :
    ‖(U : E₂ →L[ℂ] E₃).comp (T.comp (V : E₁ →L[ℂ] E₂))‖ = ‖T‖ := by
  set S := (U : E₂ →L[ℂ] E₃).comp (T.comp (V : E₁ →L[ℂ] E₂))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T) fun x ↦ ?_
    change ‖U (T (V x))‖ ≤ ‖T‖ * ‖x‖
    rw [U.norm_map, ← V.norm_map x]
    exact T.le_opNorm (V x)
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) fun y ↦ ?_
    have hy : T y = U.symm (S (V.symm y)) := by simp [S]
    rw [hy, U.symm.norm_map, ← V.symm.norm_map y]
    exact S.le_opNorm (V.symm y)

/-! ### 1. Symmetric Schur's Test on `ℓ²(ℕ₀)` -/

section SchurTest

private lemma schur_entry_mul_le {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ}
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (j k : ℕ) :
    a j k * p j ≤ M * p k := by
  rw [hsym j k]
  exact ((hsum k).le_tsum j fun m _ ↦ mul_nonneg (hnonneg k m) (hp m).le).trans (hbound k)

private lemma summable_schur_weighted_sq {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ}
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    Summable fun k : ℕ ↦ a k j * p j * (‖x k‖ ^ 2 / p k) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (hnonneg k j) (hp j).le)
      (div_nonneg (sq_nonneg _) (hp k).le))
    (fun k ↦ ?_) ((summable_norm_sq_lp x).mul_left M)
  have hent := schur_entry_mul_le hsym hnonneg hp hsum hbound j k
  rw [hsym j k] at hent
  calc a k j * p j * (‖x k‖ ^ 2 / p k) = (a k j * p j / p k) * ‖x k‖ ^ 2 := by ring
    _ ≤ M * ‖x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp k)).mpr hent) (sq_nonneg _)

private lemma sum_schur_row_le_sqrt {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ)
    (s : Finset ℕ) :
    ∑ k ∈ s, a j k * ‖x k‖ ≤ √(M * ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k)) := by
  have hgp := summable_schur_weighted_sq hsym hnonneg hp hsum hbound x j
  set B := ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k)
  let u : ℕ → ℝ := fun k ↦ √(a j k * p k / p j)
  let v : ℕ → ℝ := fun k ↦ √(a k j * p j * (‖x k‖ ^ 2 / p k))
  have huv : ∀ k : ℕ, a j k * ‖x k‖ = u k * v k := fun k ↦ by
    have hpj : (p j : ℝ) ≠ 0 := (hp j).ne'
    have hpk : (p k : ℝ) ≠ 0 := (hp k).ne'
    have h1 : 0 ≤ a j k * p k / p j := div_nonneg (mul_nonneg (hnonneg j k) (hp k).le) (hp j).le
    rw [← Real.sqrt_mul h1]
    have hprod : (a j k * p k / p j) * (a k j * p j * (‖x k‖ ^ 2 / p k)) =
        (a j k * ‖x k‖) ^ 2 := by
      rw [← hsym j k]; field_simp
    rw [hprod, Real.sqrt_sq (mul_nonneg (hnonneg j k) (norm_nonneg _))]
  have hu_sq : ∑ k ∈ s, u k ^ 2 ≤ M := by
    have h1 : ∑ k ∈ s, u k ^ 2 = (∑ k ∈ s, a j k * p k) / p j := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦
        Real.sq_sqrt (div_nonneg (mul_nonneg (hnonneg j k) (hp k).le) (hp j).le)
    rw [h1, div_le_iff₀ (hp j)]
    exact ((hsum j).sum_le_tsum s fun k _ ↦ mul_nonneg (hnonneg j k) (hp k).le).trans (hbound j)
  have hv_sq : ∑ k ∈ s, v k ^ 2 ≤ B := by
    have h1 : ∑ k ∈ s, v k ^ 2 = ∑ k ∈ s, a k j * p j * (‖x k‖ ^ 2 / p k) :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt
        (mul_nonneg (mul_nonneg (hnonneg k j) (hp j).le) (div_nonneg (sq_nonneg _) (hp k).le))
    rw [h1]
    exact hgp.sum_le_tsum s fun k _ ↦
      mul_nonneg (mul_nonneg (hnonneg k j) (hp j).le) (div_nonneg (sq_nonneg _) (hp k).le)
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ k ∈ s, a j k * ‖x k‖) ^ 2 = (∑ k ∈ s, u k * v k) ^ 2 := by simp_rw [huv]
    _ ≤ (∑ k ∈ s, u k ^ 2) * (∑ k ∈ s, v k ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s u v
    _ ≤ M * B := mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM.le

private lemma summable_norm_schur_row {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    Summable fun k : ℕ ↦ a j k * ‖x k‖ :=
  summable_of_sum_le (fun k ↦ mul_nonneg (hnonneg j k) (norm_nonneg _))
    (sum_schur_row_le_sqrt hsym hnonneg hp hM hsum hbound x j)

/-- Under the hypotheses of symmetric Schur's test, every row series
`∑' k, (a j k : ℂ) * x k` converges in `ℂ` for `x ∈ ℓ²(ℕ₀)`. -/
theorem summable_schurTestOp_row {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    Summable fun k ↦ (a j k : ℂ) * x k := by
  refine Summable.of_norm_bounded (summable_norm_schur_row hsym hnonneg hp hM hsum hbound x j)
    fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg j k)]

private lemma summable_sq_and_tsum_le_schur {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    let y : ℕ → ℂ := fun j ↦ ∑' k : ℕ, (a j k : ℂ) * x k
    Summable (fun j : ℕ ↦ ‖y j‖ ^ 2) ∧ (∑' j : ℕ, ‖y j‖ ^ 2) ≤ M ^ 2 * ‖x‖ ^ 2 := by
  intro y
  have hy_row : ∀ j : ℕ, ‖y j‖ ^ 2 ≤ M * ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k) := fun j ↦ by
    have hrow := summable_norm_schur_row hsym hnonneg hp hM hsum hbound x j
    set B := ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k)
    have hnorm_le : ‖y j‖ ≤ ∑' k : ℕ, a j k * ‖x k‖ := by
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
      · simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg j _)] using hrow
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg j k)]
    have htsum_le : ∑' k : ℕ, a j k * ‖x k‖ ≤ √(M * B) :=
      hrow.tsum_le_of_sum_le (sum_schur_row_le_sqrt hsym hnonneg hp hM hsum hbound x j)
    have hMB0 : 0 ≤ M * B := mul_nonneg hM.le (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (hnonneg k j) (hp j).le) (div_nonneg (sq_nonneg _) (hp k).le))
    exact (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans htsum_le) 2).trans_eq
      (Real.sq_sqrt hMB0)
  have hfin : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖y j‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := fun N ↦ by
    have hstep1 : ∑ j ∈ Finset.range N, ‖y j‖ ^ 2 ≤
        M * ∑ j ∈ Finset.range N, ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hy_row j
    have hcomm : (∑ j ∈ Finset.range N, ∑' k : ℕ, a k j * p j * (‖x k‖ ^ 2 / p k)) =
        ∑' k : ℕ, ∑ j ∈ Finset.range N, a k j * p j * (‖x k‖ ^ 2 / p k) :=
      (Summable.tsum_finsetSum fun j _ ↦
        summable_schur_weighted_sq hsym hnonneg hp hsum hbound x j).symm
    have hsum_fin : Summable fun k : ℕ ↦
        ∑ j ∈ Finset.range N, a k j * p j * (‖x k‖ ^ 2 / p k) :=
      summable_sum fun j _ ↦ summable_schur_weighted_sq hsym hnonneg hp hsum hbound x j
    have hstep2 : (∑' k : ℕ, ∑ j ∈ Finset.range N, a k j * p j * (‖x k‖ ^ 2 / p k)) ≤
        M * ‖x‖ ^ 2 := by
      rw [← tsum_norm_sq_lp x, ← tsum_mul_left]
      refine hsum_fin.tsum_le_tsum (fun k ↦ ?_) ((summable_norm_sq_lp x).mul_left M)
      rw [← Finset.sum_mul]
      have hk_sum : ∑ j ∈ Finset.range N, a k j * p j ≤ M * p k :=
        ((hsum k).sum_le_tsum (Finset.range N) fun j _ ↦
          mul_nonneg (hnonneg k j) (hp j).le).trans (hbound k)
      calc (∑ j ∈ Finset.range N, a k j * p j) * (‖x k‖ ^ 2 / p k)
          ≤ (M * p k) * (‖x k‖ ^ 2 / p k) :=
            mul_le_mul_of_nonneg_right hk_sum (div_nonneg (sq_nonneg _) (hp k).le)
        _ = M * ‖x k‖ ^ 2 := by have := (hp k).ne'; field_simp
    refine hstep1.trans ?_
    rw [hcomm]
    calc M * ∑' k : ℕ, ∑ j ∈ Finset.range N, a k j * p j * (‖x k‖ ^ 2 / p k)
        ≤ M * (M * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hstep2 hM.le
      _ = M ^ 2 * ‖x‖ ^ 2 := by ring
  have hsum_y : Summable fun j : ℕ ↦ ‖y j‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum_y, hsum_y.tsum_le_of_sum_range_le hfin⟩

private def schurTestFun (a : ℕ → ℕ → ℝ) (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (M : ℝ) (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun j ↦ ∑' k : ℕ, (a j k : ℂ) * x k,
    memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (summable_sq_and_tsum_le_schur hsym hnonneg hp hM hsum hbound x).1)⟩

/-- **Symmetric Schur's test operator on `ℓ²(ℕ₀)`**: given a symmetric nonnegative real matrix
`a : ℕ → ℕ → ℝ`, positive weights `p : ℕ → ℝ`, and `M > 0` satisfying
`∑' k, a j k * p k ≤ M * p j` for every `j`, `schurTestOp` is the bounded linear operator on
`lp (fun _ : ℕ ↦ ℂ) 2` acting coordinatewise by `(A x)_j = ∑' k, a_{j,k} * x_k`. -/
def schurTestOp (a : ℕ → ℕ → ℝ) (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (M : ℝ) (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := schurTestFun a hsym hnonneg p hp M hM hsum hbound
      map_add' := fun x y ↦ by
        ext j
        change (∑' k : ℕ, (a j k : ℂ) * (x + y) k) =
          (∑' k : ℕ, (a j k : ℂ) * x k) + ∑' k : ℕ, (a j k : ℂ) * y k
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_schurTestOp_row hsym hnonneg hp hM hsum hbound x j).tsum_add
          (summable_schurTestOp_row hsym hnonneg hp hM hsum hbound y j)
      map_smul' := fun c x ↦ by
        ext j
        change (∑' k : ℕ, (a j k : ℂ) * (c • x) k) = c * ∑' k : ℕ, (a j k : ℂ) * x k
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have h : (fun k : ℕ ↦ (a j k : ℂ) * (c * x k)) =
            fun k : ℕ ↦ c * ((a j k : ℂ) * x k) := by ext k; ring
        rw [h, tsum_mul_left] }
    M
    (fun x ↦ by
      have hsq : ‖schurTestFun a hsym hnonneg p hp M hM hsum hbound x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
        rw [← tsum_norm_sq_lp]
        exact (summable_sq_and_tsum_le_schur hsym hnonneg hp hM hsum hbound x).2
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le,
        Real.sqrt_sq (norm_nonneg x)] at hsqrt)

/-- Sequence-level formula for `schurTestOp`. -/
theorem schurTestOp_def (a : ℕ → ℕ → ℝ) (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (M : ℝ) (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(schurTestOp a hsym hnonneg p hp M hM hsum hbound x) =
      fun j : ℕ ↦ ∑' k : ℕ, (a j k : ℂ) * x k := by rfl

/-- Coordinatewise action of `schurTestOp`: `(A x) j = ∑' k, (a j k : ℂ) * x k`. -/
@[simp, grind =]
theorem schurTestOp_apply {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    schurTestOp a hsym hnonneg p hp M hM hsum hbound x j = ∑' k : ℕ, (a j k : ℂ) * x k := by rfl

private lemma schurTestOp_single {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) (j k : ℕ) :
    schurTestOp a hsym hnonneg p hp M hM hsum hbound (lp.single 2 k 1) j = (a j k : ℂ) := by
  rw [schurTestOp_apply, tsum_eq_single k fun m hm ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hm, mul_zero]]
  rw [lp.single_apply, Pi.single_eq_same, mul_one]

/-- Every symmetric nonnegative Schur-test operator on `ℓ²(ℕ₀)` is self-adjoint. -/
theorem isSelfAdjoint_schurTestOp {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) :
    IsSelfAdjoint (schurTestOp a hsym hnonneg p hp M hM hsum hbound) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine clm_lp_ext_single fun j k ↦ ?_
  rw [clm_lp_adjoint_single, schurTestOp_single, schurTestOp_single, Complex.conj_ofReal, hsym k j]

/-- **Symmetric Schur's test norm bound**: `‖schurTestOp ...‖ ≤ M`. -/
theorem norm_schurTestOp_le {a : ℕ → ℕ → ℝ} (hsym : ∀ j k, a j k = a k j)
    (hnonneg : ∀ j k, 0 ≤ a j k) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M)
    (hsum : ∀ j, Summable fun k ↦ a j k * p k)
    (hbound : ∀ j, (∑' k, a j k * p k) ≤ M * p j) :
    ‖schurTestOp a hsym hnonneg p hp M hM hsum hbound‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM.le _

end SchurTest

/-! ### 2. Weighted Hankel Operators `H_t` and Positivity -/

section WeightedHankel

private def hankelMatrix (t : ℝ) (j k : ℕ) : ℝ :=
  (Nat.choose (j + k) j : ℝ) * t ^ (j + k)

private lemma hankelMatrix_symm (t : ℝ) (j k : ℕ) :
    hankelMatrix t j k = hankelMatrix t k j := by
  simp only [hankelMatrix]; rw [add_comm j k, Nat.choose_symm_add]

private lemma hankelMatrix_nonneg {t : ℝ} (ht0 : 0 ≤ t) (j k : ℕ) :
    0 ≤ hankelMatrix t j k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)

private lemma hasSum_hankelMatrix_mul_pow {t r : ℝ} (hr : |r| < 1) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (Nat.choose (j + k) j : ℝ) * t ^ j * r ^ k)
      (t ^ j / (1 - r) ^ (j + 1)) := by
  have h1 : HasSum (fun k : ℕ ↦ (Nat.choose (k + j) j : ℝ) * r ^ k)
      (1 / (1 - r) ^ (j + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one j (by simpa [Real.norm_eq_abs] using hr)
  convert h1.mul_left (t ^ j) using 1
  · ext k; rw [add_comm k j]; ring
  · ring

private lemma hasSum_hankelMatrix_const_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (j : ℕ) :
    HasSum (fun k : ℕ ↦ hankelMatrix t j k * 1) (t ^ j / (1 - t) ^ (j + 1)) := by
  have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht0]; linarith
  convert hasSum_hankelMatrix_mul_pow (t := t) (r := t) ht_abs j using 1
  ext k; simp only [hankelMatrix, mul_one, pow_add]; ring

private lemma tsum_hankelMatrix_const_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (j : ℕ) :
    (∑' k : ℕ, hankelMatrix t j k * 1) ≤ 2 * 1 := by
  rw [(hasSum_hankelMatrix_const_one ht0 ht1 j).tsum_eq]
  have h1t_pos : 0 < 1 - t := by linarith
  have hpow : (t / (1 - t)) ^ j ≤ 1 :=
    pow_le_one₀ (div_nonneg ht0 h1t_pos.le) ((div_le_one h1t_pos).mpr (by linarith))
  have hinv : (1 - t)⁻¹ ≤ 2 := (inv_le_comm₀ h1t_pos (by norm_num)).mpr (by linarith)
  calc t ^ j / (1 - t) ^ (j + 1) = (1 - t)⁻¹ * (t / (1 - t)) ^ j := by
        rw [pow_succ', div_pow]; field_simp
    _ ≤ 2 * 1 := mul_le_mul hinv hpow (pow_nonneg (div_nonneg ht0 h1t_pos.le) j) (by norm_num)

/-- **Weighted Hankel operator `H_t` on `ℓ²(ℕ₀)`**: for `0 ≤ t ≤ 1 / 2`,
`weightedHankelOp t ht0 ht1` is the bounded linear operator on `lp (fun _ : ℕ ↦ ℂ) 2` with matrix
entries `(H_t)_{j,k} = Nat.choose (j + k) j * t ^ (j + k)`. -/
def weightedHankelOp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  schurTestOp (hankelMatrix t) (hankelMatrix_symm t) (hankelMatrix_nonneg ht0)
    (fun _ ↦ 1) (fun _ ↦ one_pos) 2 two_pos
    (fun j ↦ (hasSum_hankelMatrix_const_one ht0 ht1 j).summable)
    (tsum_hankelMatrix_const_one_le ht0 ht1)

/-- Absolute convergence / summability of the `j`-th row series defining `weightedHankelOp`. -/
theorem summable_weightedHankel_row {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    Summable fun k : ℕ ↦ (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k := by
  have h := summable_schurTestOp_row (hankelMatrix_symm t) (hankelMatrix_nonneg ht0)
    (fun _ : ℕ ↦ one_pos) two_pos
    (fun m ↦ (hasSum_hankelMatrix_const_one ht0 ht1 m).summable)
    (tsum_hankelMatrix_const_one_le ht0 ht1) x j
  simpa only [hankelMatrix, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using h

/-- Sequence-level formula for `weightedHankelOp`. -/
theorem weightedHankelOp_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(weightedHankelOp t ht0 ht1 x) =
      fun j : ℕ ↦ ∑' k : ℕ, (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k := by
  ext j
  change schurTestOp _ _ _ _ _ _ _ _ _ x j = _
  rw [schurTestOp_apply]
  exact tsum_congr fun k ↦ by simp [hankelMatrix]

/-- Coordinatewise action of `weightedHankelOp`:
`(weightedHankelOp t ht0 ht1 x) j = ∑' k, (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k`. -/
@[simp, grind =]
theorem weightedHankelOp_apply {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    weightedHankelOp t ht0 ht1 x j =
      ∑' k : ℕ, (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k :=
  congr_fun (weightedHankelOp_def t ht0 ht1 x) j

/-- For `0 ≤ t ≤ 1 / 2`, the weighted Hankel operator `H_t` is self-adjoint on `ℓ²(ℕ₀)`. -/
theorem isSelfAdjoint_weightedHankelOp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    IsSelfAdjoint (weightedHankelOp t ht0 ht1) :=
  isSelfAdjoint_schurTestOp (hankelMatrix_symm t) (hankelMatrix_nonneg ht0)
    (fun _ ↦ one_pos) two_pos
    (fun j ↦ (hasSum_hankelMatrix_const_one ht0 ht1 j).summable)
    (tsum_hankelMatrix_const_one_le ht0 ht1)

private lemma choose_add_eq_sum_range {N j k : ℕ} (hj : j < N) :
    (j + k).choose j = ∑ l ∈ Finset.range N, j.choose l * k.choose l := by
  rw [Nat.add_choose_eq j k j, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrefl : (∑ i ∈ Finset.range (j + 1), j.choose i * k.choose (j - i)) =
      ∑ l ∈ Finset.range (j + 1), j.choose l * k.choose l := by
    have hsym : (∑ i ∈ Finset.range (j + 1), j.choose i * k.choose (j - i)) =
        ∑ i ∈ Finset.range (j + 1), j.choose (j - i) * k.choose (j - i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi)]
    rw [hsym]
    simpa using Finset.sum_range_reflect (fun l ↦ j.choose l * k.choose l) (j + 1)
  rw [hrefl]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj)) fun l _ hl ↦ ?_
  have hjl : j < l := by simp only [Finset.mem_range, not_lt] at hl; omega
  rw [Nat.choose_eq_zero_of_lt hjl, zero_mul]

/-- For `0 ≤ t ≤ 1 / 2`, the weighted Hankel operator `H_t` is a positive operator on `ℓ²(ℕ₀)`. -/
theorem isPositive_weightedHankelOp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (weightedHankelOp t ht0 ht1).IsPositive := by
  set H := weightedHankelOp t ht0 ht1
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_weightedHankelOp ht0 ht1, fun x ↦ ?_⟩
  let xN : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ ∑ k ∈ Finset.range N, lp.single 2 k (x k)
  have hxN_lim : Tendsto xN atTop (𝓝 x) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x).tendsto_sum_nat
  have hcont : Continuous (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ H.reApplyInnerSelf y) := by
    change Continuous fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ RCLike.re ⟪H y, y⟫_ℂ; fun_prop
  refine ge_of_tendsto (hcont.tendsto x |>.comp hxN_lim) (Filter.Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply, ContinuousLinearMap.reApplyInnerSelf_apply]
  have hsingle_entry : ∀ k j : ℕ,
      ⟪H (lp.single 2 k (x k)), lp.single 2 j (x j)⟫_ℂ =
        starRingEnd ℂ (x k) * x j * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) := fun k j ↦ by
    rw [single_eq_smul_one k (x k), map_smul, inner_smul_left, lp.inner_single_right,
      weightedHankelOp_apply,
      tsum_eq_single k fun m hm ↦ by rw [lp.single_apply, Pi.single_eq_of_ne hm, mul_zero]]
    rw [lp.single_apply, Pi.single_eq_same, mul_one, RCLike.inner_apply]
    simp only [map_mul, Complex.conj_natCast, map_pow, Complex.conj_ofReal]; ring
  have hexpand : ⟪H (xN N), xN N⟫_ℂ =
      ∑ l ∈ Finset.range N,
        starRingEnd ℂ (∑ k ∈ Finset.range N, (k.choose l : ℂ) * (t : ℂ) ^ k * x k) *
          (∑ j ∈ Finset.range N, (j.choose l : ℂ) * (t : ℂ) ^ j * x j) := by
    have hsum1 : ⟪H (xN N), xN N⟫_ℂ =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          starRingEnd ℂ (x k) * x j * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) := by
      change ⟪H (∑ k ∈ Finset.range N, lp.single 2 k (x k)),
          ∑ j ∈ Finset.range N, lp.single 2 j (x j)⟫_ℂ = _
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsingle_entry k j
    rw [hsum1]
    have hstep : (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        starRingEnd ℂ (x k) * x j * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k)) =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          ((k.choose l : ℂ) * (t : ℂ) ^ k * starRingEnd ℂ (x k)) *
            ((j.choose l : ℂ) * (t : ℂ) ^ j * x j) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [choose_add_eq_sum_range (Finset.mem_range.mp hj), Nat.cast_sum, pow_add,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
    rw [hstep]
    trans ∑ l ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((k.choose l : ℂ) * (t : ℂ) ^ k * starRingEnd ℂ (x k)) *
          ((j.choose l : ℂ) * (t : ℂ) ^ j * x j)
    · exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_mul_sum, map_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [map_mul, Complex.conj_natCast, map_pow, Complex.conj_ofReal]
  rw [hexpand, RCLike.re_eq_complex_re, Complex.re_sum]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  set z := ∑ j ∈ Finset.range N, (j.choose l : ℂ) * (t : ℂ) ^ j * x j
  have hz : (starRingEnd ℂ z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hz]; exact Complex.normSq_nonneg z

end WeightedHankel

/-! ### 3. Exact Operator Norm of `H_t` -/

section NormWeightedHankel

/-- **Critical Hankel norm profile** `r ↦ 2 / (1 + √(1 - r ^ 2))`, giving `‖H_t‖` at `r = 2 * t`. -/
def hankelNormProfile (r : ℝ) : ℝ :=
  2 / (1 + √(1 - r ^ 2))

/-- Definitional unfolding of `hankelNormProfile`. -/
theorem hankelNormProfile_def (r : ℝ) :
    hankelNormProfile r = 2 / (1 + √(1 - r ^ 2)) := by rfl

/-- Evaluation of `hankelNormProfile` at `r = 0`: `hankelNormProfile 0 = 1`. -/
@[simp, grind =]
theorem hankelNormProfile_zero : hankelNormProfile 0 = 1 := by
  norm_num [hankelNormProfile]

/-- Evaluation of `hankelNormProfile` at `r = 1`: `hankelNormProfile 1 = 2`. -/
@[simp, grind =]
theorem hankelNormProfile_one : hankelNormProfile 1 = 2 := by
  norm_num [hankelNormProfile]

private lemma norm_weightedHankelOp_zero (ht0 : (0 : ℝ) ≤ 0) (ht1 : (0 : ℝ) ≤ 1 / 2) :
    ‖weightedHankelOp 0 ht0 ht1‖ = 1 := by
  set H₀ := weightedHankelOp 0 ht0 ht1
  have happly : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, H₀ x = lp.single 2 0 (x 0) := fun x ↦ by
    ext j
    rw [weightedHankelOp_apply, lp.single_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]; simp
    · have h0 : ∀ k : ℕ, (Nat.choose (j + k) j : ℂ) * (0 : ℂ) ^ (j + k) * x k = 0 := fun k ↦ by
        have hjk : j + k ≠ 0 := by omega
        simp [zero_pow hjk]
      simp [h0, Pi.single_eq_of_ne hj]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound H₀ zero_le_one fun x ↦ ?_
    rw [happly x, lp.norm_single two_pos, one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x 0
  · let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single two_pos]
    have hHe₀ : ‖H₀ e₀‖ = 1 := by simp [happly e₀, e₀, lp.norm_single two_pos]
    have hle := H₀.le_opNorm e₀
    rwa [he₀, hHe₀, mul_one] at hle

private def geomLpVec (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ (a : ℂ) ^ k,
    memℓp_gen (by
      have ha2 : a ^ 2 < 1 := by nlinarith
      refine (summable_geometric_of_lt_one (sq_nonneg a) ha2).congr fun k ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ha0, ← pow_mul, ← pow_mul, mul_comm 2 k])⟩

@[simp]
private lemma geomLpVec_apply (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    geomLpVec a ha0 ha1 k = (a : ℂ) ^ k := rfl

private lemma geomLpVec_norm_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < ‖geomLpVec a ha0 ha1‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have h0 : geomLpVec a ha0 ha1 0 = 0 := by rw [h]; rfl
  simp at h0

private lemma weightedHankelOp_geomLpVec_lt_half {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1 / 2) :
    let s := √(1 - 4 * t ^ 2)
    let a := (1 - s) / (2 * t)
    let lam := 2 / (1 + s)
    ∃ (ha_pos : 0 < a) (ha1 : a < 1),
      (∀ j : ℕ, HasSum (fun k : ℕ ↦ hankelMatrix t j k * a ^ k) (lam * a ^ j)) ∧
      weightedHankelOp t ht_pos.le ht_lt.le (geomLpVec a ha_pos.le ha1) =
        (lam : ℂ) • geomLpVec a ha_pos.le ha1 := by
  intro s a lam
  have hdisc_pos : 0 < 1 - 4 * t ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = 1 - 4 * t ^ 2 := Real.sq_sqrt hdisc_pos.le
  have ha_alt : a = (2 * t) / (1 + s) := by
    have h1s : 1 + s ≠ 0 := by linarith
    have h2t : 2 * t ≠ 0 := by linarith
    dsimp only [a]; field_simp; nlinarith [hs_sq]
  have ha_pos : 0 < a := by rw [ha_alt]; positivity
  have ha1 : a < 1 := by rw [ha_alt, div_lt_one (by linarith)]; linarith
  have hat_lt : |a * t| < 1 := by rw [abs_of_pos (mul_pos ha_pos ht_pos)]; nlinarith
  have h1at : 1 - a * t = (1 + s) / 2 := by
    have h2t : 2 * t ≠ 0 := by linarith
    dsimp only [a]; field_simp; ring
  have hquot : t / (1 - a * t) = a := by
    rw [h1at, ha_alt]; have : 1 + s ≠ 0 := by linarith
    field_simp
  have hinv : 1 / (1 - a * t) = lam := by
    rw [h1at]; have : 1 + s ≠ 0 := by linarith
    dsimp only [lam]; field_simp
  have hrow : ∀ j : ℕ, HasSum (fun k : ℕ ↦ hankelMatrix t j k * a ^ k) (lam * a ^ j) := fun j ↦ by
    have h1 := hasSum_hankelMatrix_mul_pow (t := t) (r := a * t) hat_lt j
    have hval : t ^ j / (1 - a * t) ^ (j + 1) = lam * a ^ j := by
      have : 1 - a * t ≠ 0 := by rw [h1at]; linarith
      calc t ^ j / (1 - a * t) ^ (j + 1) = (1 / (1 - a * t)) * (t / (1 - a * t)) ^ j := by
            rw [pow_succ', div_pow]; field_simp
        _ = lam * a ^ j := by rw [hinv, hquot]
    rw [hval] at h1
    exact h1.congr_fun fun k ↦ by simp only [hankelMatrix, mul_pow, pow_add]; ring
  refine ⟨ha_pos, ha1, hrow, ?_⟩
  ext j
  rw [weightedHankelOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hc : HasSum (fun k : ℕ ↦ ((hankelMatrix t j k * a ^ k : ℝ) : ℂ))
      ((lam * a ^ j : ℝ) : ℂ) := (hrow j).mapL Complex.ofRealCLM
  have hceq : (fun k : ℕ ↦ (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) *
      geomLpVec a ha_pos.le ha1 k) =
      fun k : ℕ ↦ ((hankelMatrix t j k * a ^ k : ℝ) : ℂ) := by
    ext k; simp [hankelMatrix]
  rw [hceq, hc.tsum_eq]; simp

private lemma norm_weightedHankelOp_lt_half {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1 / 2) :
    ‖weightedHankelOp t ht_pos.le ht_lt.le‖ = 2 / (1 + √(1 - 4 * t ^ 2)) := by
  let s := √(1 - 4 * t ^ 2)
  let lam := 2 / (1 + s)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  obtain ⟨ha_pos, ha1, hrow, heig⟩ := weightedHankelOp_geomLpVec_lt_half ht_pos ht_lt
  let a := (1 - s) / (2 * t)
  refine le_antisymm ?_ ?_
  · set S := schurTestOp (hankelMatrix t) (hankelMatrix_symm t) (hankelMatrix_nonneg ht_pos.le)
      (fun k ↦ a ^ k) (fun k ↦ pow_pos ha_pos k) lam hlam_pos
      (fun j ↦ (hrow j).summable) (fun j ↦ (hrow j).tsum_eq.le)
    have hHS : weightedHankelOp t ht_pos.le ht_lt.le = S := by
      ext x j; rw [weightedHankelOp_apply, schurTestOp_apply]
      exact tsum_congr fun k ↦ by simp [hankelMatrix]
    rw [hHS]; exact norm_schurTestOp_le _ _ _ hlam_pos _ _
  · let v := geomLpVec a ha_pos.le ha1
    have hle := (weightedHankelOp t ht_pos.le ht_lt.le).le_opNorm v
    rw [heig, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at hle
    exact le_of_mul_le_mul_right hle (geomLpVec_norm_pos ha_pos.le ha1)

/-- **Exact operator norm of the weighted Hankel operator `H_t`**:
for every `0 ≤ t ≤ 1 / 2`, `‖H_t‖ = 2 / (1 + √(1 - 4 * t ^ 2))`. -/
theorem norm_weightedHankelOp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖weightedHankelOp t ht0 ht1‖ = 2 / (1 + √(1 - 4 * t ^ 2)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [norm_weightedHankelOp_zero ht0 ht1]; norm_num
  rcases lt_or_eq_of_le ht1 with ht_lt | rfl
  · exact norm_weightedHankelOp_lt_half ht_pos ht_lt
  · have h_rhs : 2 / (1 + √(1 - 4 * (1 / 2 : ℝ) ^ 2)) = 2 := by norm_num
    rw [h_rhs]
    set H_half := weightedHankelOp (1 / 2) ht0 ht1
    refine le_antisymm ?_ ?_
    · exact norm_schurTestOp_le (hankelMatrix_symm (1 / 2)) (hankelMatrix_nonneg ht0)
        (fun _ ↦ one_pos) two_pos
        (fun j ↦ (hasSum_hankelMatrix_const_one ht0 ht1 j).summable)
        (tsum_hankelMatrix_const_one_le ht0 ht1)
    · have hlim : Tendsto (fun u : ℝ ↦ 2 / (1 + √(1 - 4 * u ^ 2))) (𝓝[<] (1 / 2)) (𝓝 2) := by
        have hc : ContinuousAt (fun u : ℝ ↦ 2 / (1 + √(1 - 4 * u ^ 2))) (1 / 2) := by
          have hden : 1 + √(1 - 4 * (1 / 2 : ℝ) ^ 2) ≠ 0 := by norm_num
          fun_prop (disch := exact hden)
        simpa only [h_rhs] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u ⟨hu0, hu1⟩
      let s := √(1 - 4 * u ^ 2)
      let lam := 2 / (1 + s)
      have hlam_pos : 0 < lam := by
        dsimp only [lam]; have : 0 ≤ s := Real.sqrt_nonneg _; positivity
      obtain ⟨ha_pos, ha1, hrow, heig⟩ := weightedHankelOp_geomLpVec_lt_half hu0 hu1
      let a := (1 - s) / (2 * u)
      let v := geomLpVec a ha_pos.le ha1
      have hcoord_le : ∀ j : ℕ,
          ‖weightedHankelOp u hu0.le hu1.le v j‖ ≤ ‖H_half v j‖ := fun j ↦ by
        have ha_half_lt : |a / 2| < 1 := by rw [abs_of_pos (by linarith)]; linarith
        have hsum_half_r : Summable fun k : ℕ ↦ hankelMatrix (1 / 2) j k * a ^ k :=
          (hasSum_hankelMatrix_mul_pow (t := 1 / 2) (r := a / 2) ha_half_lt j).summable.congr
            fun k ↦ by simp only [hankelMatrix, div_pow, pow_add]; ring
        have h_half_eq : H_half v j = ((∑' k : ℕ, hankelMatrix (1 / 2) j k * a ^ k : ℝ) : ℂ) := by
          rw [weightedHankelOp_apply, Complex.ofReal_tsum]
          refine tsum_congr fun k ↦ ?_
          dsimp only [v, hankelMatrix]; rw [geomLpVec_apply]; push_cast; ring
        have h_u_eq : weightedHankelOp u hu0.le hu1.le v j = ((lam * a ^ j : ℝ) : ℂ) := by
          rw [heig, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          dsimp only [v, lam, a, s]; rw [geomLpVec_apply]; push_cast; rfl
        have hle_real : lam * a ^ j ≤ ∑' k : ℕ, hankelMatrix (1 / 2) j k * a ^ k := by
          rw [← (hrow j).tsum_eq]
          refine (hrow j).summable.tsum_le_tsum (fun k ↦ ?_) hsum_half_r
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha_pos.le k)
          simp only [hankelMatrix]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1.le (j + k))
            (Nat.cast_nonneg _)
        have hlam_aj_nonneg : 0 ≤ lam * a ^ j := mul_nonneg hlam_pos.le (pow_nonneg ha_pos.le j)
        rw [h_u_eq, h_half_eq, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hlam_aj_nonneg, Real.norm_of_nonneg (hlam_aj_nonneg.trans hle_real)]
        exact hle_real
      have hnorm_sq_le : ‖weightedHankelOp u hu0.le hu1.le v‖ ^ 2 ≤ ‖H_half v‖ ^ 2 := by
        rw [← tsum_norm_sq_lp, ← tsum_norm_sq_lp]
        exact (summable_norm_sq_lp _).tsum_le_tsum
          (fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord_le j) 2) (summable_norm_sq_lp _)
      have hnorm_le : lam * ‖v‖ ≤ ‖H_half‖ * ‖v‖ := by
        have h1 : ‖weightedHankelOp u hu0.le hu1.le v‖ ≤ ‖H_half v‖ := by
          have hs := Real.sqrt_le_sqrt hnorm_sq_le
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
        have h2 : ‖weightedHankelOp u hu0.le hu1.le v‖ = lam * ‖v‖ := by
          rw [heig, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
        exact (h2 ▸ h1).trans (H_half.le_opNorm v)
      exact le_of_mul_le_mul_right hnorm_le (geomLpVec_norm_pos ha_pos.le ha1)

/-- Reformulation of `norm_weightedHankelOp` in terms of `hankelNormProfile (2 * t)`. -/
theorem norm_weightedHankelOp_eq_hankelNormProfile (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖weightedHankelOp t ht0 ht1‖ = hankelNormProfile (2 * t) := by
  rw [norm_weightedHankelOp t ht0 ht1, hankelNormProfile_def]; congr 3; ring

end NormWeightedHankel

/-! ### 4. Signed Hankel Operator `H̃_t` and Unitary Parity Conjugation -/

section SignedHankel

private lemma memℓp_parity (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ (-1 : ℂ) ^ k * x k) 2 := by
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] using summable_norm_sq_lp x

/-- **Parity unitary equivalence `U` on `ℓ²(ℕ₀)`** acting by `(U x)_k = (-1) ^ k * x_k`. -/
def parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  { toFun := fun x ↦ ⟨fun k ↦ (-1 : ℂ) ^ k * x k, memℓp_parity x⟩
    invFun := fun x ↦ ⟨fun k ↦ (-1 : ℂ) ^ k * x k, memℓp_parity x⟩
    left_inv := fun x ↦ by
      ext k; change (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * x k) = x k
      rw [← mul_assoc, ← mul_pow]; norm_num
    right_inv := fun x ↦ by
      ext k; change (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * x k) = x k
      rw [← mul_assoc, ← mul_pow]; norm_num
    map_add' := fun x y ↦ by ext k; exact mul_add ((-1 : ℂ) ^ k) (x k) (y k)
    map_smul' := fun c x ↦ by
      ext k; change (-1 : ℂ) ^ k * (c * x k) = c * ((-1 : ℂ) ^ k * x k); ring
    norm_map' := fun x ↦ by
      have hsq : ‖(⟨fun k ↦ (-1 : ℂ) ^ k * x k, memℓp_parity x⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← tsum_norm_sq_lp, ← tsum_norm_sq_lp]
        exact tsum_congr fun k ↦ by change ‖(-1 : ℂ) ^ k * x k‖ ^ 2 = ‖x k‖ ^ 2; simp
      have hs := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs }

/-- Coordinatewise action of `parityUnitary`: `(U x) k = (-1) ^ k * x k`. -/
@[simp, grind =]
theorem parityUnitary_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    parityUnitary x k = (-1 : ℂ) ^ k * x k := by rfl

/-- Summability of the `j`-th row series defining the signed Hankel operator `H̃_t`. -/
theorem summable_signedHankel_row {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    Summable fun k : ℕ ↦
      (-1 : ℂ) ^ (j + k) * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k := by
  refine ((summable_weightedHankel_row ht0 ht1 (parityUnitary x) j).mul_left
    ((-1 : ℂ) ^ j)).congr fun k ↦ ?_
  rw [parityUnitary_apply, pow_add (-1 : ℂ) j k]; ring

private lemma signedHankel_row_eq_conj {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (∑' k : ℕ, (-1 : ℂ) ^ (j + k) * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k) =
      parityUnitary (weightedHankelOp t ht0 ht1 (parityUnitary x)) j := by
  rw [parityUnitary_apply, weightedHankelOp_apply, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [parityUnitary_apply, pow_add (-1 : ℂ) j k]; ring

private def signedHankelFun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun j ↦ ∑' k : ℕ,
      (-1 : ℂ) ^ (j + k) * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k,
    by
      have heq := funext (signedHankel_row_eq_conj ht0 ht1 x)
      rw [heq]; exact lp.memℓp _⟩

private lemma signedHankelFun_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    signedHankelFun t ht0 ht1 x = parityUnitary (weightedHankelOp t ht0 ht1 (parityUnitary x)) := by
  ext j; exact signedHankel_row_eq_conj ht0 ht1 x j

/-- **Signed Hankel operator `H̃_t` on `ℓ²(ℕ₀)`**: for `0 ≤ t ≤ 1 / 2`, `signedHankelOp t ht0 ht1`
is the bounded linear operator acting by
`(H̃_t x)_j = ∑' k, (-1) ^ (j + k) * Nat.choose (j + k) j * t ^ (j + k) * x_k`. -/
def signedHankelOp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := signedHankelFun t ht0 ht1
      map_add' := fun x y ↦ by simp [signedHankelFun_eq]
      map_smul' := fun c x ↦ by simp [signedHankelFun_eq] }
    ‖weightedHankelOp t ht0 ht1‖
    (fun x ↦ by
      change ‖signedHankelFun t ht0 ht1 x‖ ≤ ‖weightedHankelOp t ht0 ht1‖ * ‖x‖
      rw [signedHankelFun_eq, parityUnitary.norm_map, ← parityUnitary.norm_map x]
      exact (weightedHankelOp t ht0 ht1).le_opNorm (parityUnitary x))

/-- Sequence-level formula for `signedHankelOp`. -/
theorem signedHankelOp_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(signedHankelOp t ht0 ht1 x) =
      fun j : ℕ ↦ ∑' k : ℕ,
        (-1 : ℂ) ^ (j + k) * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k := by rfl

/-- Coordinatewise action of `signedHankelOp`. -/
@[simp, grind =]
theorem signedHankelOp_apply {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    signedHankelOp t ht0 ht1 x j =
      ∑' k : ℕ, (-1 : ℂ) ^ (j + k) * (Nat.choose (j + k) j : ℂ) * (t : ℂ) ^ (j + k) * x k := by rfl

/-- Unitary parity conjugation `H̃_t = U ∘L H_t ∘L U`. -/
theorem signedHankelOp_eq_conj {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    signedHankelOp t ht0 ht1 =
      (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).comp
        ((weightedHankelOp t ht0 ht1).comp
          (parityUnitary : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext x j; exact signedHankel_row_eq_conj ht0 ht1 x j

/-- For `0 ≤ t ≤ 1 / 2`, the signed Hankel operator `H̃_t` is self-adjoint on `ℓ²(ℕ₀)`. -/
theorem isSelfAdjoint_signedHankelOp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    IsSelfAdjoint (signedHankelOp t ht0 ht1) := by
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ↑parityUnitary
  have hU : IsSelfAdjoint U := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    refine clm_lp_ext_single fun j k ↦ ?_
    rw [clm_lp_adjoint_single]
    change starRingEnd ℂ (parityUnitary (lp.single 2 j 1) k) = parityUnitary (lp.single 2 k 1) j
    simp only [parityUnitary_apply, lp.single_apply, Pi.single_apply, map_mul, map_pow, map_neg,
      map_one]
    split_ifs with hkj hjk
    · subst hkj; simp
    · omega
    · omega
    · simp
  rw [signedHankelOp_eq_conj ht0 ht1, isSelfAdjoint_iff]
  change star (U * (weightedHankelOp t ht0 ht1 * U)) = U * (weightedHankelOp t ht0 ht1 * U)
  rw [star_mul, star_mul, hU.star_eq, (isSelfAdjoint_weightedHankelOp ht0 ht1).star_eq, mul_assoc]

/-- **Exact operator norm of the signed Hankel operator `H̃_t`**:
`‖H̃_t‖ = 2 / (1 + √(1 - 4 * t ^ 2))` for `0 ≤ t ≤ 1 / 2`. -/
theorem norm_signedHankelOp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖signedHankelOp t ht0 ht1‖ = 2 / (1 + √(1 - 4 * t ^ 2)) := by
  rw [signedHankelOp_eq_conj ht0 ht1,
    opNorm_conj_linearIsometryEquiv parityUnitary parityUnitary (weightedHankelOp t ht0 ht1),
    norm_weightedHankelOp t ht0 ht1]

/-- Reformulation of `norm_signedHankelOp` in terms of `hankelNormProfile (2 * t)`. -/
theorem norm_signedHankelOp_eq_hankelNormProfile (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖signedHankelOp t ht0 ht1‖ = hankelNormProfile (2 * t) := by
  rw [norm_signedHankelOp t ht0 ht1, hankelNormProfile_def]; congr 3; ring

end SignedHankel

/-! ### 5. Weighted Composition Realization on the Hardy Space `H²(𝔻)` -/

section HardyWeightedComposition

/-- **Linear-fractional self-map `φ_t(z) = t / (1 - t * z)`** of the open unit disk associated to
the weighted Hankel operator `H_t`. -/
def hankelDiskSelfMap (t : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) / (1 - (t : ℂ) * z)

/-- **Linear-fractional weight `ψ_t(z) = 1 / (1 - t * z)`** on the open unit disk associated to
the weighted Hankel operator `H_t`. -/
def hankelDiskWeight (t : ℝ) (z : ℂ) : ℂ :=
  1 / (1 - (t : ℂ) * z)

/-- Definitional unfolding of `hankelDiskSelfMap`. -/
theorem hankelDiskSelfMap_def (t : ℝ) (z : ℂ) :
    hankelDiskSelfMap t z = (t : ℂ) / (1 - (t : ℂ) * z) := by rfl

/-- Definitional unfolding of `hankelDiskWeight`. -/
theorem hankelDiskWeight_def (t : ℝ) (z : ℂ) :
    hankelDiskWeight t z = 1 / (1 - (t : ℂ) * z) := by rfl

private lemma half_le_norm_one_sub_mul_of_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / 2 ≤ ‖1 - (t : ℂ) * z‖ ∧ t < ‖1 - (t : ℂ) * z‖ := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have htri : 1 ≤ ‖1 - (t : ℂ) * z‖ + t * ‖z‖ := by
    calc (1 : ℝ) = ‖(1 - (t : ℂ) * z) + (t : ℂ) * z‖ := by ring_nf; simp
      _ ≤ ‖1 - (t : ℂ) * z‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = ‖1 - (t : ℂ) * z‖ + t * ‖z‖ := by rw [htz_norm]
  have htz_le : t * ‖z‖ ≤ 1 / 2 := by nlinarith [norm_nonneg z]
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · have hlt : t * ‖z‖ < t := by nlinarith
    linarith

private lemma one_sub_mul_ne_zero_of_mem_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - (t : ℂ) * z ≠ 0 := by
  intro h0
  have hle := (half_le_norm_one_sub_mul_of_mem_ball ht0 ht1 hz).1
  rw [h0, norm_zero] at hle; linarith

/-- For `0 ≤ t ≤ 1 / 2`, `hankelDiskSelfMap t` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hankelDiskSelfMap {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    DifferentiableOn ℂ (hankelDiskSelfMap t) (ball 0 1) := by
  intro z hz
  unfold hankelDiskSelfMap
  fun_prop (disch := exact one_sub_mul_ne_zero_of_mem_ball ht0 ht1 hz)

/-- For `0 ≤ t ≤ 1 / 2`, `hankelDiskSelfMap t` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_hankelDiskSelfMap {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    MapsTo (hankelDiskSelfMap t) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, hankelDiskSelfMap_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ht0]
  have hlt := (half_le_norm_one_sub_mul_of_mem_ball ht0 ht1 hz).2
  exact (div_lt_one (by linarith)).mpr hlt

/-- For `0 ≤ t ≤ 1 / 2`, `hankelDiskWeight t` is bounded and holomorphic on `Metric.ball 0 1`. -/
theorem isBoundedHolomorphicOn_hankelDiskWeight {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Complex.IsBoundedHolomorphicOn (ball 0 1) (hankelDiskWeight t) := by
  refine ⟨fun z hz ↦ ?_, 2, by norm_num, fun z hz ↦ ?_⟩
  · unfold hankelDiskWeight
    fun_prop (disch := exact one_sub_mul_ne_zero_of_mem_ball ht0 ht1 hz)
  · have hle := (half_le_norm_one_sub_mul_of_mem_ball ht0 ht1 hz).1
    rw [hankelDiskWeight_def, norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith

/-- Under the Fourier/Taylor coefficient isometry
`TauCeti.hardyBasis.repr : TauCeti.HardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`,
the weighted composition operator `W_{ψ_t, φ_t}` on `H²(𝔻)` is unitarily conjugate to `H_t`. -/
theorem weightedCompositionOp_hankelDisk_eq_conj {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    PaperLib.HardySpace.weightedCompositionOp (hankelDiskWeight t)
        (isBoundedHolomorphicOn_hankelDiskWeight ht0 ht1) (hankelDiskSelfMap t)
        (differentiableOn_hankelDiskSelfMap ht0 ht1) (mapsTo_hankelDiskSelfMap ht0 ht1) =
      (TauCeti.hardyBasis.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] TauCeti.HardySpace).comp
        ((weightedHankelOp t ht0 ht1).comp
          (TauCeti.hardyBasis.repr : TauCeti.HardySpace →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 TauCeti.hardyBasis.dense_span) ?_
  rintro _ ⟨k, rfl⟩
  set u := PaperLib.HardySpace.weightedCompositionOp (hankelDiskWeight t)
    (isBoundedHolomorphicOn_hankelDiskWeight ht0 ht1) (hankelDiskSelfMap t)
    (differentiableOn_hankelDiskSelfMap ht0 ht1) (mapsTo_hankelDiskSelfMap ht0 ht1)
    (TauCeti.hardyBasis k)
  set v := TauCeti.hardyBasis.repr.symm (weightedHankelOp t ht0 ht1 (lp.single 2 k 1))
  change u = TauCeti.hardyBasis.repr.symm
    (weightedHankelOp t ht0 ht1 (TauCeti.hardyBasis.repr (TauCeti.hardyBasis k)))
  rw [HilbertBasis.repr_self]
  change u = v
  rw [← sub_eq_zero, ← (u - v).eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ v,
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply,
    sub_eq_zero]
  have hu : u.diskFunction z = (t : ℂ) ^ k / (1 - (t : ℂ) * z) ^ (k + 1) := by
    rw [PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _ hz,
      TauCeti.HardySpace.diskFunction_hardyBasis, hankelDiskWeight_def, hankelDiskSelfMap_def,
      div_pow, pow_succ']
    have := one_sub_mul_ne_zero_of_mem_ball ht0 ht1 hz
    field_simp
  have hv : v.diskFunction z = (t : ℂ) ^ k / (1 - (t : ℂ) * z) ^ (k + 1) := by
    rw [TauCeti.HardySpace.diskFunction_def]
    have hcoeff : ∀ j : ℕ,
        fourierCoeff (v : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (j : ℤ) =
          (Nat.choose (j + k) k : ℂ) * (t : ℂ) ^ (j + k) := fun j ↦ by
      rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply, weightedHankelOp_apply,
        tsum_eq_single k fun m hm ↦ by rw [lp.single_apply, Pi.single_eq_of_ne hm, mul_zero]]
      rw [lp.single_apply, Pi.single_eq_same, mul_one, Nat.choose_symm_add]
    have hterm : (fun j : ℕ ↦
        fourierCoeff (v : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (j : ℤ) *
          z ^ j) =
        fun j : ℕ ↦ (t : ℂ) ^ k * ((Nat.choose (j + k) k : ℂ) * ((t : ℂ) * z) ^ j) := by
      ext j; rw [hcoeff j, pow_add, mul_pow]; ring
    have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]; nlinarith [norm_nonneg z]
    rw [hterm, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k htz_lt, mul_one_div]
  rw [hu, hv]

/-- **Exact operator norm of the weighted composition operator `W_{ψ_t, φ_t}` on `H²(𝔻)`**:
for `0 ≤ t ≤ 1 / 2`, `‖W_{ψ_t, φ_t}‖ = 2 / (1 + √(1 - 4 * t ^ 2))`. -/
theorem norm_weightedCompositionOp_hankelDisk (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ‖PaperLib.HardySpace.weightedCompositionOp (hankelDiskWeight t)
        (isBoundedHolomorphicOn_hankelDiskWeight ht0 ht1) (hankelDiskSelfMap t)
        (differentiableOn_hankelDiskSelfMap ht0 ht1) (mapsTo_hankelDiskSelfMap ht0 ht1)‖ =
      2 / (1 + √(1 - 4 * t ^ 2)) := by
  rw [weightedCompositionOp_hankelDisk_eq_conj ht0 ht1,
    opNorm_conj_linearIsometryEquiv TauCeti.hardyBasis.repr.symm TauCeti.hardyBasis.repr
      (weightedHankelOp t ht0 ht1),
    norm_weightedHankelOp t ht0 ht1]

end HardyWeightedComposition

end Papers.arxiv_2608_26041
