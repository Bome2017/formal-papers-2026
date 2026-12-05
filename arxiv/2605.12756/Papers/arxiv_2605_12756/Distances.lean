module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.CirculantSymmetry
public import Papers.arxiv_2605_12756.SimplexETF

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Scale-Invariant Simplex ETF and Circulant Distance Metrics

This module formalizes Appendix C (`\label{app:measure}`) of `arXiv:2605.12756`:

1. **Scale-invariant distance to a simplex ETF (`\label{def:dis_etf}`)**: optimal Frobenius scalar
   fit `bestETFScalar`, relative ETF distance `etfDist`, Pythagorean optimality
   (`bestETFScalar_isMinOn`), positive scale invariance (`etfDist_smul_pos`), zero-distance
   characterization on nonzero positive-semidefinite Gram matrices
   (`etfDist_eq_zero_iff_of_posSemidef`), Gram-matrix specialization
   (`etfDist_mul_transpose_eq_zero_iff`), hypothesis-sharpness witness
   `etfDist_neg_stdSimplexETF_fin2`, and `Fin 3` benchmarks.
2. **Orthogonal circulant projection and circulant distance (`\label{def:circ-distance}`)**: real
   circulant subspace `circulantSubspace`, cyclic-shift orthogonal projector `circulantProj`,
   self-adjointness (`frobeniusBilin_circulantProj_left`), idempotence (`circulantProj_idempotent`),
   Pythagorean nearest-point optimality and uniqueness (`circulantProj_isMinOn`,
   `circulantProj_unique_minimizer`), and relative circulant distance `circDist`
   (`circDist_smul_pos`, `circDist_eq_zero_iff`).

## Main declarations

- **Simplex ETF distance**: `bestETFScalar`, `etfDist`, `norm_sq_smul_sub_stdSimplexETF`,
  `bestETFScalar_isMinOn`, `bestETFScalar_unique_of_le`, `etfDist_smul_pos`,
  `etfDist_stdSimplexETF`, `etfDist_eq_zero_iff_of_posSemidef`,
  `etfDist_mul_transpose_eq_zero_iff`, `etfDist_neg_stdSimplexETF_fin2`,
  `etfDist_stdSimplexETF_fin3`, `etfDist_one_fin3_pos`.
- **Circulant projection and distance**: `circulantSubspace`, `circulantProj`,
  `circulantProj_eq_sum_shiftPermMatrix`, `circulantProj_mem_circulantSubspace`,
  `circulantProj_eq_self`, `circulantProj_idempotent`, `frobeniusBilin_circulantProj_left`,
  `norm_sub_sq_eq_circulantProj`, `circulantProj_isMinOn`, `circulantProj_unique_minimizer`,
  `eq_circulantProj_of_div_norm_eq_circDist`, `circDist`, `circDist_smul_pos`,
  `circDist_eq_zero_iff`, `circDist_shiftPermMatrix_fin3`, `circDist_single_fin2_pos`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):
- `\label{app:measure}`, `\label{def:dis_etf}`: `bestETFScalar`, `etfDist`,
  `bestETFScalar_isMinOn`, `etfDist_smul_pos`, `etfDist_eq_zero_iff_of_posSemidef`,
  `etfDist_mul_transpose_eq_zero_iff`, `etfDist_neg_stdSimplexETF_fin2`,
  `etfDist_stdSimplexETF_fin3`, `etfDist_one_fin3_pos`.
- `\label{app:measure}`, `\label{def:circ-distance}`: `circulantSubspace`, `circulantProj`,
  `circulantProj_mem_circulantSubspace`, `circulantProj_eq_self`, `circulantProj_idempotent`,
  `frobeniusBilin_circulantProj_left`, `circulantProj_isMinOn`,
  `circulantProj_unique_minimizer`, `eq_circulantProj_of_div_norm_eq_circDist`, `circDist`,
  `circDist_smul_pos`, `circDist_eq_zero_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix MatrixOrder

/-! ### 1. Distance to a Simplex ETF (`\label{def:dis_etf}`) -/

section ETFDistance
open scoped Matrix.Norms.Frobenius

/-- Optimal Frobenius scalar fit `⟨G, M*⟩_F / ⟨G, G⟩_F` of `G` to `stdSimplexETF m`. -/
noncomputable def bestETFScalar {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Matrix.frobeniusBilin (Fin m) (Fin m) G (stdSimplexETF m) /
    Matrix.frobeniusBilin (Fin m) (Fin m) G G
lemma bestETFScalar_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    bestETFScalar G = Matrix.frobeniusBilin (Fin m) (Fin m) G (stdSimplexETF m) /
      Matrix.frobeniusBilin (Fin m) (Fin m) G G := rfl

/-- Scale-invariant Frobenius distance `‖c* G - M*‖_F / ‖M*‖_F` to `stdSimplexETF m`. -/
noncomputable def etfDist {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖bestETFScalar G • G - stdSimplexETF m‖ / ‖stdSimplexETF m‖
lemma etfDist_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    etfDist G = ‖bestETFScalar G • G - stdSimplexETF m‖ / ‖stdSimplexETF m‖ := rfl

/-- `etfDist G` is always nonnegative. -/
theorem etfDist_nonneg {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ etfDist G :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Rescaling `G` by `α ≠ 0` divides `bestETFScalar G` by `α`. -/
theorem bestETFScalar_smul {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) {α : ℝ} (hα : α ≠ 0) :
    bestETFScalar (α • G) = bestETFScalar G / α := by
  simp only [bestETFScalar_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hα, div_div]; ring

private lemma frobeniusBilin_add_self {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * Matrix.frobeniusBilin α β A B + ‖B‖ ^ 2 := by
  simp only [← Matrix.frobeniusBilin_self_eq_norm_sq, map_add, LinearMap.add_apply,
    Matrix.frobeniusBilin_symm B A]; ring

private lemma norm_sq_stdSimplexETF {m : ℕ} (hm : 2 ≤ m) :
    ‖stdSimplexETF m‖ ^ 2 = (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_mul_transpose,
    stdSimplexETF_mul_transpose hm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_smul]
  have htrJ : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ).trace = m := by
    simp [Matrix.trace]
  rw [htrJ, Fintype.card_fin]; simp only [smul_eq_mul, inv_mul_cancel₀ hm_ne]
  field_simp [hm1_ne]

private lemma stdSimplexETF_ne_zero {m : ℕ} (hm : 2 ≤ m) : stdSimplexETF m ≠ 0 := by
  intro h0
  have hsq := norm_sq_stdSimplexETF hm
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [show (0 : ℝ) < m from Nat.cast_pos.mpr (by omega)]

private lemma trace_stdSimplexETF_pos {m : ℕ} (hm : 2 ≤ m) : 0 < (stdSimplexETF m).trace := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith
  rw [stdSimplexETF_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul]
  have htrJ : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ).trace = m := by
    simp [Matrix.trace]
  rw [htrJ, Fintype.card_fin]; simp only [smul_eq_mul, inv_mul_cancel₀ hm_pos.ne']
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hm_pos hm1_pos)) hm1_pos

private lemma trace_pos_of_posSemidef_ne_zero {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : G.PosSemidef) (hG : G ≠ 0) : 0 < G.trace := by
  have hfac : CFC.sqrt G * (CFC.sqrt G)ᵀ = G := hpsd.sqrt_mul_transpose_sqrt
  have hsq_ne : CFC.sqrt G ≠ 0 := fun h0 ↦ hG (by rw [← hfac, h0, Matrix.zero_mul])
  rw [← hfac, ← Matrix.frobeniusBilin_eq_trace_mul_transpose, Matrix.frobeniusBilin_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hsq_ne)

/-- Pythagorean decomposition of `‖c • G - stdSimplexETF m‖ ^ 2` around `bestETFScalar G` when
`G ≠ 0`. -/
theorem norm_sq_smul_sub_stdSimplexETF {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G ≠ 0)
    (c : ℝ) :
    ‖c • G - stdSimplexETF m‖ ^ 2 =
      ‖bestETFScalar G • G - stdSimplexETF m‖ ^ 2 + (c - bestETFScalar G) ^ 2 * ‖G‖ ^ 2 := by
  have hGG_ne : Matrix.frobeniusBilin (Fin m) (Fin m) G G ≠ 0 := by
    rw [Matrix.frobeniusBilin_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hG)
  have horth :
      Matrix.frobeniusBilin (Fin m) (Fin m) (bestETFScalar G • G - stdSimplexETF m) G = 0 := by
    rw [LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul, bestETFScalar_def,
      div_mul_cancel₀ _ hGG_ne, Matrix.frobeniusBilin_symm G, sub_self]
  have hsplit : c • G - stdSimplexETF m =
      (bestETFScalar G • G - stdSimplexETF m) + (c - bestETFScalar G) • G := by module
  rw [hsplit, frobeniusBilin_add_self, map_smul, smul_eq_mul, horth, mul_zero,
    mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For `G ≠ 0`, `bestETFScalar G` minimizes `c ↦ ‖c • G - stdSimplexETF m‖` over `ℝ`. -/
theorem bestETFScalar_isMinOn {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G ≠ 0) :
    IsMinOn (fun c : ℝ ↦ ‖c • G - stdSimplexETF m‖) Set.univ (bestETFScalar G) := by
  rw [isMinOn_iff]; intro c _
  have hsq : ‖bestETFScalar G • G - stdSimplexETF m‖ ^ 2 ≤ ‖c • G - stdSimplexETF m‖ ^ 2 := by
    rw [norm_sq_smul_sub_stdSimplexETF hG c]
    exact le_add_of_nonneg_right (by positivity)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- For `G ≠ 0`, `bestETFScalar G` is the unique minimizer of `c ↦ ‖c • G - stdSimplexETF m‖`
over `ℝ`. -/
theorem bestETFScalar_unique_of_le {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G ≠ 0)
    {c : ℝ} (hc : ‖c • G - stdSimplexETF m‖ ≤ ‖bestETFScalar G • G - stdSimplexETF m‖) :
    c = bestETFScalar G := by
  have hsq : ‖c • G - stdSimplexETF m‖ ^ 2 ≤ ‖bestETFScalar G • G - stdSimplexETF m‖ ^ 2 := by
    nlinarith [norm_nonneg (c • G - stdSimplexETF m),
      norm_nonneg (bestETFScalar G • G - stdSimplexETF m)]
  rw [norm_sq_smul_sub_stdSimplexETF hG c] at hsq
  have hzero : (c - bestETFScalar G) ^ 2 * ‖G‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : (c - bestETFScalar G) ^ 2 = 0 := by
    nlinarith [sq_nonneg (c - bestETFScalar G), sq_pos_of_pos (norm_pos_iff.mpr hG)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Positive rescaling invariance of `etfDist`: `etfDist (α • G) = etfDist G` for `0 < α`. -/
theorem etfDist_smul_pos {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) {α : ℝ} (hα : 0 < α) :
    etfDist (α • G) = etfDist G := by
  rw [etfDist_def, etfDist_def, bestETFScalar_smul G hα.ne', smul_smul, div_mul_cancel₀ _ hα.ne']

/-- For `2 ≤ m`, `stdSimplexETF m` has zero ETF distance to itself. -/
theorem etfDist_stdSimplexETF {m : ℕ} (hm : 2 ≤ m) : etfDist (stdSimplexETF m) = 0 := by
  have hGG_ne : Matrix.frobeniusBilin (Fin m) (Fin m) (stdSimplexETF m) (stdSimplexETF m) ≠ 0 := by
    rw [Matrix.frobeniusBilin_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (stdSimplexETF_ne_zero hm))
  rw [etfDist_def, bestETFScalar_def, div_self hGG_ne, one_smul, sub_self, norm_zero, zero_div]

/-- For `2 ≤ m` and any nonzero positive-semidefinite matrix `G`, `etfDist G = 0` if and only if
`G` is a strictly positive scalar multiple of `stdSimplexETF m`. -/
theorem etfDist_eq_zero_iff_of_posSemidef {m : ℕ} (hm : 2 ≤ m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hpsd : G.PosSemidef) (hG : G ≠ 0) :
    etfDist G = 0 ↔ ∃ c > (0 : ℝ), G = c • stdSimplexETF m := by
  have hM_ne : ‖stdSimplexETF m‖ ≠ 0 := norm_ne_zero_iff.mpr (stdSimplexETF_ne_zero hm)
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc, hGeq⟩ ↦ ?_⟩
  · rw [etfDist_def, div_eq_zero_iff] at h0
    have heq : bestETFScalar G • G = stdSimplexETF m :=
      sub_eq_zero.mp (norm_eq_zero.mp (h0.resolve_right hM_ne))
    have htr_eq : bestETFScalar G * G.trace = (stdSimplexETF m).trace := by
      simpa [Matrix.trace_smul, smul_eq_mul] using congrArg Matrix.trace heq
    have htrG : 0 < G.trace := trace_pos_of_posSemidef_ne_zero hpsd hG
    have hk_pos : 0 < bestETFScalar G :=
      pos_of_mul_pos_left (htr_eq.symm ▸ trace_stdSimplexETF_pos hm) htrG.le
    exact ⟨(bestETFScalar G)⁻¹, inv_pos.mpr hk_pos, by rw [← heq, inv_smul_smul₀ hk_pos.ne']⟩
  · rw [hGeq, etfDist_smul_pos _ hc, etfDist_stdSimplexETF hm]

/-- For `2 ≤ m ≤ d` and a nonzero matrix `W : Matrix (Fin m) (Fin d) ℝ`, the row Gram matrix
`W * Wᵀ` has zero simplex ETF distance (`etfDist (W * Wᵀ) = 0`) if and only if `W` is a general
simplex ETF (`IsGeneralSimplexETF W`), equivalently `W * Wᵀ = c • stdSimplexETF m` for some
`c > 0`. -/
theorem etfDist_mul_transpose_eq_zero_iff {m d : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    {W : Matrix (Fin m) (Fin d) ℝ} (hW : W ≠ 0) :
    etfDist (W * Wᵀ) = 0 ↔ IsGeneralSimplexETF W := by
  have hpsd : (W * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose W
  have hWWt_ne : W * Wᵀ ≠ 0 := by
    intro h0
    have htr : (W * Wᵀ).trace = 0 := by rw [h0, Matrix.trace_zero]
    rw [← Matrix.frobeniusBilin_eq_trace_mul_transpose,
      Matrix.frobeniusBilin_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at htr
    exact hW htr
  rw [etfDist_eq_zero_iff_of_posSemidef hm hpsd hWWt_ne]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let s : ℝ := Real.sqrt ((m : ℝ) / ((m : ℝ) - 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hm_pos hm1_pos)
  have hs_sq : s * s = (m : ℝ) / ((m : ℝ) - 1) :=
    Real.mul_self_sqrt (div_nonneg hm_pos.le hm1_pos.le)
  refine ⟨fun ⟨c, hc, hgram⟩ ↦ ?_, fun hWetf ↦ ?_⟩
  · obtain ⟨c₀, Φ₀, _, _, _, _, hΦ₀_gram, hreg₀⟩ :=
      (isGeneralSimplexETF_stdSimplexETF m).exists_isRegularSimplexETF hm
    let A₀ : ℝ := c₀ ^ 2 * (m : ℝ) / ((m : ℝ) - 1)
    let b₀ : ℝ := c₀ ^ 2
    let a₀ : ℝ := c₀ ^ 2 / ((m : ℝ) - 1)
    let α : ℝ := c / s
    have hα_pos : 0 < α := div_pos hc hs_pos
    let r : ℝ := Real.sqrt α
    have hr_sq : r * r = α := Real.mul_self_sqrt hα_pos.le
    let Φ : Matrix (Fin (m - 1)) (Fin m) ℝ := r • Φ₀
    have hΦ_gram : Φᵀ * Φ = W * Wᵀ := by
      have hstd_gram : stdSimplexETF m * (stdSimplexETF m)ᵀ = s • stdSimplexETF m := by
        rw [stdSimplexETF_mul_transpose hm, stdSimplexETF_def, smul_smul, hs_sq]
      calc Φᵀ * Φ = α • (Φ₀ᵀ * Φ₀) := by
            simp only [Φ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hr_sq]
        _ = (α * s) • stdSimplexETF m := by rw [hΦ₀_gram, hstd_gram, smul_smul]
        _ = W * Wᵀ := by rw [hgram, div_mul_cancel₀ _ hs_pos.ne']
    have hA₀_pos : 0 < A₀ := hreg₀.1.1.1.1
    have hΦ₀_tight : Φ₀ * Φ₀ᵀ = A₀ • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hreg₀.1.1.1.2
    let A : ℝ := α * A₀
    have hA_pos : 0 < A := mul_pos hα_pos hA₀_pos
    have hΦ_tight : Φ * Φᵀ = A • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
      simp only [Φ, A, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← mul_assoc, hr_sq, hΦ₀_tight]
    have hΦ_reg : Matrix.IsRegularSimplexETF Φ A (α * b₀) (α * a₀) := by
      have hb₀_pos : 0 < b₀ := hreg₀.1.1.2.sq_norm_pos
      have ha₀_nn : 0 ≤ a₀ := hreg₀.1.1.2.coherence_nonneg
      refine ⟨⟨⟨⟨hA_pos, ?_⟩, ⟨mul_pos hα_pos hb₀_pos, mul_nonneg hα_pos.le ha₀_nn,
        fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩, hreg₀.1.2⟩, fun j k hjk ↦ ?_⟩
      · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΦ_tight
      · rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Φ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hr_sq]
        have hj₀ := hreg₀.1.1.2.norm_frameCol_sq j
        rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial] at hj₀
        rw [hj₀]
      · rw [Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Φ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hr_sq]
        have hjk₀ := hreg₀.1.1.2.2.2.2 j k hjk
        rw [Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial] at hjk₀
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos, ← Real.norm_eq_abs, hjk₀]
      · rw [Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Φ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hr_sq]
        have hjk₀ := hreg₀.inner_frameCol_of_ne hjk
        rw [Matrix.inner_frameCol_eq_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial] at hjk₀
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hjk₀ ⊢
        dsimp only [a₀]; rw [hjk₀]; ring
    let Q : Matrix (Fin d) (Fin (m - 1)) ℝ := A⁻¹ • (Wᵀ * Φᵀ)
    have hQ : Qᵀ * Q = 1 := by
      calc Qᵀ * Q = (A⁻¹ * A⁻¹) • (Φ * ((W * Wᵀ) * Φᵀ)) := by
            simp only [Q, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (A⁻¹ * A⁻¹) • ((Φ * Φᵀ) * (Φ * Φᵀ)) := by
            rw [← hΦ_gram]; simp only [Matrix.mul_assoc]
        _ = (A⁻¹ * A⁻¹ * A * A) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
            rw [hΦ_tight, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
            simp only [smul_smul, ← mul_assoc]
        _ = 1 := by
            have h1 : A⁻¹ * A⁻¹ * A * A = 1 := by field_simp [hA_pos.ne']
            rw [h1, one_smul]
    have hW_eq : W = Φᵀ * Qᵀ := by
      let E : Matrix (Fin m) (Fin d) ℝ := W - Φᵀ * Qᵀ
      have hcross : W * (Φᵀ * Qᵀ)ᵀ = Φᵀ * Φ := by
        calc W * (Φᵀ * Qᵀ)ᵀ = A⁻¹ • ((W * Wᵀ) * (Φᵀ * Φ)) := by
              simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
                Matrix.mul_smul, Matrix.mul_assoc]
          _ = A⁻¹ • (Φᵀ * ((Φ * Φᵀ) * Φ)) := by
              rw [← hΦ_gram, Matrix.mul_assoc Φᵀ Φ (Φᵀ * Φ), ← Matrix.mul_assoc Φ Φᵀ Φ]
          _ = (A⁻¹ * A) • (Φᵀ * Φ) := by
              rw [hΦ_tight, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
          _ = Φᵀ * Φ := by rw [inv_mul_cancel₀ hA_pos.ne', one_smul]
      have hself : (Φᵀ * Qᵀ) * (Φᵀ * Qᵀ)ᵀ = Φᵀ * Φ := by
        calc (Φᵀ * Qᵀ) * (Φᵀ * Qᵀ)ᵀ = Φᵀ * ((Qᵀ * Q) * Φ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = Φᵀ * Φ := by rw [hQ, Matrix.one_mul]
      have hEE : E * Eᵀ = 0 := by
        have hcrossT : (Φᵀ * Qᵀ) * Wᵀ = Φᵀ * Φ := by
          calc (Φᵀ * Qᵀ) * Wᵀ = (W * (Φᵀ * Qᵀ)ᵀ)ᵀ := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
            _ = (Φᵀ * Φ)ᵀ := by rw [hcross]
            _ = Φᵀ * Φ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [E, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
          ← hΦ_gram, hcross, hcrossT, hself, sub_self]
      have hE0 : E = 0 := by
        have htr : (E * Eᵀ).trace = 0 := by rw [hEE, Matrix.trace_zero]
        rw [← Matrix.frobeniusBilin_eq_trace_mul_transpose,
          Matrix.frobeniusBilin_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at htr
        exact htr
      exact sub_eq_zero.mp hE0
    rw [hW_eq]
    exact isGeneralSimplexETF_of_isRegularSimplexETF hm hmd hΦ_reg hQ
  · obtain ⟨c₀, hc₀, hgram⟩ := hWetf.mul_transpose_eq hm
    refine ⟨c₀ ^ 2 * s, mul_pos (sq_pos_of_pos hc₀) hs_pos, ?_⟩
    rw [hgram, stdSimplexETF_def, smul_smul, mul_assoc, hs_sq]

/-- Sharpness of `G.PosSemidef` in `etfDist_eq_zero_iff_of_posSemidef`: `-(stdSimplexETF 2)` is
not positive semidefinite and satisfies `etfDist (-(stdSimplexETF 2)) = 0` with `c* = -1`. -/
theorem etfDist_neg_stdSimplexETF_fin2 : etfDist (-(stdSimplexETF 2)) = 0 := by
  have hGG_ne : Matrix.frobeniusBilin (Fin 2) (Fin 2) (stdSimplexETF 2) (stdSimplexETF 2) ≠ 0 := by
    rw [Matrix.frobeniusBilin_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (stdSimplexETF_ne_zero (by omega)))
  have hbest : bestETFScalar (-(stdSimplexETF 2)) = -1 := by
    simp only [bestETFScalar_def, map_neg, LinearMap.neg_apply, neg_neg, neg_div, div_self hGG_ne]
  rw [etfDist_def, hbest, smul_neg, neg_one_smul, neg_neg, sub_self, norm_zero, zero_div]

/-- Concrete `m = 3` benchmark: `etfDist (stdSimplexETF 3) = 0`. -/
theorem etfDist_stdSimplexETF_fin3 : etfDist (stdSimplexETF 3) = 0 :=
  etfDist_stdSimplexETF (by omega)

/-- Concrete `m = 3` separation benchmark: `0 < etfDist (1 : Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem etfDist_one_fin3_pos : 0 < etfDist (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine lt_of_le_of_ne (etfDist_nonneg _) fun h0 ↦ ?_
  have hone_ne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 := fun h ↦ by
    simpa using congrFun (congrFun h 0) 0
  obtain ⟨c, hc, heq⟩ :=
    (etfDist_eq_zero_iff_of_posSemidef (by omega) Matrix.PosSemidef.one hone_ne).mp h0.symm
  have h01 := congrFun (congrFun heq 0) 1
  simp only [Matrix.one_apply, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, Matrix.smul_apply,
    stdSimplexETF_apply, smul_eq_mul, zero_sub, mul_neg] at h01
  have hpos : 0 < c * (Real.sqrt ((3 : ℝ) / ((3 : ℝ) - 1)) * (3 : ℝ)⁻¹) := by positivity
  linarith

end ETFDistance

/-! ### 2. Circulant Subspace, Orthogonal Projection, and Distance (`\label{def:circ-distance}`) -/

section CirculantDistance
open scoped Matrix.Norms.Frobenius

/-- Linear subspace $\mathcal{C} \subset \mathbb{R}^{m \times m}$ of real circulant matrices. -/
def circulantSubspace (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {C | IsCirculantMatrix C}
  zero_mem' := isCirculantMatrix_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c
lemma circulantSubspace_def (m : ℕ) :
    (circulantSubspace m : Set (Matrix (Fin m) (Fin m) ℝ)) = {C | IsCirculantMatrix C} := rfl
@[simp, grind =] lemma mem_circulantSubspace_iff {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} :
    C ∈ circulantSubspace m ↔ IsCirculantMatrix C := Iff.rfl

/-- Orthogonal Frobenius projection onto `circulantSubspace m`, given by `circulantAverage`. -/
noncomputable def circulantProj {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := circulantAverage G
lemma circulantProj_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj G = circulantAverage G := rfl
@[simp, grind =] lemma circulantProj_apply {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    circulantProj G i j = (m : ℝ)⁻¹ * ∑ t : Fin m, G (i - t) (j - t) :=
  circulantAverage_apply G i j

/-- Representation of `circulantProj G` via powers of `shiftPermMatrix m`. -/
theorem circulantProj_eq_sum_shiftPermMatrix {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj G =
      (m : ℝ)⁻¹ • ∑ t : Fin m, shiftPermMatrix m ^ t.1 * G * (shiftPermMatrix m ^ t.1)ᵀ := by
  rw [circulantProj_def, circulantAverage_def]

/-- Additivity of `circulantProj`. -/
theorem circulantProj_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj (A + B) = circulantProj A + circulantProj B := by
  ext i j; simp only [circulantProj_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `circulantProj`. -/
theorem circulantProj_smul {m : ℕ} (c : ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj (c • G) = c • circulantProj G := by
  ext i j; simp only [circulantProj_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- `circulantProj G` belongs to `circulantSubspace m` for every `G`. -/
theorem circulantProj_mem_circulantSubspace {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj G ∈ circulantSubspace m := by
  rw [mem_circulantSubspace_iff, isCirculantMatrix_iff, circulantProj_def]
  exact exists_circulant_eq_circulantAverage G

/-- `circulantProj` fixes every matrix in `circulantSubspace m`. -/
theorem circulantProj_eq_self {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C ∈ circulantSubspace m) : circulantProj C = C := by
  obtain ⟨a, rfl⟩ := mem_circulantSubspace_iff.mp hC
  rw [circulantProj_def, circulantAverage_circulant]

/-- `circulantProj` is idempotent: `circulantProj (circulantProj G) = circulantProj G`. -/
@[simp] theorem circulantProj_idempotent {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    circulantProj (circulantProj G) = circulantProj G :=
  circulantProj_eq_self (circulantProj_mem_circulantSubspace G)

/-- `circulantProj` is self-adjoint with respect to `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_circulantProj_left {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.frobeniusBilin (Fin m) (Fin m) (circulantProj X) Y =
      Matrix.frobeniusBilin (Fin m) (Fin m) X (circulantProj Y) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Matrix.frobeniusBilin_apply]
  · have hnz : NeZero m := ⟨hm⟩
    have hsum (A B : Matrix (Fin m) (Fin m) ℝ) :
        Matrix.frobeniusBilin (Fin m) (Fin m) (circulantProj A) B =
          (m : ℝ)⁻¹ * ∑ t : Fin m, ∑ i : Fin m, ∑ j : Fin m, A (i - t) (j - t) * B i j := by
      simp only [Matrix.frobeniusBilin_apply, circulantProj_apply, mul_assoc, Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      congr 1
      have h1 : (∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin m, A (i - t) (j - t) * B i j) =
          ∑ i : Fin m, ∑ t : Fin m, ∑ j : Fin m, A (i - t) (j - t) * B i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
    rw [hsum X Y, Matrix.frobeniusBilin_symm X (circulantProj Y), hsum Y X]
    congr 1
    have hshift (t : Fin m) :
        (∑ i : Fin m, ∑ j : Fin m, X (i - t) (j - t) * Y i j) =
          ∑ i : Fin m, ∑ j : Fin m, Y (i + t) (j + t) * X i j := by
      refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun i ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun j ↦ ?_
      change X (i - t) (j - t) * Y i j = Y ((i - t) + t) ((j - t) + t) * X (i - t) (j - t)
      rw [sub_add_cancel, sub_add_cancel, mul_comm]
    simp_rw [hshift]
    exact Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun t ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change Y (i + t) (j + t) * X i j = Y (i - (-t)) (j - (-t)) * X i j
      rw [sub_neg_eq_add, sub_neg_eq_add]

/-- Pythagorean decomposition of `‖G - C‖ ^ 2` for `C ∈ circulantSubspace m`. -/
theorem norm_sub_sq_eq_circulantProj {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C ∈ circulantSubspace m) :
    ‖G - C‖ ^ 2 = ‖G - circulantProj G‖ ^ 2 + ‖circulantProj G - C‖ ^ 2 := by
  have hmem : circulantProj G - C ∈ circulantSubspace m :=
    (circulantSubspace m).sub_mem (circulantProj_mem_circulantSubspace G) hC
  have horth :
      Matrix.frobeniusBilin (Fin m) (Fin m) (G - circulantProj G) (circulantProj G - C) = 0 := by
    rw [LinearMap.map_sub₂, frobeniusBilin_circulantProj_left, circulantProj_eq_self hmem, sub_self]
  have hsplit : G - C = (G - circulantProj G) + (circulantProj G - C) := by abel
  rw [hsplit, frobeniusBilin_add_self, horth, mul_zero, add_zero]

/-- `circulantProj G` minimizes `C ↦ ‖G - C‖` over `circulantSubspace m`. -/
theorem circulantProj_isMinOn {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    IsMinOn (fun C : Matrix (Fin m) (Fin m) ℝ ↦ ‖G - C‖)
      (circulantSubspace m : Set (Matrix (Fin m) (Fin m) ℝ)) (circulantProj G) := by
  rw [isMinOn_iff]; intro C hC
  have hsq : ‖G - circulantProj G‖ ^ 2 ≤ ‖G - C‖ ^ 2 := by
    rw [norm_sub_sq_eq_circulantProj G hC]
    exact le_add_of_nonneg_right (by positivity)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- `circulantProj A` is the unique Frobenius-norm minimizer in `circulantSubspace m`: if
`B ∈ circulantSubspace m` satisfies `‖A - B‖ ≤ ‖A - circulantProj A‖` (in particular,
`‖A - B‖ = ‖A - circulantProj A‖`), then `B = circulantProj A`. -/
theorem circulantProj_unique_minimizer {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B ∈ circulantSubspace m)
    (hmin : ‖A - B‖ ≤ ‖A - circulantProj A‖) :
    B = circulantProj A := by
  have hsq : ‖A - B‖ ^ 2 ≤ ‖A - circulantProj A‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmin 2
  rw [norm_sub_sq_eq_circulantProj A hB] at hsq
  have hzero : ‖circulantProj A - B‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- Relative scale-invariant Frobenius distance `‖G - circulantProj G‖_F / ‖G‖_F` to the circulant
subspace. -/
noncomputable def circDist {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖G - circulantProj G‖ / ‖G‖
lemma circDist_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) :
    circDist G = ‖G - circulantProj G‖ / ‖G‖ := rfl

/-- For `A ≠ 0`, `circulantProj A` is the unique element of `circulantSubspace m` whose
relative Frobenius distance `‖A - B‖ / ‖A‖` attains `circDist A`. -/
theorem eq_circulantProj_of_div_norm_eq_circDist {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ≠ 0) (hB : B ∈ circulantSubspace m) (hdist : ‖A - B‖ / ‖A‖ = circDist A) :
    B = circulantProj A := by
  have hnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  rw [circDist_def, div_eq_div_iff hnorm hnorm, mul_eq_mul_right_iff] at hdist
  exact circulantProj_unique_minimizer A hB (hdist.resolve_right hnorm).le

/-- `circDist G` is always nonnegative. -/
theorem circDist_nonneg {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ circDist G :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Positive rescaling invariance of `circDist`: `circDist (α • G) = circDist G` for `0 < α`. -/
theorem circDist_smul_pos {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) {α : ℝ} (hα : 0 < α) :
    circDist (α • G) = circDist G := by
  rw [circDist_def, circDist_def, circulantProj_smul, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα, mul_div_mul_left _ _ hα.ne']

/-- For `G ≠ 0`, `circDist G = 0` if and only if `G` is a circulant matrix. -/
theorem circDist_eq_zero_iff {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G ≠ 0) :
    circDist G = 0 ↔ IsCirculantMatrix G := by
  have hnorm : ‖G‖ ≠ 0 := norm_ne_zero_iff.mpr hG
  rw [circDist_def, div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h ▸ mem_circulantSubspace_iff.mp (circulantProj_mem_circulantSubspace G),
    fun hC ↦ (circulantProj_eq_self (mem_circulantSubspace_iff.mpr hC)).symm⟩

/-- Concrete benchmark: `circDist (shiftPermMatrix 3) = 0`. -/
theorem circDist_shiftPermMatrix_fin3 : circDist (shiftPermMatrix 3) = 0 := by
  have hne : shiftPermMatrix 3 ≠ 0 := fun h ↦ by simpa using congrFun (congrFun h 1) 0
  exact (circDist_eq_zero_iff hne).mpr (isCirculantMatrix_shiftPermMatrix 3)

/-- Concrete separation benchmark: the coordinate matrix `E_{00}` on `Fin 2` has strictly positive
circulant distance. -/
theorem circDist_single_fin2_pos :
    0 < circDist (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  have hne : E ≠ 0 := fun h ↦ by simpa [E] using congrFun (congrFun h 0) 0
  refine lt_of_le_of_ne (circDist_nonneg E) fun h0 ↦
    isCirculantMatrix_witnesses.2 ((circDist_eq_zero_iff hne).mp h0.symm)

end CirculantDistance

end Papers.arxiv_2605_12756
