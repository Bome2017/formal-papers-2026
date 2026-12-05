module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34324.RandomGaussian

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Step 1 Gaussian Upper Bound for GOE and Zero-Diagonal GOE Ensembles

This module proves Step 1 of the random graph Max-Cut rank lower bound using the GOE ensembles,
diagonal removal, expected operator norm bound, and Gaussian quadratic-form bound from
`Papers.arxiv_2610_34324.RandomGaussian`:

1. **Step 1 Gaussian upper bound (`\eqref{eq:gaussian}`)**:
   `MaxCut.integral_lowRankMax_goeMatrix_le` and `MaxCut.integral_lowRankMax_zeroDiagGoeMatrix_le`
   prove `𝔼[lowRankMax B r] / n ≤ 2 * gaussianNormRatio r + C * r * √(Real.log n / n)` for
   `2 ≤ n` and `1 ≤ r` via row-wise ε-net covering, PSD trace-1 cell partitioning,
   Gaussian comparison, and sub-Gaussian supremum concentration across cells.
2. **Sanity witness**: `MaxCut.exists_goeMatrix_witness` constructs an explicit `n = 2` witness.

## Main declarations

* `MaxCut.integral_lowRankMax_goeMatrix_le`
* `MaxCut.integral_lowRankMax_zeroDiagGoeMatrix_le`
* `MaxCut.exists_goeMatrix_witness`

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`, Step 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Step 1 Gaussian Upper Bound -/

section StepOneUpperBound

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hg), hf.map_eq]

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    ((memLp_id_gaussianReal 1).integrable le_rfl).aestronglyMeasurable).mpr
    ((memLp_id_gaussianReal 1).integrable le_rfl)).abs

private lemma sum_mul_eq_trace_transpose_mul {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    ∑ i : Fin m, ∑ j : Fin k, A i j * B i j = (Aᵀ * B).trace := by
  rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma quadForm_sqrt_mulVec {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef)
    (v : Fin r → ℝ) : ∑ s : Fin r, (CFC.sqrt Q *ᵥ v) s ^ 2 = v ⬝ᵥ (Q *ᵥ v) := by
  let S := CFC.sqrt Q
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.eq]
  have hSS : Sᵀ * S = Q := by
    rw [hSt]; calc S * S = S * Sᵀ := by rw [hSt]
      _ = Q := hQ.sqrt_mul_transpose_sqrt
  calc ∑ s : Fin r, (S *ᵥ v) s ^ 2 = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by simp [dotProduct, sq]
    _ = (v ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.mulVec_mulVec, hSS]

private lemma exists_row_net_approx {n r : ℕ} (hr : 1 ≤ r) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    ∃ N : Finset (Matrix (Fin n) (Fin r) ℝ),
      N.Nonempty ∧ (∀ U ∈ N, U ∈ Matrix.unitRowMatrices n r) ∧
      (N.card : ℝ) ≤ (1 + 2 / (δ : ℝ)) ^ (n * r) ∧
      ∀ U ∈ Matrix.unitRowMatrices n r, ∃ U' ∈ N,
        ∀ i : Fin n, ∑ s : Fin r, (U i s - U' i s) ^ 2 ≤ (δ : ℝ) ^ 2 := by
  classical
  obtain ⟨S_row, hS_sub, hS_cov, hS_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hδ
  have hS_ne : S_row.Nonempty := hS_cov.nonempty
    ⟨_, show EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 by simp⟩
  let toMat : (Fin n → S_row) → Matrix (Fin n) (Fin r) ℝ :=
    fun f ↦ Matrix.of fun i s ↦ (f i : EuclideanSpace ℝ (Fin r)).ofLp s
  let N : Finset (Matrix (Fin n) (Fin r) ℝ) := (Finset.univ : Finset (Fin n → S_row)).image toMat
  have hS_row_unit : ∀ v ∈ S_row, ∑ s : Fin r, (v.ofLp s) ^ 2 = 1 := fun v hv ↦ by
    have hm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hS_sub hv
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hS_ne
    exact ⟨toMat (fun _ ↦ ⟨v₀, hv₀⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro U hU; obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hU
    intro i; simpa [toMat] using hS_row_unit (f i).1 (f i).2
  · have hc : N.card ≤ S_row.card ^ n := Finset.card_image_le.trans (by simp)
    have hS_card' : (S_row.card : ℝ) ≤ (1 + 2 / (δ : ℝ)) ^ r := by
      simpa [finrank_euclideanSpace_fin] using hS_card
    calc (N.card : ℝ) ≤ (S_row.card : ℝ) ^ n := by exact_mod_cast hc
      _ ≤ ((1 + 2 / (δ : ℝ)) ^ r) ^ n := by gcongr
      _ = (1 + 2 / (δ : ℝ)) ^ (n * r) := by rw [← pow_mul, mul_comm]
  · intro U hU
    have hex : ∀ i : Fin n, ∃ v : S_row, ‖WithLp.toLp 2 (U i) - v.1‖ ≤ (δ : ℝ) := fun i ↦ by
      have hu : WithLp.toLp 2 (U i) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [hU i]
      obtain ⟨v, hv, hdist⟩ := hS_cov hu
      have hle : dist (WithLp.toLp 2 (U i)) v ≤ (δ : ℝ) := by simpa [edist_dist] using hdist
      exact ⟨⟨v, Finset.mem_coe.mp hv⟩, by simpa [dist_eq_norm] using hle⟩
    choose f hf using hex
    refine ⟨toMat f, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun i ↦ ?_⟩
    simpa [toMat, EuclideanSpace.norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) (hf i) 2

private lemma abs_sum_mul_mul_le_opNorm {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (A₁ A₂ : Matrix (Fin n) (Fin r) ℝ) :
    |∑ s : Fin r, ∑ i : Fin n, ∑ j : Fin n, A₁ i s * B i j * A₂ j s| ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (∑ i : Fin n, ∑ s : Fin r, A₁ i s ^ 2) *
        Real.sqrt (∑ i : Fin n, ∑ s : Fin r, A₂ i s ^ 2) := by
  let x : Fin r → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 (fun i ↦ A₁ i s)
  let y : Fin r → EuclideanSpace ℝ (Fin n) := fun s ↦ WithLp.toLp 2 (fun j ↦ A₂ j s)
  let Bop := B.toEuclideanLin.toContinuousLinearMap
  have hinner (s : Fin r) :
      ∑ i : Fin n, ∑ j : Fin n, A₁ i s * B i j * A₂ j s = ⟪x s, Bop (y s)⟫ := by
    simp only [x, y, Bop, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]
  have h1 : |∑ s : Fin r, ⟪x s, Bop (y s)⟫| ≤ ‖Bop‖ * ∑ s : Fin r, ‖x s‖ * ‖y s‖ := by
    calc |∑ s : Fin r, ⟪x s, Bop (y s)⟫| ≤ ∑ s : Fin r, |⟪x s, Bop (y s)⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin r, ‖x s‖ * ‖Bop (y s)‖ := Finset.sum_le_sum fun s _ ↦ abs_real_inner_le_norm _ _
      _ ≤ ∑ s : Fin r, ‖Bop‖ * (‖x s‖ * ‖y s‖) := Finset.sum_le_sum fun s _ ↦ by
          have := Bop.le_opNorm (y s); nlinarith [norm_nonneg (x s)]
      _ = ‖Bop‖ * ∑ s : Fin r, ‖x s‖ * ‖y s‖ := (Finset.mul_sum _ _ _).symm
  let nx : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun s ↦ ‖x s‖)
  let ny : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun s ↦ ‖y s‖)
  have hnx : ‖nx‖ = Real.sqrt (∑ i : Fin n, ∑ s : Fin r, A₁ i s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact (Finset.sum_congr rfl fun s _ ↦ by simp [nx, x, EuclideanSpace.norm_sq_eq]).trans
      Finset.sum_comm
  have hny : ‖ny‖ = Real.sqrt (∑ i : Fin n, ∑ s : Fin r, A₂ i s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact (Finset.sum_congr rfl fun s _ ↦ by simp [ny, y, EuclideanSpace.norm_sq_eq]).trans
      Finset.sum_comm
  calc |∑ s : Fin r, ⟪x s, Bop (y s)⟫| ≤ ‖Bop‖ * ∑ s : Fin r, ‖x s‖ * ‖y s‖ := h1
    _ ≤ ‖Bop‖ * (‖nx‖ * ‖ny‖) := mul_le_mul_of_nonneg_left
        (by simpa [nx, ny, PiLp.inner_apply, mul_comm] using real_inner_le_norm nx ny)
        (norm_nonneg _)
    _ = _ := by rw [hnx, hny]; ring

private lemma trace_mul_sub_le_two_mul_opNorm {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {U U' : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ Matrix.unitRowMatrices n r)
    (hU' : U' ∈ Matrix.unitRowMatrices n r) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ i : Fin n, ∑ s : Fin r, (U i s - U' i s) ^ 2 ≤ δ ^ 2) :
    |∑ i : Fin n, ∑ j : Fin n, B i j * (U * Uᵀ) i j -
        ∑ i : Fin n, ∑ j : Fin n, B i j * (U' * U'ᵀ) i j| ≤
      2 * (n : ℝ) * δ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  let D : Matrix (Fin n) (Fin r) ℝ := U - U'
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, B i j * (U * Uᵀ) i j) -
        ∑ i : Fin n, ∑ j : Fin n, B i j * (U' * U'ᵀ) i j =
      (∑ s : Fin r, ∑ i : Fin n, ∑ j : Fin n, D i s * B i j * U j s) +
        (∑ s : Fin r, ∑ i : Fin n, ∑ j : Fin n, U' i s * B i j * D j s) := by
    have hterm (i j : Fin n) : B i j * (U * Uᵀ) i j - B i j * (U' * U'ᵀ) i j =
        ∑ s : Fin r, (D i s * B i j * U j s + U' i s * B i j * D j s) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.sub_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hswap (F : Fin n → Fin n → Fin r → ℝ) : ∑ i, ∑ j, ∑ s, F i j s = ∑ s, ∑ i, ∑ j, F i j s :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    simp_rw [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib]; congr 1 <;> exact hswap _
  have hD_sq : Real.sqrt (∑ i : Fin n, ∑ s : Fin r, D i s ^ 2) ≤ Real.sqrt n * δ := by
    have hle : ∑ i : Fin n, ∑ s : Fin r, D i s ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ happrox i).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hle).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ])
  have hU_sq : Real.sqrt (∑ i : Fin n, ∑ s : Fin r, U i s ^ 2) = Real.sqrt n := by
    simp [Matrix.mem_unitRowMatrices_iff.mp hU]
  have hU'_sq : Real.sqrt (∑ i : Fin n, ∑ s : Fin r, U' i s ^ 2) = Real.sqrt n := by
    simp [Matrix.mem_unitRowMatrices_iff.mp hU']
  have hbnd (A₁ A₂ : Matrix (Fin n) (Fin r) ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
      (hA₁ : Real.sqrt (∑ i, ∑ s, A₁ i s ^ 2) ≤ c₁)
      (hA₂ : Real.sqrt (∑ i, ∑ s, A₂ i s ^ 2) ≤ c₂) :
      |∑ s, ∑ i, ∑ j, A₁ i s * B i j * A₂ j s| ≤
        c₁ * c₂ * ‖B.toEuclideanLin.toContinuousLinearMap‖ :=
    (abs_sum_mul_mul_le_opNorm B A₁ A₂).trans (by
      calc ‖B.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (∑ i, ∑ s, A₁ i s ^ 2) *
              Real.sqrt (∑ i, ∑ s, A₂ i s ^ 2)
          ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ * c₁ * c₂ := by gcongr
        _ = c₁ * c₂ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by ring)
  have h1 := (hbnd D U (Real.sqrt n * δ) (Real.sqrt n) (by positivity) (Real.sqrt_nonneg _)
    hD_sq hU_sq.le).trans_eq (by
    rw [show Real.sqrt n * δ * Real.sqrt n = Real.sqrt n ^ 2 * δ by ring,
      Real.sq_sqrt (Nat.cast_nonneg _)])
  have h2 := (hbnd U' D (Real.sqrt n) (Real.sqrt n * δ) (Real.sqrt_nonneg _) (by positivity)
    hU'_sq.le hD_sq).trans_eq (by
    rw [show Real.sqrt n * (Real.sqrt n * δ) = Real.sqrt n ^ 2 * δ by ring,
      Real.sq_sqrt (Nat.cast_nonneg _)])
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

private noncomputable def symmToUpperTriEuclidean (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    EuclideanSpace ℝ (Matrix.UpperTriIdx r) :=
  WithLp.toLp 2 fun p ↦ (if p.1.1 = p.1.2 then (1 : ℝ) else Real.sqrt 2) * M p.1.1 p.1.2

private noncomputable def upperTriEuclideanToSymm (r : ℕ)
    (v : EuclideanSpace ℝ (Matrix.UpperTriIdx r)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℝ) else (Real.sqrt 2)⁻¹) * v.ofLp ⟨(min i j, max i j), min_le_max⟩

private lemma upperTriEuclideanToSymm_symmToUpperTriEuclidean {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm) :
    upperTriEuclideanToSymm r (symmToUpperTriEuclidean r M) = M := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [upperTriEuclideanToSymm, symmToUpperTriEuclidean]
  · have hne : min i j ≠ max i j := by rcases lt_or_gt_of_ne hij with h | h <;> simp [h.le, h.ne]
    simp only [upperTriEuclideanToSymm, Matrix.of_apply, hij, ↓reduceIte,
      symmToUpperTriEuclidean, WithLp.ofLp_toLp, hne]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, inv_mul_cancel_left₀ (by positivity)]
    · rw [min_eq_right h.le, max_eq_left h.le, inv_mul_cancel_left₀ (by positivity), hM.apply j i]

private lemma symmToUpperTriEuclidean_upperTriEuclideanToSymm {r : ℕ}
    (v : EuclideanSpace ℝ (Matrix.UpperTriIdx r)) :
    symmToUpperTriEuclidean r (upperTriEuclideanToSymm r v) = v := by
  ext ⟨⟨i, j⟩, hij⟩; by_cases h : i = j
  · subst h; simp [symmToUpperTriEuclidean, upperTriEuclideanToSymm]
  · simp only [symmToUpperTriEuclidean, upperTriEuclideanToSymm, WithLp.ofLp_toLp,
      Matrix.of_apply, h, ↓reduceIte, min_eq_left hij, max_eq_right hij]
    exact mul_inv_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0) _

private lemma norm_sq_symmToUpperTriEuclidean_sub {r : ℕ} {M₁ M₂ : Matrix (Fin r) (Fin r) ℝ}
    (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm) :
    ‖symmToUpperTriEuclidean r M₁ - symmToUpperTriEuclidean r M₂‖ ^ 2 =
      ∑ a : Fin r, ∑ b : Fin r, (M₁ a b - M₂ a b) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, symmToUpperTriEuclidean, Real.norm_eq_abs, sq_abs]
  rw [sum_upperTriIdx_eq_diag_add_pairIdx, sum_prod_eq_diag_add_pairIdx]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [p.2.ne, ↓reduceIte, ← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      hM₁.apply p.1.1 p.1.2, hM₂.apply p.1.1 p.1.2]; ring

private lemma exists_psd_trace_one_cover {r : ℕ} (hr : 1 ≤ r) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    ∃ Qs : Finset (Matrix (Fin r) (Fin r) ℝ),
      Qs.Nonempty ∧ (∀ Q ∈ Qs, Q.PosSemidef ∧ Q.trace = 1) ∧
      (Qs.card : ℝ) ≤ (1 + 2 / (δ : ℝ)) ^ (r * (r + 1) / 2) ∧
      ∀ M : Matrix (Fin r) (Fin r) ℝ, M.PosSemidef → M.trace = 1 →
        ∃ Q ∈ Qs, ∑ a : Fin r, ∑ b : Fin r, (M a b - Q a b) ^ 2 ≤ (δ : ℝ) ^ 2 := by
  classical
  let S : Set (Matrix (Fin r) (Fin r) ℝ) := {Q | Q.PosSemidef ∧ Q.trace = 1}
  have hA_sub : (symmToUpperTriEuclidean r '' S) ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨Q, ⟨hQ, htr⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖symmToUpperTriEuclidean r Q‖ ^ 2 ≤ 1 := by
      have hsub := norm_sq_symmToUpperTriEuclidean_sub
        (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian) Matrix.isSymm_zero
      rw [show symmToUpperTriEuclidean r 0 = 0 by ext; simp [symmToUpperTriEuclidean],
        sub_zero] at hsub
      simp only [Matrix.zero_apply, sub_zero] at hsub
      have htr2 : ∑ a : Fin r, ∑ b : Fin r, Q a b ^ 2 = (Q ^ 2).trace := by
        have hsym := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
        simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hsym.apply a b]
      have hw : ∑ i : Fin r, hQ.isHermitian.eigenvalues i = 1 := by
        simpa [htr] using (hQ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1).symm
      rw [hsub, htr2, hQ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2]
      calc ∑ i : Fin r, hQ.isHermitian.eigenvalues i ^ 2
          ≤ ∑ i : Fin r, hQ.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦ by
            have h0 := hQ.eigenvalues_nonneg i
            have h1 : hQ.isHermitian.eigenvalues i ≤ 1 := hw ▸
              Finset.single_le_sum (fun j _ ↦ hQ.eigenvalues_nonneg j) (Finset.mem_univ i)
            nlinarith
        _ = 1 := hw
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hnorm_sq
  obtain ⟨N_Q, hNQ_sub, hNQ_cov, hNQ_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (r := 1) hδ hA_sub
  have hQ₀_mem : ((r : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)) ∈ S := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    exact ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr hr_pos.le),
      by simp [Matrix.trace, hr_pos.ne']⟩
  have hNQ_ne : N_Q.Nonempty := hNQ_cov.nonempty ⟨_, Set.mem_image_of_mem _ hQ₀_mem⟩
  refine ⟨N_Q.image (upperTriEuclideanToSymm r), hNQ_ne.image _, ?_, ?_, ?_⟩
  · intro Q hQ; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ; obtain ⟨Q', hQ', rfl⟩ := hNQ_sub hv
    rwa [upperTriEuclideanToSymm_symmToUpperTriEuclidean
      (Matrix.isHermitian_iff_isSymm.mp hQ'.1.isHermitian)]
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Matrix.UpperTriIdx r)) = r * (r + 1) / 2 := by
      rw [finrank_euclideanSpace, Matrix.card_upperTriIdx]
    exact (by exact_mod_cast Finset.card_image_le :
      ((N_Q.image (upperTriEuclideanToSymm r)).card : ℝ) ≤ N_Q.card).trans
      (by simpa [hdim] using hNQ_card)
  · intro M hM hMtr
    obtain ⟨v, hv, hdist⟩ := hNQ_cov (Set.mem_image_of_mem _ ⟨hM, hMtr⟩)
    obtain ⟨Q', hQ', hvQ'⟩ := hNQ_sub hv
    have hQQ' : upperTriEuclideanToSymm r v = Q' := by
      rw [← hvQ']; exact upperTriEuclideanToSymm_symmToUpperTriEuclidean
        (Matrix.isHermitian_iff_isSymm.mp hQ'.1.isHermitian)
    refine ⟨upperTriEuclideanToSymm r v, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv), ?_⟩
    rw [← norm_sq_symmToUpperTriEuclidean_sub (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
        (hQQ' ▸ Matrix.isHermitian_iff_isSymm.mp hQ'.1.isHermitian),
      symmToUpperTriEuclidean_upperTriEuclideanToSymm v]
    have hle : dist (symmToUpperTriEuclidean r M) v ≤ (δ : ℝ) := by simpa [edist_dist] using hdist
    rw [dist_eq_norm] at hle; exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private def goeCoeff {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (p : Matrix.UpperTriIdx n) : ℝ :=
  if p.1.1 = p.1.2 then Real.sqrt (2 / n) * (U * Uᵀ) p.1.1 p.1.1
  else (2 / Real.sqrt n) * (U * Uᵀ) p.1.1 p.1.2

private lemma goeMatrix_inner_eq_sum {n r : ℕ} (ξ : Matrix.UpperTriIdx n → ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, goeMatrix n ξ i j * (U * Uᵀ) i j =
      ∑ p : Matrix.UpperTriIdx n, goeCoeff U p * ξ p := by
  rw [sum_prod_eq_diag_add_pairIdx, sum_upperTriIdx_eq_diag_add_pairIdx]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [goeCoeff, mul_comm, mul_assoc]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsym : (U * Uᵀ) p.1.2 p.1.1 = (U * Uᵀ) p.1.1 p.1.2 := by simp [Matrix.mul_apply, mul_comm]
    simp only [goeMatrix_apply_ne ξ p.2.ne, goeMatrix_apply_ne ξ p.2.ne.symm, goeCoeff, p.2.ne,
      ↓reduceIte, min_eq_left p.2.le, max_eq_right p.2.le, min_eq_right p.2.le,
      max_eq_left p.2.le, hsym]; ring

private lemma sum_goeCoeff_sub_sq {n r : ℕ} (hn : 1 ≤ n) (U V : Matrix (Fin n) (Fin r) ℝ) :
    ∑ p : Matrix.UpperTriIdx n, (goeCoeff U p - goeCoeff V p) ^ 2 =
      (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j - (V * Vᵀ) i j) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_upperTriIdx_eq_diag_add_pairIdx, sum_prod_eq_diag_add_pairIdx, mul_add, Finset.mul_sum,
    Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [goeCoeff, ↓reduceIte, ← mul_sub, mul_pow]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / n)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hUsym : (U * Uᵀ) p.1.2 p.1.1 = (U * Uᵀ) p.1.1 p.1.2 := by simp [Matrix.mul_apply, mul_comm]
    have hVsym : (V * Vᵀ) p.1.2 p.1.1 = (V * Vᵀ) p.1.1 p.1.2 := by simp [Matrix.mul_apply, mul_comm]
    simp only [goeCoeff, p.2.ne, ↓reduceIte, ← mul_sub, mul_pow, div_pow,
      Real.sq_sqrt hn_pos.le, hUsym, hVsym]; ring

private lemma sum_goeCoeff_sq_le {n r : ℕ} (hn : 1 ≤ n) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ Matrix.unitRowMatrices n r) :
    ∑ p : Matrix.UpperTriIdx n, goeCoeff U p ^ 2 ≤ 2 * (n : ℝ) := by
  have h0 : ∑ p : Matrix.UpperTriIdx n, goeCoeff U p ^ 2 =
      (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j) ^ 2 := by
    simpa [goeCoeff] using sum_goeCoeff_sub_sq hn U 0
  have hE : U * Uᵀ ∈ Matrix.elliptope n := Matrix.mul_transpose_self_mem_elliptope hU
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            have habs := Matrix.abs_apply_le_one_of_mem_elliptope hE i j
            rw [← sq_abs]; nlinarith [abs_nonneg ((U * Uᵀ) i j)]
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [h0]
  calc (2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j) ^ 2
      ≤ (2 / (n : ℝ)) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (n : ℝ) := by field_simp [hn_pos.ne']

private lemma goeCoeff_sq_sub_le {n r : ℕ} (hn : 1 ≤ n) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) {U V : Matrix (Fin n) (Fin r) ℝ} {δ : ℝ}
    (hU : ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * (Uᵀ * U) a b - Q a b) ^ 2 ≤ δ ^ 2)
    (hV : ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * (Vᵀ * V) a b - Q a b) ^ 2 ≤ δ ^ 2) :
    ∑ p : Matrix.UpperTriIdx n, (goeCoeff U p - goeCoeff V p) ^ 2 ≤
      (∑ q : Fin n × Fin r,
        (2 * (U * CFC.sqrt Q) q.1 q.2 - 2 * (V * CFC.sqrt Q) q.1 q.2) ^ 2) +
        4 * (n : ℝ) * δ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ((U * Uᵀ) i j - (V * Vᵀ) i j) ^ 2 =
      ∑ a : Fin r, ∑ b : Fin r, ((Uᵀ * U) a b ^ 2 + (Vᵀ * V) a b ^ 2 - 2 * (Uᵀ * V) a b ^ 2) := by
    have hsub (A B : Matrix (Fin n) (Fin r) ℝ) :
        ∑ i : Fin n, ∑ j : Fin n, (A * Aᵀ) i j * (B * Bᵀ) i j =
          ∑ a : Fin r, ∑ b : Fin r, (Aᵀ * B) a b ^ 2 := by
      have hsym : (A * Aᵀ)ᵀ = A * Aᵀ := by simp [Matrix.transpose_mul]
      rw [sum_mul_eq_trace_transpose_mul (A * Aᵀ) (B * Bᵀ), hsym]
      calc (A * Aᵀ * (B * Bᵀ)).trace
          = (Aᵀ * (B * Bᵀ) * A).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm A _, ← Matrix.mul_assoc]
        _ = ((Aᵀ * B) * (Aᵀ * B)ᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((Aᵀ * B)ᵀ * (Aᵀ * B)).trace := Matrix.trace_mul_comm _ _
        _ = ∑ a, ∑ b, (Aᵀ * B) a b ^ 2 := by
            rw [← sum_mul_eq_trace_transpose_mul (Aᵀ * B) (Aᵀ * B)]; simp_rw [← sq]
    have hsub_sq (a b : ℝ) : (a - b) ^ 2 = a * a + b * b - 2 * (a * b) := by ring
    calc ∑ i, ∑ j, ((U * Uᵀ) i j - (V * Vᵀ) i j) ^ 2
        = (∑ i, ∑ j, (U * Uᵀ) i j * (U * Uᵀ) i j) + (∑ i, ∑ j, (V * Vᵀ) i j * (V * Vᵀ) i j) -
            2 * ∑ i, ∑ j, (U * Uᵀ) i j * (V * Vᵀ) i j := by
          simp_rw [hsub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
          rw [hsub U U, hsub V V, hsub U V]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ q : Fin n × Fin r,
        (2 * (U * CFC.sqrt Q) q.1 q.2 - 2 * (V * CFC.sqrt Q) q.1 q.2) ^ 2 =
      4 * ∑ a : Fin r, ∑ b : Fin r, Q a b * ((Uᵀ * U) a b + (Vᵀ * V) a b - 2 * (Uᵀ * V) a b) := by
    let S := CFC.sqrt Q
    have hQsym : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    have hquad : ∑ i : Fin n, ∑ s : Fin r, ((U - V) * S) i s ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, Q a b * ((U - V)ᵀ * (U - V)) a b := by
      have hsq : ∑ i : Fin n, ∑ s : Fin r, ((U - V) * S) i s * ((U - V) * S) i s =
          (((U - V) * S)ᵀ * ((U - V) * S)).trace := sum_mul_eq_trace_transpose_mul _ _
      simp_rw [← sq] at hsq; rw [hsq]
      calc (((U - V) * S)ᵀ * ((U - V) * S)).trace
          = (Sᵀ * ((U - V)ᵀ * (U - V)) * S).trace := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (S * Sᵀ * ((U - V)ᵀ * (U - V))).trace := by
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = (Qᵀ * ((U - V)ᵀ * (U - V))).trace := by rw [hQ.sqrt_mul_transpose_sqrt, hQsym.eq]
        _ = ∑ a, ∑ b, Q a b * ((U - V)ᵀ * (U - V)) a b :=
            (sum_mul_eq_trace_transpose_mul Q _).symm
    have hUV : ∑ a : Fin r, ∑ b : Fin r, Q a b * (Vᵀ * U) a b =
        ∑ a : Fin r, ∑ b : Fin r, Q a b * (Uᵀ * V) a b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show (Vᵀ * U) b a = (Uᵀ * V) a b by simp [Matrix.mul_apply, mul_comm], hQsym.apply a b]
    rw [Fintype.sum_prod_type]
    rw [show ∑ i : Fin n, ∑ s : Fin r, (2 * (U * S) i s - 2 * (V * S) i s) ^ 2 =
        4 * ∑ i : Fin n, ∑ s : Fin r, ((U - V) * S) i s ^ 2 by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦
        by simp [Matrix.sub_mul]; ring, hquad]
    congr 1
    simp_rw [show ∀ a b : Fin r, ((U - V)ᵀ * (U - V)) a b =
        (Uᵀ * U) a b + (Vᵀ * V) a b - (Uᵀ * V) a b - (Vᵀ * U) a b from fun a b ↦ by
      simp [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; ring,
      mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hUV,
      mul_left_comm (Q _ _) 2, ← Finset.mul_sum]; ring
  rw [sum_goeCoeff_sub_sq hn, h1, h2]
  have hid : (2 / (n : ℝ)) * ∑ a : Fin r, ∑ b : Fin r,
          ((Uᵀ * U) a b ^ 2 + (Vᵀ * V) a b ^ 2 - 2 * (Uᵀ * V) a b ^ 2) -
        4 * ∑ a : Fin r, ∑ b : Fin r, Q a b * ((Uᵀ * U) a b + (Vᵀ * V) a b - 2 * (Uᵀ * V) a b) =
      (2 / (n : ℝ)) * ∑ a : Fin r, ∑ b : Fin r, (((Uᵀ * U) a b - n * Q a b) ^ 2 +
        ((Vᵀ * V) a b - n * Q a b) ^ 2 - 2 * ((Uᵀ * V) a b - n * Q a b) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    field_simp [hn_pos.ne']; ring
  have hle_sum : (2 / (n : ℝ)) * ∑ a : Fin r, ∑ b : Fin r, (((Uᵀ * U) a b - n * Q a b) ^ 2 +
          ((Vᵀ * V) a b - n * Q a b) ^ 2 - 2 * ((Uᵀ * V) a b - n * Q a b) ^ 2) ≤
      (2 / (n : ℝ)) * (∑ a : Fin r, ∑ b : Fin r, ((Uᵀ * U) a b - n * Q a b) ^ 2 +
        ∑ a : Fin r, ∑ b : Fin r, ((Vᵀ * V) a b - n * Q a b) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ ↦ by linarith [sq_nonneg ((Uᵀ * V) a b - n * Q a b)]
  have hscale (M : Matrix (Fin r) (Fin r) ℝ)
      (hM : ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * M a b - Q a b) ^ 2 ≤ δ ^ 2) :
      ∑ a : Fin r, ∑ b : Fin r, (M a b - n * Q a b) ^ 2 ≤ (n : ℝ) ^ 2 * δ ^ 2 :=
    (show ∑ a : Fin r, ∑ b : Fin r, (M a b - n * Q a b) ^ 2 =
      (n : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * M a b - Q a b) ^ 2 by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        field_simp [hn_pos.ne']) ▸ mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have hbound : (2 / (n : ℝ)) * (∑ a, ∑ b, ((Uᵀ * U) a b - n * Q a b) ^ 2 +
        ∑ a, ∑ b, ((Vᵀ * V) a b - n * Q a b) ^ 2) ≤ 4 * (n : ℝ) * δ ^ 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add (hscale _ hU) (hscale _ hV)) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  linarith

private lemma integrable_sqrt_quadForm {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) :
    Integrable (fun v : Fin r → ℝ ↦ Real.sqrt (v ⬝ᵥ (Q *ᵥ v)))
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) := by
  let S := CFC.sqrt Q
  have hcont : Continuous (fun v : Fin r → ℝ ↦ Real.sqrt (v ⬝ᵥ (Q *ᵥ v))) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hdom : Integrable (fun v : Fin r → ℝ ↦ ∑ s : Fin r, ∑ b : Fin r, |S s b| * |v b|)
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_abs_eval_pi_gaussianReal b).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← quadForm_sqrt_mulVec hQ v]
  have hle : ∑ s : Fin r, (S *ᵥ v) s ^ 2 ≤ (∑ s : Fin r, |(S *ᵥ v) s|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (f := fun s ↦ |(S *ᵥ v) s|)
      fun s _ ↦ abs_nonneg ((S *ᵥ v) s)
  calc Real.sqrt (∑ s : Fin r, (S *ᵥ v) s ^ 2) ≤ ∑ s : Fin r, |(S *ᵥ v) s| :=
        (Real.sqrt_le_sqrt hle).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun s _ ↦ abs_nonneg ((S *ᵥ v) s)))
    _ ≤ ∑ s : Fin r, ∑ b : Fin r, |S s b| * |v b| := Finset.sum_le_sum fun s _ ↦ by
        simp only [S, Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ by rw [abs_mul])

private lemma integrable_sup'_linear_pi {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
  have hdom : Integrable (fun x : ι → ℝ ↦ ∑ i : I, ∑ a : ι, |C i a| * |x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ∑ a : ι, C i a * x a)
  rw [hi₀]
  calc |∑ a : ι, C i₀ a * x a| ≤ ∑ a : ι, |C i₀ a * x a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ι, |C i₀ a| * |x a| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : I, ∑ a : ι, |C i a| * |x a| := Finset.single_le_sum
        (f := fun i : I ↦ ∑ a : ι, |C i a| * |x a|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀)

private lemma hasSubgaussianMGF_scaled_eval {I : Type*} [Fintype I] (U : I) (c : ℝ) :
    HasSubgaussianMGF (fun z : I → ℝ ↦ c * z U) ⟨c ^ 2, sq_nonneg _⟩
      (Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  have h1 : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have hpar : (⟨c ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) = ⟨c ^ 2, sq_nonneg _⟩ := mul_one _
  have h2 : HasSubgaussianMGF (fun x : ℝ ↦ c * x) ⟨c ^ 2, sq_nonneg _⟩ (gaussianReal 0 1) := by
    simpa only [id_eq, hpar] using h1.const_mul c
  refine HasSubgaussianMGF.of_map (Y := fun z : I → ℝ ↦ z U) (measurable_pi_apply U).aemeasurable ?_
  change HasSubgaussianMGF (fun x : ℝ ↦ c * x) ⟨c ^ 2, sq_nonneg _⟩
    (Measure.map (fun z : I → ℝ ↦ z U) (Measure.pi fun _ : I ↦ gaussianReal 0 1))
  rwa [(measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) U).map_eq]

private lemma integral_cell_sup'_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {δ : ℝ≥0}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (htr : Q.trace = 1)
    {I_cell : Finset (Matrix (Fin n) (Fin r) ℝ)} (hI : I_cell.Nonempty)
    (hI_unit : ∀ U ∈ I_cell, U ∈ Matrix.unitRowMatrices n r)
    (hI_cell : ∀ U ∈ I_cell,
      ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * (Uᵀ * U) a b - Q a b) ^ 2 ≤ (δ : ℝ) ^ 2) :
    ∫ ξ, (I_cell.sup' hI fun U ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j) ∂goeMeasure n ≤
      2 * (n : ℝ) * gaussianNormRatio r +
        2 * (δ : ℝ) * Real.sqrt ((n : ℝ) * Real.log (I_cell.card : ℝ)) := by
  classical
  let I := ↥I_cell; have : Nonempty I := hI.coe_sort
  let A : I → Matrix.UpperTriIdx n → ℝ := fun U p ↦ goeCoeff U.1 p
  let B : I → (Fin n × Fin r) ⊕ I → ℝ := fun U q ↦
    Sum.elim (fun s : Fin n × Fin r ↦ 2 * (U.1 * CFC.sqrt Q) s.1 s.2)
      (fun W : I ↦ if U = W then Real.sqrt (2 * n) * (δ : ℝ) else 0) q
  have hcomp (U V : I) : ∑ p : Matrix.UpperTriIdx n, (A U p - A V p) ^ 2 ≤
      ∑ q : (Fin n × Fin r) ⊕ I, (B U q - B V q) ^ 2 := by
    rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
    by_cases hUV : U = V
    · subst hUV; simp
    · have hZ : ∑ W : I, ((if U = W then Real.sqrt (2 * n) * (δ : ℝ) else 0) -
            (if V = W then Real.sqrt (2 * n) * (δ : ℝ) else 0)) ^ 2 =
          4 * (n : ℝ) * (δ : ℝ) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ U),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hUV, Finset.mem_univ V⟩),
          Finset.sum_eq_zero fun W hW ↦ by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hW).2).1.symm,
              (Finset.mem_erase.mp hW).1.symm], add_zero]
        simp only [↓reduceIte, Ne.symm hUV, hUV, sub_zero, zero_sub, neg_sq, mul_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)]; ring
      rw [hZ]; exact goeCoeff_sq_sub_le hn hQ (hI_cell U.1 U.2) (hI_cell V.1 V.2)
  have hSF := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B hcomp
  have hLHS_eq :
      ∫ ξ, (I_cell.sup' hI fun U ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j) ∂goeMeasure n =
        ∫ ξ, (Finset.univ.sup' Finset.univ_nonempty fun U : I ↦
          ∑ p : Matrix.UpperTriIdx n, A U p * ξ p) ∂goeMeasure n := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp_rw [fun U ↦ goeMatrix_inner_eq_sum ξ U]; dsimp only [A]
    exact le_antisymm
      (Finset.sup'_le hI _ fun U hU ↦ Finset.le_sup' (f := fun W : I ↦ ∑ p, goeCoeff W.1 p * ξ p)
        (Finset.mem_univ (⟨U, hU⟩ : I)))
      (Finset.sup'_le Finset.univ_nonempty _ fun W _ ↦
        Finset.le_sup' (f := fun U ↦ ∑ p, goeCoeff U p * ξ p) W.2)
  rw [hLHS_eq]; refine hSF.trans ?_
  let μB : Measure ((Fin n × Fin r) ⊕ I → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let rowFn (i : Fin n) (h : (Fin n × Fin r) ⊕ I → ℝ) (s : Fin r) : ℝ := h (Sum.inl (i, s))
  let zFn (h : (Fin n × Fin r) ⊕ I → ℝ) (U : I) : ℝ := h (Sum.inr U)
  have hmp_row (i : Fin n) :
      MeasurePreserving (rowFn i) μB (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_pi_comp_embedding _
      ⟨fun s ↦ Sum.inl (i, s), fun _ _ h ↦ by simpa using h⟩
  have hmp_z : MeasurePreserving zFn μB (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_pi_comp_embedding _ ⟨Sum.inr, fun _ _ h ↦ Sum.inr.inj h⟩
  have hpt (h : (Fin n × Fin r) ⊕ I → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun U : I ↦ ∑ q, B U q * h q) ≤
        2 * (∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) +
          Finset.univ.sup' Finset.univ_nonempty
            fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h U := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun U _ ↦ ?_
    rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
    have hY : ∑ q : Fin n × Fin r, 2 * (U.1 * CFC.sqrt Q) q.1 q.2 * h (Sum.inl q) ≤
        2 * ∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show ∑ s : Fin r, 2 * (U.1 * CFC.sqrt Q) i s * h (Sum.inl (i, s)) =
          2 * ∑ a : Fin r, U.1 i a * (CFC.sqrt Q *ᵥ rowFn i h) a by
        simp_rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, rowFn]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      let u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (U.1 i)
      let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (CFC.sqrt Q *ᵥ rowFn i h)
      have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u, hI_unit U.1 U.2 i]
      have hv : ‖v‖ = Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h)) := by
        rw [EuclideanSpace.norm_eq]; congr 1
        simpa [v, Real.norm_eq_abs, sq_abs] using quadForm_sqrt_mulVec hQ (rowFn i h)
      rw [show ∑ a : Fin r, U.1 i a * (CFC.sqrt Q *ᵥ rowFn i h) a = ⟪u, v⟫ by
        simp [u, v, PiLp.inner_apply, mul_comm]]
      exact (real_inner_le_norm u v).trans_eq (by rw [hu, one_mul, hv])
    rw [show ∑ W : I, (if U = W then Real.sqrt (2 * n) * (δ : ℝ) else 0) * h (Sum.inr W) =
        Real.sqrt (2 * n) * (δ : ℝ) * zFn h U by simp [zFn]]
    exact add_le_add hY
      (Finset.le_sup' (fun W : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h W) (Finset.mem_univ U))
  have hcont_q : Continuous (fun v : Fin r → ℝ ↦ Real.sqrt (v ⬝ᵥ (Q *ᵥ v))) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hint_Y_row (i : Fin n) :
      Integrable (fun h ↦ Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) μB :=
    (hmp_row i).integrable_comp hcont_q.aestronglyMeasurable |>.mpr (integrable_sqrt_quadForm hQ)
  have hint_Y :
      Integrable (fun h ↦ 2 * ∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) μB :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_Y_row i).const_mul 2
  have hcont_z : Continuous (fun z : I → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * z U) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
  have hint_Z : Integrable (fun h ↦
      Finset.univ.sup' Finset.univ_nonempty fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h U) μB :=
    (hmp_z.integrable_comp hcont_z.aestronglyMeasurable).mpr
      (ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF Finset.univ_nonempty
        fun U _ ↦ hasSubgaussianMGF_scaled_eval U _)
  have hY_int : ∫ h, 2 * (∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) ∂μB ≤
      2 * (n : ℝ) * gaussianNormRatio r := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_Y_row i]
    calc 2 * ∑ i : Fin n, ∫ h, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h)) ∂μB
        ≤ 2 * ∑ _i : Fin n, gaussianNormRatio r := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ by
            rw [integral_comp_mp (hmp_row i) (fun v : Fin r → ℝ ↦ Real.sqrt (v ⬝ᵥ (Q *ᵥ v)))
              hcont_q.aestronglyMeasurable]
            exact integral_sqrt_quadForm_le_gaussianNormRatio hr hQ htr) zero_le_two
      _ = 2 * (n : ℝ) * gaussianNormRatio r := by simp [mul_assoc]
  have hZ_int : ∫ h, (Finset.univ.sup' Finset.univ_nonempty
        fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h U) ∂μB ≤
      2 * (δ : ℝ) * Real.sqrt ((n : ℝ) * Real.log (I_cell.card : ℝ)) := by
    rw [integral_comp_mp hmp_z (fun z : I → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * z U)
      hcont_z.aestronglyMeasurable]
    have hcard : (Finset.univ : Finset I).card = I_cell.card := Fintype.card_coe I_cell
    refine (ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF Finset.univ_nonempty
      (X := fun (U : I) (z : I → ℝ) ↦ Real.sqrt (2 * n) * (δ : ℝ) * z U)
      fun U _ ↦ hasSubgaussianMGF_scaled_eval U _).trans_eq ?_
    rw [hcard]
    change Real.sqrt (2 * ((Real.sqrt (2 * n) * (δ : ℝ)) ^ 2) * Real.log (I_cell.card : ℝ)) = _
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show 2 * (2 * (n : ℝ) * (δ : ℝ) ^ 2) * Real.log (I_cell.card : ℝ) =
        (2 * (δ : ℝ)) ^ 2 * ((n : ℝ) * Real.log (I_cell.card : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun U : I ↦ ∑ q, B U q * h q) ∂μB
      ≤ ∫ h, (2 * (∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) +
          Finset.univ.sup' Finset.univ_nonempty
            fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h U) ∂μB :=
        integral_mono (integrable_sup'_linear_pi B) (hint_Y.add hint_Z) hpt
    _ = (∫ h, 2 * (∑ i : Fin n, Real.sqrt (rowFn i h ⬝ᵥ (Q *ᵥ rowFn i h))) ∂μB) +
          ∫ h, (Finset.univ.sup' Finset.univ_nonempty
            fun U : I ↦ Real.sqrt (2 * n) * (δ : ℝ) * zFn h U) ∂μB := integral_add hint_Y hint_Z
    _ ≤ 2 * (n : ℝ) * gaussianNormRatio r +
          2 * (δ : ℝ) * Real.sqrt ((n : ℝ) * Real.log (I_cell.card : ℝ)) :=
        add_le_add hY_int hZ_int

private lemma integral_sup'_cellMax_le {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {K_fin : Finset α} (hK : K_fin.Nonempty) (f : α → (Matrix.UpperTriIdx n → ℝ) → ℝ)
    (hf_lip : ∀ k ∈ K_fin, LipschitzWith ⟨Real.sqrt (2 * n), Real.sqrt_nonneg _⟩
      (fun x : EuclideanSpace ℝ (Matrix.UpperTriIdx n) ↦ f k x.ofLp)) :
    ∫ ξ, (K_fin.sup' hK fun k ↦ f k ξ) ∂goeMeasure n ≤
      (K_fin.sup' hK fun k ↦ ∫ ξ, f k ξ ∂goeMeasure n) +
        4 * Real.sqrt ((n : ℝ) * Real.log (2 * (K_fin.card : ℝ))) := by
  let μ := goeMeasure n; let K : ℝ≥0 := ⟨Real.sqrt (2 * n), Real.sqrt_nonneg _⟩
  have htoLp : Continuous (WithLp.toLp 2 : (Matrix.UpperTriIdx n → ℝ) →
      EuclideanSpace ℝ (Matrix.UpperTriIdx n)) := by fun_prop
  have hf_int (k : α) (hk : k ∈ K_fin) : Integrable (f k) μ := by
    refine ((integrable_const |f k 0|).add ((integrable_finsetSum Finset.univ fun p _ ↦
        integrable_abs_eval_pi_gaussianReal p).const_mul (K : ℝ))).mono'
      ((hf_lip k hk).continuous.comp htoLp).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hdist : dist (f k ξ) (f k 0) ≤ (K : ℝ) * ‖WithLp.toLp 2 ξ‖ := by
      simpa [K, dist_zero_right] using (hf_lip k hk).dist_le_mul (WithLp.toLp 2 ξ) 0
    have hnorm_l1 : ‖WithLp.toLp 2 ξ‖ ≤ ∑ p : Matrix.UpperTriIdx n, |ξ p| := by
      rw [EuclideanSpace.norm_eq]
      have hle : ∑ p : Matrix.UpperTriIdx n, ‖ξ p‖ ^ 2 ≤ (∑ p : Matrix.UpperTriIdx n, ‖ξ p‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      exact (Real.sqrt_le_sqrt hle).trans_eq (by
        rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]; simp [Real.norm_eq_abs])
    calc |f k ξ| ≤ |f k 0| + dist (f k ξ) (f k 0) := by
          rw [Real.dist_eq]; linarith [abs_sub_abs_le_abs_sub (f k ξ) (f k 0)]
      _ ≤ |f k 0| + (K : ℝ) * ‖WithLp.toLp 2 ξ‖ := add_le_add_right hdist _
      _ ≤ |f k 0| + (K : ℝ) * ∑ p : Matrix.UpperTriIdx n, |ξ p| := by gcongr
  let m₀ : ℝ := K_fin.sup' hK fun k ↦ ∫ ξ, f k ξ ∂μ
  let M : (Matrix.UpperTriIdx n → ℝ) → ℝ := fun ξ ↦ K_fin.sup' hK fun k ↦ f k ξ
  let W : (Matrix.UpperTriIdx n → ℝ) → ℝ := fun ξ ↦ M ξ - m₀
  let Wpos : (Matrix.UpperTriIdx n → ℝ) → ℝ := fun ξ ↦ max (W ξ) 0
  have hM_cont : Continuous M := Continuous.finset_sup'_apply hK fun k hk ↦
    (hf_lip k hk).continuous.comp htoLp
  have hM_int : Integrable M μ :=
    (integrable_finsetSum K_fin fun k hk ↦ (hf_int k hk).abs).mono' hM_cont.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs]
        obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hK fun k ↦ f k ξ
        exact (by dsimp only [M]; rw [hk₀_eq] : |M ξ| = |f k₀ ξ|).trans_le
          (Finset.single_le_sum (f := fun k ↦ |f k ξ|) (fun _ _ ↦ abs_nonneg _) hk₀))
  have hW_int : Integrable W μ := hM_int.sub (integrable_const m₀)
  have hWpos_int : Integrable Wpos μ :=
    hW_int.norm.mono' ((hM_cont.sub continuous_const).max continuous_const).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have htail (t : ℝ) (ht : 0 ≤ t) :
      μ.real {ξ | t ≤ W ξ} ≤ (K_fin.card : ℝ) * Real.exp (-t ^ 2 / (4 * (n : ℝ))) := by
    have hsub : {ξ | t ≤ W ξ} ⊆ ⋃ k ∈ K_fin, {ξ | t ≤ f k ξ - ∫ y, f k y ∂μ} := by
      intro ξ hξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hξ ⊢
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hK fun k ↦ f k ξ
      have hm₀ : ∫ y, f k₀ y ∂μ ≤ m₀ := Finset.le_sup' (fun k ↦ ∫ y, f k y ∂μ) hk₀
      exact ⟨k₀, hk₀, by change t ≤ M ξ - m₀ at hξ; dsimp only [M] at hξ; linarith⟩
    classical
    have hcard_le : μ.real {ξ | t ≤ W ξ} ≤ ∑ k ∈ K_fin, μ.real {ξ | t ≤ f k ξ - ∫ y, f k y ∂μ} := by
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      have hfin : ∀ K' : Finset α, μ.real (⋃ k ∈ K', {ξ | t ≤ f k ξ - ∫ y, f k y ∂μ}) ≤
          ∑ k ∈ K', μ.real {ξ | t ≤ f k ξ - ∫ y, f k y ∂μ} := fun K' ↦ by
        induction K' using Finset.induction_on with
        | empty => simp
        | insert a K' ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (measureReal_union_le _ _).trans (by gcongr)
      exact hfin K_fin
    refine hcard_le.trans ?_
    calc ∑ k ∈ K_fin, μ.real {ξ | t ≤ f k ξ - ∫ y, f k y ∂μ}
        ≤ ∑ _k ∈ K_fin, Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := Finset.sum_le_sum fun k hk ↦
            ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
              (hf_lip k hk) ht
      _ = (K_fin.card : ℝ) * Real.exp (-t ^ 2 / (4 * (n : ℝ))) := by
          rw [show 2 * (K : ℝ) ^ 2 = 4 * (n : ℝ) by
            rw [show (K : ℝ) = Real.sqrt (2 * n) from rfl, Real.sq_sqrt (by positivity)]; ring,
            Finset.sum_const, nsmul_eq_mul]
  have hlog2 : (1 / 2 : ℝ) < Real.log (2 * (K_fin.card : ℝ)) := by
    have hc1 : (1 : ℝ) ≤ K_fin.card := by exact_mod_cast hK.card_pos
    linarith [Real.log_two_gt_d9,
      Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * K_fin.card)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t₀ : ℝ := Real.sqrt (4 * (n : ℝ) * Real.log (2 * (K_fin.card : ℝ)))
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
  have ht₀_sq : t₀ ^ 2 = 4 * (n : ℝ) * Real.log (2 * (K_fin.card : ℝ)) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  let g : ℝ → ℝ := fun t ↦
    if t ≤ t₀ then 1 else (K_fin.card : ℝ) * Real.exp (-(t₀ / (4 * (n : ℝ))) * t)
  have hIoc_int : IntegrableOn g (Set.Ioc 0 t₀) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioc
  have hneg : -(t₀ / (4 * (n : ℝ))) < 0 := neg_lt_zero.mpr (by positivity)
  have hIoi_int : IntegrableOn g (Set.Ioi t₀) :=
    ((integrableOn_exp_mul_Ioi hneg t₀).const_mul (K_fin.card : ℝ)).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ by simp [g, not_le.mpr ht]))
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀.le]; exact hIoc_int.union hIoi_int
  have htail_le : ∀ t ∈ Set.Ioi (0 : ℝ), ‖μ.real {ξ | t ≤ Wpos ξ}‖ ≤ g t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hset : {ξ | t ≤ Wpos ξ} = {ξ | t ≤ W ξ} := by ext ξ; simp [Wpos, ht_pos]
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, hset]
    by_cases hle : t ≤ t₀
    · simp only [g, hle, ↓reduceIte]; exact measureReal_le_one
    · have hlt : t₀ < t := lt_of_not_ge hle; simp only [g, hle, ↓reduceIte]
      refine (htail t ht_pos.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Nat.cast_nonneg _))
      have hsq : t₀ * t ≤ t ^ 2 := by nlinarith [ht₀.le, ht_pos.le]
      rw [show -(t₀ / (4 * (n : ℝ))) * t = -(t₀ * t) / (4 * (n : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hWpos_tail_int : IntegrableOn (fun t ↦ μ.real {ξ | t ≤ Wpos ξ}) (Set.Ioi 0) :=
    hg_int.mono' (Measurable.ennreal_toReal
      (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans h)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ htail_le))
  have hg_Ioc_eq : ∫ t in Set.Ioc 0 t₀, g t = t₀ := by
    have hc : Set.EqOn g (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 t₀) := fun t ht ↦ by
      dsimp [g]; split_ifs <;> [rfl; linarith [ht.2]]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le ht₀.le, sub_zero]
  have hg_Ioi_eq : ∫ t in Set.Ioi t₀, g t ≤ t₀ := by
    have hKc_pos : (0 : ℝ) < K_fin.card := by exact_mod_cast hK.card_pos
    have hc : Set.EqOn g (fun t ↦ (K_fin.card : ℝ) * Real.exp (-(t₀ / (4 * (n : ℝ))) * t))
        (Set.Ioi t₀) := fun t ht ↦ by dsimp [g]; split_ifs <;> [linarith [Set.mem_Ioi.mp ht]; rfl]
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul,
      integral_exp_mul_Ioi hneg t₀]
    have hexp : Real.exp (-(t₀ / (4 * (n : ℝ))) * t₀) = (2 * (K_fin.card : ℝ))⁻¹ := by
      rw [show -(t₀ / (4 * (n : ℝ))) * t₀ = -(t₀ ^ 2 / (4 * (n : ℝ))) by ring, ht₀_sq,
        show -((4 * (n : ℝ) * Real.log (2 * (K_fin.card : ℝ))) / (4 * (n : ℝ))) =
          -Real.log (2 * (K_fin.card : ℝ)) by field_simp [hn_pos.ne'],
        Real.exp_neg, Real.exp_log (by positivity)]
    rw [hexp, show (K_fin.card : ℝ) * (-(2 * (K_fin.card : ℝ))⁻¹ / -(t₀ / (4 * (n : ℝ)))) =
        2 * (n : ℝ) / t₀ by field_simp [hKc_pos.ne', ht₀.ne', hn_pos.ne']; ring,
      div_le_iff₀ ht₀, ← sq, ht₀_sq]
    nlinarith [hlog2]
  have hlayer : ∫ ξ, Wpos ξ ∂μ ≤ 4 * Real.sqrt ((n : ℝ) * Real.log (2 * (K_fin.card : ℝ))) := by
    rw [hWpos_int.integral_eq_integral_meas_le (ae_of_all _ fun _ ↦ le_max_right _ _)]
    calc ∫ t in Set.Ioi 0, μ.real {ξ | t ≤ Wpos ξ}
        ≤ ∫ t in Set.Ioi 0, g t := setIntegral_mono_on hWpos_tail_int hg_int measurableSet_Ioi
          fun t ht ↦ by
            have := htail_le t ht; rwa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at this
      _ = (∫ t in Set.Ioc 0 t₀, g t) + ∫ t in Set.Ioi t₀, g t := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀.le,
            setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc_int hIoi_int]
      _ ≤ t₀ + t₀ := add_le_add hg_Ioc_eq.le hg_Ioi_eq
      _ = 4 * Real.sqrt ((n : ℝ) * Real.log (2 * (K_fin.card : ℝ))) := by
          dsimp only [t₀]
          rw [show 4 * (n : ℝ) * Real.log (2 * (K_fin.card : ℝ)) =
              2 ^ 2 * ((n : ℝ) * Real.log (2 * (K_fin.card : ℝ))) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]; ring
  have hW_le := (integral_mono hW_int hWpos_int fun _ ↦ le_max_left _ _).trans hlayer
  have hW_eq : ∫ ξ, W ξ ∂μ = (∫ ξ, M ξ ∂μ) - m₀ := by
    change ∫ ξ, (M ξ - m₀) ∂μ = (∫ ξ, M ξ ∂μ) - m₀
    rw [integral_sub hM_int (integrable_const m₀)]; simp [μ]
  linarith

private lemma stepOne_error_terms_le {n r N_card Qs_card : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hN_pos : 1 ≤ N_card) (hQ_pos : 1 ≤ Qs_card)
    (hN : (N_card : ℝ) ≤ (1 + 2 * (n : ℝ) ^ 3) ^ (n * r))
    (hQ : (Qs_card : ℝ) ≤ (1 + 2 * (n : ℝ) ^ 3) ^ (r * (r + 1) / 2)) :
    (2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt ((n : ℝ) * Real.log N_card)) / n +
        (4 * Real.sqrt ((n : ℝ) * Real.log (2 * Qs_card))) / n +
        (2 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (2 * Real.sqrt 2)) / n ≤
      21 * (r : ℝ) * Real.sqrt (Real.log n / n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1_real : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlogn_gt : (1 / 2 : ℝ) < Real.log n := by
    have := Real.log_le_log (by norm_num) hn2_real; linarith [Real.log_two_gt_d9]
  have hbase_le : 1 + 2 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    calc 1 + 2 * (n : ℝ) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by linarith
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
      _ = (n : ℝ) ^ 5 := by ring
  have hsqr : Real.sqrt r ≤ r :=
    (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt hr_pos.le]; nlinarith) hr_pos.le).2
  have h1 : Real.sqrt n / n = (Real.sqrt n)⁻¹ := by
    have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le]
    field_simp [hsqn_ne]
  have hterm1 : (2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt ((n : ℝ) * Real.log N_card)) / n ≤
      5 * (r : ℝ) * Real.sqrt (Real.log n / n) := by
    have hN_pow : (N_card : ℝ) ≤ (n : ℝ) ^ (5 * n * r) :=
      (hN.trans (pow_le_pow_left₀ (by positivity) hbase_le _)).trans_eq (by rw [← pow_mul]; ring_nf)
    have hlogN : Real.log N_card ≤ 5 * (n : ℝ) * (r : ℝ) * Real.log n :=
      (Real.log_le_log (by exact_mod_cast hN_pos) hN_pow).trans_eq (by
        rw [Real.log_pow]; push_cast; ring)
    have hsqrt_N : Real.sqrt ((n : ℝ) * Real.log N_card) ≤
        (n : ℝ) * Real.sqrt (5 * (r : ℝ) * Real.log n) := by
      have hmul : (n : ℝ) * Real.log N_card ≤ (n : ℝ) ^ 2 * (5 * (r : ℝ) * Real.log n) := by
        calc (n : ℝ) * Real.log N_card ≤ (n : ℝ) * (5 * (n : ℝ) * (r : ℝ) * Real.log n) := by gcongr
          _ = (n : ℝ) ^ 2 * (5 * (r : ℝ) * Real.log n) := by ring
      exact (Real.sqrt_le_sqrt hmul).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le])
    have h2sqrt5 : 2 * Real.sqrt 5 ≤ 5 :=
      (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
    have hinv_n3 : ((n : ℝ) ^ 3)⁻¹ ≤ (Real.sqrt n)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hn_pos)
      ((abs_le_of_sq_le_sq' (by
        rw [Real.sq_sqrt hn_pos.le]
        exact (le_self_pow₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num : 3 ≠ 0)).trans
          (le_self_pow₀ (one_le_pow₀ (by linarith)) (by norm_num : 2 ≠ 0))) (by positivity)).2)
    calc (2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt ((n : ℝ) * Real.log N_card)) / n
        ≤ (2 * ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ) * Real.sqrt (5 * (r : ℝ) * Real.log n))) / n := by gcongr
      _ = 2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt (5 * (r : ℝ) * Real.log n) := by field_simp [hn_pos.ne']
      _ ≤ 2 * (Real.sqrt n)⁻¹ * (Real.sqrt 5 * Real.sqrt r * Real.sqrt (Real.log n)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]; gcongr
      _ = (2 * Real.sqrt 5) * Real.sqrt r * Real.sqrt (Real.log n / n) := by
          rw [Real.sqrt_div (by linarith)]; ring
      _ ≤ 5 * (r : ℝ) * Real.sqrt (Real.log n / n) := by gcongr
  have hterm2 : (4 * Real.sqrt ((n : ℝ) * Real.log (2 * Qs_card))) / n ≤
      10 * (r : ℝ) * Real.sqrt (Real.log n / n) := by
    have hr_tri : r * (r + 1) / 2 ≤ r ^ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; nlinarith
    have h2Qs_pow : 2 * (Qs_card : ℝ) ≤ (n : ℝ) ^ (6 * r ^ 2) := by
      have h1_le : (1 : ℝ) ≤ 1 + 2 * (n : ℝ) ^ 3 := le_add_of_nonneg_right (by positivity)
      have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (r ^ 2) :=
        (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
      have h3n : 1 + 2 * (n : ℝ) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by nlinarith
      have h6_le : (6 : ℝ) ≤ (n : ℝ) ^ 3 :=
        (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hn2_real 3)
      calc 2 * (Qs_card : ℝ) ≤ 2 * (1 + 2 * (n : ℝ) ^ 3) ^ (r * (r + 1) / 2) := by gcongr
        _ ≤ 2 * (1 + 2 * (n : ℝ) ^ 3) ^ (r ^ 2) := by gcongr
        _ ≤ (2 : ℝ) ^ (r ^ 2) * (1 + 2 * (n : ℝ) ^ 3) ^ (r ^ 2) :=
            mul_le_mul_of_nonneg_right h2_pow (by positivity)
        _ ≤ (2 : ℝ) ^ (r ^ 2) * (3 * (n : ℝ) ^ 3) ^ (r ^ 2) := by gcongr
        _ = (6 * (n : ℝ) ^ 3) ^ (r ^ 2) := by rw [← mul_pow]; ring_nf
        _ ≤ ((n : ℝ) ^ 6) ^ (r ^ 2) := pow_le_pow_left₀ (by positivity)
            (by calc 6 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right h6_le (pow_nonneg hn_pos.le _)
                  _ = (n : ℝ) ^ 6 := by ring) _
        _ = (n : ℝ) ^ (6 * r ^ 2) := by rw [← pow_mul]
    have hlogQ : Real.log (2 * Qs_card) ≤ 6 * (r : ℝ) ^ 2 * Real.log n :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * Qs_card)) h2Qs_pow).trans_eq
        (by rw [Real.log_pow]; push_cast; ring)
    have hsqrt_Q : Real.sqrt ((n : ℝ) * Real.log (2 * Qs_card)) ≤
        Real.sqrt 6 * (r : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n)) := by
      have hmul : (n : ℝ) * Real.log (2 * Qs_card) ≤
          6 * (r : ℝ) ^ 2 * ((n : ℝ) * Real.log n) := by
        calc (n : ℝ) * Real.log (2 * Qs_card)
            ≤ (n : ℝ) * (6 * (r : ℝ) ^ 2 * Real.log n) := by gcongr
          _ = 6 * (r : ℝ) ^ 2 * ((n : ℝ) * Real.log n) := by ring
      calc Real.sqrt ((n : ℝ) * Real.log (2 * Qs_card))
          ≤ Real.sqrt (6 * (r : ℝ) ^ 2 * ((n : ℝ) * Real.log n)) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt 6 * (r : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hr_pos.le, Real.sqrt_mul hn_pos.le]
    have h4sqrt6 : 4 * Real.sqrt 6 ≤ 10 :=
      (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
    calc (4 * Real.sqrt ((n : ℝ) * Real.log (2 * Qs_card))) / n
        ≤ (4 * (Real.sqrt 6 * (r : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n)))) / n := by gcongr
      _ = (4 * Real.sqrt 6) * (r : ℝ) * Real.sqrt (Real.log n / n) := by
          rw [show 4 * (Real.sqrt 6 * (r : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n))) / n =
            (4 * Real.sqrt 6) * (r : ℝ) * (Real.sqrt (Real.log n) * (Real.sqrt n / n)) by ring,
            h1, ← div_eq_mul_inv, Real.sqrt_div (by linarith)]
      _ ≤ 10 * (r : ℝ) * Real.sqrt (Real.log n / n) := by gcongr
  have hterm3 : (2 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (2 * Real.sqrt 2)) / n ≤
      6 * (r : ℝ) * Real.sqrt (Real.log n / n) := by
    have hn3_le : ((n : ℝ) ^ 3)⁻¹ ≤ Real.sqrt (Real.log n / n) := Real.le_sqrt_of_sq_le (by
      have hn5 : (32 : ℝ) ≤ (n : ℝ) ^ 5 :=
        (by norm_num : (32 : ℝ) = 2 ^ 5).trans_le (pow_le_pow_left₀ (by norm_num) hn2_real 5)
      calc (((n : ℝ) ^ 3)⁻¹) ^ 2 = ((n : ℝ) ^ 5)⁻¹ / n := by rw [inv_pow]; field_simp [hn_pos.ne']
        _ ≤ (1 / 32 : ℝ) / n := div_le_div_of_nonneg_right
            (by rw [one_div]; exact inv_anti₀ (by norm_num) hn5) hn_pos.le
        _ ≤ Real.log n / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    have h4sqrt2 : 4 * Real.sqrt 2 ≤ 6 :=
      (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
    calc (2 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (2 * Real.sqrt 2)) / n
        = (4 * Real.sqrt 2) * ((n : ℝ) ^ 3)⁻¹ := by field_simp [hn_pos.ne']; ring
      _ ≤ 6 * 1 * Real.sqrt (Real.log n / n) := by
          rw [mul_one]; exact mul_le_mul h4sqrt2 hn3_le (by positivity) (by norm_num)
      _ ≤ 6 * (r : ℝ) * Real.sqrt (Real.log n / n) := by gcongr
  linarith

/-- **Step 1 Gaussian upper bound (`\eqref{eq:gaussian}`)**: there exists an absolute constant
`C > 0` such that for all `2 ≤ n` and `1 ≤ r`,
`𝔼[lowRankMax (goeMatrix n ξ) r] / n ≤ 2 * gaussianNormRatio r + C * r * √(Real.log n / n)`. -/
theorem integral_lowRankMax_goeMatrix_le :
    ∃ C > 0, ∀ n r : ℕ, 2 ≤ n → 1 ≤ r →
      (∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n) / n ≤
        2 * gaussianNormRatio r + C * r * Real.sqrt (Real.log n / n) := by
  refine ⟨21, by norm_num, fun n r hn hr ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let δ : ℝ≥0 := ⟨((n : ℝ) ^ 3)⁻¹, inv_nonneg.mpr (pow_nonneg hn_pos.le 3)⟩
  have hδ : δ ≠ 0 := by
    intro h0; have hcoe : (δ : ℝ) = 0 := congrArg NNReal.toReal h0
    have hpos : (0 : ℝ) < (δ : ℝ) := inv_pos.mpr (pow_pos hn_pos 3); linarith
  have hδ_val : (δ : ℝ) = ((n : ℝ) ^ 3)⁻¹ := rfl
  obtain ⟨N, hN_ne, hN_unit, hN_card, hN_approx⟩ := exists_row_net_approx (n := n) hr hδ
  obtain ⟨Qs, _, hQ_prop, hQ_card, hQ_approx⟩ := exists_psd_trace_one_cover hr hδ
  let cell (Q : Matrix (Fin r) (Fin r) ℝ) : Finset (Matrix (Fin n) (Fin r) ℝ) :=
    N.filter fun U ↦ ∑ a : Fin r, ∑ b : Fin r, ((n : ℝ)⁻¹ * (Uᵀ * U) a b - Q a b) ^ 2 ≤ (δ : ℝ) ^ 2
  have hcover_U : ∀ U ∈ N, ∃ Q ∈ Qs, U ∈ cell Q := fun U hU ↦ by
    let Q_U : Matrix (Fin r) (Fin r) ℝ := (n : ℝ)⁻¹ • (Uᵀ * U)
    have hQU_tr : Q_U.trace = 1 := by
      have htrU : (Uᵀ * U).trace = (n : ℝ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        rw [Finset.sum_comm]; simp [Matrix.mem_unitRowMatrices_iff.mp (hN_unit U hU)]
      simp [Q_U, htrU, inv_mul_cancel₀ hn_pos.ne']
    obtain ⟨Q, hQ, hdist⟩ := hQ_approx Q_U
      ((Matrix.posSemidef_conjTranspose_mul_self U).smul (inv_nonneg.mpr hn_pos.le)) hQU_tr
    exact ⟨Q, hQ, Finset.mem_filter.mpr ⟨hU, by simpa [Q_U] using hdist⟩⟩
  let Qs_ne : Finset (Matrix (Fin r) (Fin r) ℝ) := Qs.filter fun Q ↦ (cell Q).Nonempty
  have hQs_ne : Qs_ne.Nonempty := by
    obtain ⟨U₀, hU₀⟩ := hN_ne; obtain ⟨Q₀, hQ₀, hU₀_cell⟩ := hcover_U U₀ hU₀
    exact ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, ⟨U₀, hU₀_cell⟩⟩⟩
  let cellMax (Q : Matrix (Fin r) (Fin r) ℝ) (ξ : Matrix.UpperTriIdx n → ℝ) : ℝ :=
    if h : (cell Q).Nonempty then
      (cell Q).sup' h fun U ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j else 0
  have hpt (ξ : Matrix.UpperTriIdx n → ℝ) : lowRankMax (goeMatrix n ξ) r ≤
      (Qs_ne.sup' hQs_ne fun Q ↦ cellMax Q ξ) +
        2 * (n : ℝ) * (δ : ℝ) * ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ := by
    obtain ⟨U₀, hU₀_unit, hmax₀⟩ := exists_unitRowMatrices_eq_lowRankMax hr (goeMatrix n ξ)
    obtain ⟨U, hU_N, hU_approx⟩ := hN_approx U₀ hU₀_unit
    obtain ⟨Q, hQ_Qs, hU_cell⟩ := hcover_U U hU_N
    have hnet := (abs_le.mp (trace_mul_sub_le_two_mul_opNorm (goeMatrix n ξ) hU₀_unit
      (hN_unit U hU_N) δ.2 hU_approx)).2
    have hcell_le : ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j ≤ cellMax Q ξ := by
      have hcne : (cell Q).Nonempty := ⟨U, hU_cell⟩; simp only [cellMax, hcne, ↓reduceDIte]
      exact Finset.le_sup' (fun W ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (W * Wᵀ) i j) hU_cell
    have hsup_le : cellMax Q ξ ≤ Qs_ne.sup' hQs_ne (fun Q' ↦ cellMax Q' ξ) :=
      Finset.le_sup' (fun Q' ↦ cellMax Q' ξ) (Finset.mem_filter.mpr ⟨hQ_Qs, ⟨U, hU_cell⟩⟩)
    calc lowRankMax (goeMatrix n ξ) r = ∑ i, ∑ j, goeMatrix n ξ i j * (U₀ * U₀ᵀ) i j := hmax₀.symm
      _ ≤ (∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j) +
            2 * (n : ℝ) * (δ : ℝ) * ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ :=
          sub_le_iff_le_add'.mp hnet
      _ ≤ _ := add_le_add (hcell_le.trans hsup_le) le_rfl
  have hlip (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q ∈ Qs_ne) :
      LipschitzWith ⟨Real.sqrt (2 * n), Real.sqrt_nonneg _⟩
        (fun x : EuclideanSpace ℝ (Matrix.UpperTriIdx n) ↦ cellMax Q x.ofLp) := by
    have hcne : (cell Q).Nonempty := (Finset.mem_filter.mp hQ).2
    refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
    simp only [cellMax, hcne, ↓reduceDIte]
    change (cell Q).sup' hcne (fun U ↦ ∑ i, ∑ j, goeMatrix n x.ofLp i j * (U * Uᵀ) i j) ≤
      (cell Q).sup' hcne (fun U ↦ ∑ i, ∑ j, goeMatrix n y.ofLp i j * (U * Uᵀ) i j) +
        Real.sqrt (2 * n) * dist x y
    refine Finset.sup'_le hcne _ fun U hU ↦ ?_
    let c : EuclideanSpace ℝ (Matrix.UpperTriIdx n) := WithLp.toLp 2 (goeCoeff U)
    have hcoe := sum_goeCoeff_sq_le hn1 (hN_unit U (Finset.mem_filter.mp hU).1)
    have hc : ‖c‖ ≤ Real.sqrt (2 * n) := by
      rw [EuclideanSpace.norm_eq]; exact Real.sqrt_le_sqrt (by simpa [c] using hcoe)
    have hdiff : (∑ i, ∑ j, goeMatrix n x.ofLp i j * (U * Uᵀ) i j) -
        (∑ i, ∑ j, goeMatrix n y.ofLp i j * (U * Uᵀ) i j) ≤ Real.sqrt (2 * n) * dist x y := by
      simp_rw [goeMatrix_inner_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [show ∑ p : Matrix.UpperTriIdx n, goeCoeff U p * (x.ofLp p - y.ofLp p) = ⟪c, x - y⟫ by
        simp [c, PiLp.inner_apply, mul_comm], dist_eq_norm]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm c (x - y)).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    have h2 : ∑ i, ∑ j, goeMatrix n y.ofLp i j * (U * Uᵀ) i j ≤
        (cell Q).sup' hcne fun W ↦ ∑ i, ∑ j, goeMatrix n y.ofLp i j * (W * Wᵀ) i j :=
      Finset.le_sup' (fun W ↦ ∑ i, ∑ j, goeMatrix n y.ofLp i j * (W * Wᵀ) i j) hU
    linarith
  have htoLp : Continuous (WithLp.toLp 2 : (Matrix.UpperTriIdx n → ℝ) →
      EuclideanSpace ℝ (Matrix.UpperTriIdx n)) := by fun_prop
  have hsup_int : Integrable (fun ξ ↦ Qs_ne.sup' hQs_ne fun Q ↦ cellMax Q ξ) (goeMeasure n) := by
    have hcell_int (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q ∈ Qs_ne) :
        Integrable (cellMax Q) (goeMeasure n) := by
      have hcne : (cell Q).Nonempty := (Finset.mem_filter.mp hQ).2
      refine (integrable_finsetSum (cell Q) fun U _ ↦ integrable_finsetSum Finset.univ fun p _ ↦
          (integrable_abs_eval_pi_gaussianReal p).const_mul |goeCoeff U p|).mono'
        ((hlip Q hQ).continuous.comp htoLp).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      simp only [cellMax, hcne, ↓reduceDIte, Real.norm_eq_abs]
      obtain ⟨U₀, hU₀, hU₀_eq⟩ := Finset.exists_mem_eq_sup' hcne
        fun U ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j
      rw [hU₀_eq, goeMatrix_inner_eq_sum]
      calc |∑ p, goeCoeff U₀ p * ξ p| ≤ ∑ p, |goeCoeff U₀ p| * |ξ p| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ U ∈ cell Q, ∑ p, |goeCoeff U p| * |ξ p| := Finset.single_le_sum
            (f := fun U ↦ ∑ p, |goeCoeff U p| * |ξ p|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hU₀
    refine (integrable_finsetSum Qs_ne fun Q hQ ↦ (hcell_int Q hQ).abs).mono'
      (Continuous.finset_sup'_apply hQs_ne fun Q hQ ↦
        (hlip Q hQ).continuous.comp htoLp).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    obtain ⟨Q₀, hQ₀, hQ₀_eq⟩ := Finset.exists_mem_eq_sup' hQs_ne fun Q ↦ cellMax Q ξ
    exact (by rw [hQ₀_eq] : |Qs_ne.sup' hQs_ne fun Q ↦ cellMax Q ξ| = |cellMax Q₀ ξ|).trans_le
      (Finset.single_le_sum (f := fun Q ↦ |cellMax Q ξ|) (fun _ _ ↦ abs_nonneg _) hQ₀)
  have hint_le : ∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n ≤
      (∫ ξ, Qs_ne.sup' hQs_ne (fun Q ↦ cellMax Q ξ) ∂goeMeasure n) +
        2 * (n : ℝ) * (δ : ℝ) *
          ∫ ξ, ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ ∂goeMeasure n := by
    calc ∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n
        ≤ ∫ ξ, ((Qs_ne.sup' hQs_ne fun Q ↦ cellMax Q ξ) +
            2 * (n : ℝ) * (δ : ℝ) * ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖)
            ∂goeMeasure n := integral_mono (integrable_lowRankMax_goeMatrix n r)
              (hsup_int.add ((integrable_opNorm_goeMatrix n).const_mul _)) hpt
      _ = _ := by
          rw [integral_add hsup_int ((integrable_opNorm_goeMatrix n).const_mul _),
            integral_const_mul]
  have heach_cell : Qs_ne.sup' hQs_ne (fun Q ↦ ∫ ξ, cellMax Q ξ ∂goeMeasure n) ≤
      2 * (n : ℝ) * gaussianNormRatio r +
        2 * (δ : ℝ) * Real.sqrt ((n : ℝ) * Real.log (N.card : ℝ)) := by
    refine Finset.sup'_le hQs_ne _ fun Q hQ ↦ ?_
    have hQ_mem : Q ∈ Qs := (Finset.mem_filter.mp hQ).1
    have hcne : (cell Q).Nonempty := (Finset.mem_filter.mp hQ).2
    rw [show (fun ξ ↦ cellMax Q ξ) =
      fun ξ ↦ (cell Q).sup' hcne fun U ↦ ∑ i, ∑ j, goeMatrix n ξ i j * (U * Uᵀ) i j from
        funext fun ξ ↦ by simp [cellMax, hcne]]
    have hbound := integral_cell_sup'_le hn1 hr (hQ_prop Q hQ_mem).1 (hQ_prop Q hQ_mem).2 hcne
      (fun U hU ↦ hN_unit U (Finset.mem_filter.mp hU).1) (fun U hU ↦ (Finset.mem_filter.mp hU).2)
    have hlog_le : Real.log ((cell Q).card : ℝ) ≤ Real.log (N.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast hcne.card_pos)
        (by exact_mod_cast Finset.card_filter_le _ _)
    calc _ ≤ 2 * (n : ℝ) * gaussianNormRatio r +
            2 * (δ : ℝ) * Real.sqrt ((n : ℝ) * Real.log ((cell Q).card : ℝ)) := hbound
      _ ≤ _ := by gcongr
  have hmax_cells := integral_sup'_cellMax_le hn1 hQs_ne cellMax hlip
  have hop_le := integral_l2_opNorm_goeMatrix_le n
  have htotal : ∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n ≤
      2 * (n : ℝ) * gaussianNormRatio r +
        2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (N.card : ℝ)) +
        4 * Real.sqrt ((n : ℝ) * Real.log (2 * (Qs_ne.card : ℝ))) +
        2 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (2 * Real.sqrt 2) := by
    have h4 : 2 * (n : ℝ) * (δ : ℝ) *
          ∫ ξ, ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ ∂goeMeasure n ≤
        2 * (n : ℝ) * (δ : ℝ) * (2 * Real.sqrt 2) := by gcongr
    rw [← hδ_val]; linarith
  have hdiv : (∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n) / n ≤
      2 * gaussianNormRatio r +
        (2 * ((n : ℝ) ^ 3)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (N.card : ℝ))) / n +
        (4 * Real.sqrt ((n : ℝ) * Real.log (2 * (Qs_ne.card : ℝ)))) / n +
        (2 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (2 * Real.sqrt 2)) / n := by
    refine (div_le_div_of_nonneg_right htotal hn_pos.le).trans_eq ?_; field_simp [hn_pos.ne']
  have herr := stepOne_error_terms_le hn hr hN_ne.card_pos hQs_ne.card_pos
    (by simpa [hδ_val, div_inv_eq_mul] using hN_card)
    (by
      have hflt : (Qs_ne.card : ℝ) ≤ (Qs.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      exact hflt.trans (by simpa [hδ_val, div_inv_eq_mul] using hQ_card))
  linarith

/-- **Step 1 Gaussian upper bound (zero-diagonal GOE)**: the same bound holds for
`zeroDiagGoeMatrix n g`. -/
theorem integral_lowRankMax_zeroDiagGoeMatrix_le :
    ∃ C > 0, ∀ n r : ℕ, 2 ≤ n → 1 ≤ r →
      (∫ g, lowRankMax (zeroDiagGoeMatrix n g) r
          ∂(Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1)) / n ≤
        2 * gaussianNormRatio r + C * r * Real.sqrt (Real.log n / n) := by
  obtain ⟨C, hC, hbound⟩ := integral_lowRankMax_goeMatrix_le
  refine ⟨C, hC, fun n r hn hr ↦ ?_⟩
  rw [← integral_lowRankMax_goeMatrix_eq_zeroDiag hr]; exact hbound n r hn hr

end StepOneUpperBound

/-! ### 2. Non-Vacuity Sanity Witness -/

section Witness

/-- Concrete `n = 2` non-vacuity sanity witness exhibiting symmetric GOE and zero-diagonal GOE
matrices with positive rank-1 maximum, a trace-1 PSD matrix `Q = (1 / 2) • 1`, and joint
realization of the Step 1 upper bound. -/
theorem exists_goeMatrix_witness :
    ∃ (ξ : Matrix.UpperTriIdx 2 → ℝ) (g : PairIdx 2 → ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      (goeMatrix 2 ξ).IsSymm ∧ (zeroDiagGoeMatrix 2 g).IsSymm ∧
      0 < lowRankMax (goeMatrix 2 ξ) 1 ∧ 0 < lowRankMax (zeroDiagGoeMatrix 2 g) 1 ∧
      Q.PosSemidef ∧ Q.trace = 1 ∧
      ∫ v : Fin 2 → ℝ, Real.sqrt (v ⬝ᵥ (Q *ᵥ v))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ gaussianNormRatio 2 := by
  let ξ : Matrix.UpperTriIdx 2 → ℝ := fun _ ↦ 1
  let g : PairIdx 2 → ℝ := fun _ ↦ 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hU : U ∈ Matrix.unitRowMatrices 2 1 := fun _ ↦ by simp [U]
  obtain ⟨hX, hrk⟩ := mem_elliptope_and_rank_le_iff_exists_unitRowMatrices.mpr ⟨U, hU, rfl⟩
  refine ⟨ξ, g, Q, goeMatrix_isSymm 2 ξ, zeroDiagGoeMatrix_isSymm 2 g, ?_, ?_,
    Matrix.PosSemidef.one.smul (by norm_num), by simp [Q, Matrix.trace],
    integral_sqrt_quadForm_le_gaussianNormRatio (by norm_num)
      (Matrix.PosSemidef.one.smul (by norm_num)) (by simp [Q, Matrix.trace])⟩
  · have hval : ∑ i : Fin 2, ∑ j : Fin 2, goeMatrix 2 ξ i j * (U * Uᵀ) i j = 2 + Real.sqrt 2 := by
      simp [ξ, U, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hle := trace_mul_le_lowRankMax (goeMatrix 2 ξ) hX hrk
    rw [hval] at hle; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  · have hval : ∑ i : Fin 2, ∑ j : Fin 2, zeroDiagGoeMatrix 2 g i j * (U * Uᵀ) i j =
        Real.sqrt 2 := by
      simp [g, U, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    have hle := trace_mul_le_lowRankMax (zeroDiagGoeMatrix 2 g) hX hrk
    rw [hval] at hle; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end Witness

end

end MaxCut
