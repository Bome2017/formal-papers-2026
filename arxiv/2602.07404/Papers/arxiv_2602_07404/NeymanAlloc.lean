module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2602_07404.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Modified Neyman Allocation, Linearized KKT Approximation, and Bock Sensitivity

Formalizes Section 4.1 (Lemma 4), the linearized KKT approximation (`eq:solApprox`, Appendix E),
and the Appendix F eigenanalysis and effective-dimension derivative results (`claim:bockMinAlloc`,
`sec:proofBockRisk`, `sec:proof_bockMinAlloc`) for `arXiv:2602.07404v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.«arxiv-2602.07404».gaussianRisk_diffInMeans_eq_trace`: risk of `diffInMeans` as
  `(K : ℝ) * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ`.
* `Papers.«arxiv-2602.07404».neyman_stationarity`,
  `Papers.«arxiv-2602.07404».neymanAlloc_isMinOn`,
  `Papers.«arxiv-2602.07404».neymanAlloc_unique_minimizer`,
  `Papers.«arxiv-2602.07404».neyman_constrained_first_variation_zero`: Lagrangian stationarity,
  global optimality, uniqueness, and zero constrained first variation at `neymanAlloc`.
* `Papers.«arxiv-2602.07404».neymanCovMatrix_pos_topEigenvector`,
  `Papers.«arxiv-2602.07404».neyman_bunchNielsenSorensen`,
  `Papers.«arxiv-2602.07404».neyman_lambdaMax_bounds`,
  `Papers.«arxiv-2602.07404».neyman_eigenvector_ratio_le_two`: Perron–Frobenius simplicity and
  positivity, Bunch–Nielsen–Sørensen formula, eigenvalue bounds, and eigenvector ratio bound.
* `Papers.«arxiv-2602.07404».hasDerivAt_lambdaMax_of_gap`,
  `Papers.«arxiv-2602.07404».hasDerivAt_tildeP_neyman_zero`,
  `Papers.«arxiv-2602.07404».hasDerivAt_tildeP_neyman_succ`,
  `Papers.«arxiv-2602.07404».bockMinAlloc_deriv_gt`,
  `Papers.«arxiv-2602.07404».bockMinAlloc_deriv_ge`,
  `Papers.«arxiv-2602.07404».claim_bockMinAlloc`,
  `Papers.«arxiv-2602.07404».tildeP_neymanCovMatrix_lt_card`: first-order derivatives of `tildeP`
  at `neymanAlloc`, control dominance (`2 ≤ K` strict, `1 ≤ K` non-strict), `claim:bockMinAlloc`,
  and `tildeP (neymanCovMatrix V N) < K` for `2 ≤ K`.
* `Papers.«arxiv-2602.07404».hasDerivAt_trace_trialCovMatrix_zero`,
  `Papers.«arxiv-2602.07404».hasDerivAt_trace_trialCovMatrix_succ`,
  `Papers.«arxiv-2602.07404».traceGradTrialCov`,
  `Papers.«arxiv-2602.07404».traceGradTrialCov_neyman`,
  `Papers.«arxiv-2602.07404».hasDerivAt_traceGradTrialCov_zero`,
  `Papers.«arxiv-2602.07404».hasDerivAt_traceGradTrialCov_succ`,
  `Papers.«arxiv-2602.07404».hasFDerivAt_traceGradTrialCov_neyman`,
  `Papers.«arxiv-2602.07404».solApprox_linearized_kkt`: trace gradient, diagonal Hessian at
  `neymanAlloc`, and linearized KKT approximation (`eq:solApprox`).

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Lemma 4 (`lemma:neymanAlloc`, `revision_v2.tex:370–373, 1272–1296`).
* Approximation (`eq:solApprox`, Appendix E `appendix:solApprox`,
  `revision_v2.tex:404–406, 1298–1348`).
* Appendix F (`sec:proofBockRisk`, `claim:bockMinAlloc`, `sec:proof_bockMinAlloc`,
  `revision_v2.tex:1379–1451`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_07404

open Filter Real
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### 1. Modified Neyman Allocation (Section 4.1 & Lemma 4) -/

section NeymanOptimality

/-- The Gaussian risk of the unbiased difference-in-means estimator equals `Tr(S)`. -/
theorem gaussianRisk_diffInMeans_eq_trace {K : ℕ} {V n : Fin (K + 1) → ℝ}
    (hV0 : 0 ≤ V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ) (hn : ∀ k : Fin (K + 1), 0 < n k)
    (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk (trialCovMatrix V n) id τ =
      (K : ℝ) * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ := by
  rw [gaussianRisk_id (posDef_trialCovMatrix hV0 hVpos hn).posSemidef τ, trace_trialCovMatrix]

/-- First-order Lagrangian stationarity at the modified Neyman allocation (`eq:eqDeriv`). -/
theorem neyman_stationarity {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    (K : ℝ) * V 0 / neymanAlloc V N 0 ^ 2 = neymanScale V N ^ 2 ∧
      ∀ k : Fin K, V k.succ / neymanAlloc V N k.succ ^ 2 = neymanScale V N ^ 2 := by
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hKV0 : 0 ≤ (K : ℝ) * V 0 := mul_nonneg (Nat.cast_nonneg K) (hV 0).le
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [neymanAlloc_zero_eq_div_neymanScale, div_pow, Real.sq_sqrt hKV0]
    field_simp [Nat.cast_ne_zero.mpr hK.ne', (hV 0).ne', hs.ne']
  · rw [neymanAlloc_succ_eq_div_neymanScale, div_pow, Real.sq_sqrt (hV k.succ).le]
    field_simp [(hV k.succ).ne', hs.ne']

private noncomputable def neymanWeight {K : ℕ} (V : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.cons ((K : ℝ) * V 0) (fun k : Fin K ↦ V k.succ)

private lemma trace_trialCovMatrix_sub_neyman_eq_sum_sq {K : ℕ} {V n : Fin (K + 1) → ℝ}
    {N : ℝ} (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hn : n ∈ feasibleAllocSet K N) :
    (trialCovMatrix V n).trace - (trialCovMatrix V (neymanAlloc V N)).trace =
      ∑ i : Fin (K + 1), (neymanScale V N * √(n i) - √(neymanWeight V i / n i)) ^ 2 := by
  rw [mem_feasibleAllocSet_iff] at hn
  rcases hn with ⟨hsum, hpos⟩
  have htrstar : (trialCovMatrix V (neymanAlloc V N)).trace = N * neymanScale V N ^ 2 := by
    rw [← neymanCovMatrix_def]
    exact trace_neymanCovMatrix fun k ↦ (hV k).le
  have hw_nn (i : Fin (K + 1)) : 0 ≤ neymanWeight V i :=
    Fin.cases (mul_nonneg (Nat.cast_nonneg K) (hV 0).le) (fun k ↦ (hV k.succ).le) i
  have hprod (i : Fin (K + 1)) :
      √(n i) * √(neymanWeight V i / n i) = √(neymanWeight V i) := by
    rw [Real.sqrt_div (hw_nn i), mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hpos i)).ne']
  have hterm (i : Fin (K + 1)) :
      (neymanScale V N * √(n i) - √(neymanWeight V i / n i)) ^ 2 =
        neymanScale V N ^ 2 * n i - 2 * neymanScale V N * √(neymanWeight V i) +
          neymanWeight V i / n i := by
    have hsq1 : √(n i) ^ 2 = n i := Real.sq_sqrt (hpos i).le
    have hsq2 : √(neymanWeight V i / n i) ^ 2 = neymanWeight V i / n i :=
      Real.sq_sqrt (div_nonneg (hw_nn i) (hpos i).le)
    calc
      (neymanScale V N * √(n i) - √(neymanWeight V i / n i)) ^ 2
          = neymanScale V N ^ 2 * √(n i) ^ 2 -
              2 * neymanScale V N * (√(n i) * √(neymanWeight V i / n i)) +
              √(neymanWeight V i / n i) ^ 2 := by ring
      _ = neymanScale V N ^ 2 * n i - 2 * neymanScale V N * √(neymanWeight V i) +
            neymanWeight V i / n i := by rw [hsq1, hprod i, hsq2]
  have hsum_sqrt :
      ∑ i : Fin (K + 1), √(neymanWeight V i) = N * neymanScale V N := by
    rw [Fin.sum_univ_succ]
    simp only [neymanWeight, Fin.cons_zero, Fin.cons_succ]
    rw [neymanScale_def, mul_div_cancel₀ _ hN.ne']
  have hsum_w :
      ∑ i : Fin (K + 1), neymanWeight V i / n i = (trialCovMatrix V n).trace := by
    rw [Fin.sum_univ_succ, trace_trialCovMatrix]
    simp only [neymanWeight, Fin.cons_zero, Fin.cons_succ, mul_div_assoc]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, hsum_sqrt, hsum_w, htrstar]
  ring

/-- The modified Neyman allocation minimizes `Tr(trialCovMatrix V n)` on `feasibleAllocSet K N`. -/
theorem neymanAlloc_isMinOn {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    IsMinOn (fun n ↦ (trialCovMatrix V n).trace) (feasibleAllocSet K N) (neymanAlloc V N) := by
  intro n hn
  dsimp only
  have hdiff := trace_trialCovMatrix_sub_neyman_eq_sum_sq hN hV hn
  exact sub_nonneg.mp (hdiff ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The modified Neyman allocation is the unique minimizer of `Tr(trialCovMatrix V n)` on
`feasibleAllocSet K N`. -/
theorem neymanAlloc_unique_minimizer {K : ℕ} {V n : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hn : n ∈ feasibleAllocSet K N)
    (hle : (trialCovMatrix V n).trace ≤ (trialCovMatrix V (neymanAlloc V N)).trace) :
    n = neymanAlloc V N := by
  have hn' := (mem_feasibleAllocSet_iff.mp hn).2
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hsum0 : ∑ i : Fin (K + 1),
      (neymanScale V N * √(n i) - √(neymanWeight V i / n i)) ^ 2 = 0 := by
    have hdiff := trace_trialCovMatrix_sub_neyman_eq_sum_sq hN hV hn
    have hnn : 0 ≤ ∑ i : Fin (K + 1),
        (neymanScale V N * √(n i) - √(neymanWeight V i / n i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hni (i : Fin (K + 1)) : n i = √(neymanWeight V i) / neymanScale V N := by
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hsum0 i (Finset.mem_univ i)
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hw_nn : 0 ≤ neymanWeight V i :=
      Fin.cases (mul_nonneg (Nat.cast_nonneg K) (hV 0).le) (fun k ↦ (hV k.succ).le) i
    have h1 : √(n i) * (neymanScale V N * √(n i)) = neymanScale V N * n i := by
      calc
        √(n i) * (neymanScale V N * √(n i)) = neymanScale V N * (√(n i) * √(n i)) := by ring
        _ = neymanScale V N * n i := by rw [Real.mul_self_sqrt (hn' i).le]
    have h2 : √(n i) * √(neymanWeight V i / n i) = √(neymanWeight V i) := by
      rw [Real.sqrt_div hw_nn, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hn' i)).ne']
    have hmul : neymanScale V N * n i = √(neymanWeight V i) := by
      linarith [congrArg (√(n i) * ·) heq]
    exact (eq_div_iff hs.ne').mpr (by linarith)
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [hni 0, neymanAlloc_zero_eq_div_neymanScale]; simp [neymanWeight]
  · rw [hni k.succ, neymanAlloc_succ_eq_div_neymanScale]; simp [neymanWeight]

/-- Along any zero-sum perturbation `h`, the first variation of `Tr(trialCovMatrix V ·)` at
`neymanAlloc V N` vanishes. -/
theorem neyman_constrained_first_variation_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    {h : Fin (K + 1) → ℝ} (hh : ∑ k : Fin (K + 1), h k = 0) :
    HasDerivAt (fun t : ℝ ↦ (trialCovMatrix V (neymanAlloc V N + t • h)).trace) 0 0 := by
  let nstar := neymanAlloc V N
  have hnstar_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  have hinv_deriv (c : ℝ) (i : Fin (K + 1)) :
      HasDerivAt (fun t ↦ c / (nstar i + t * h i)) (-(c * h i / nstar i ^ 2)) 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ nstar i + t * h i) (h i) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (nstar i)).fun_add ((hasDerivAt_id 0).mul_const (h i))
    have hne : nstar i + (0 : ℝ) * h i ≠ 0 := by simpa using (hnstar_pos i).ne'
    convert (hasDerivAt_const (0 : ℝ) c).fun_div hden hne using 1
    simp only [zero_mul, add_zero, sub_eq_add_neg]; ring
  have h0 := hinv_deriv ((K : ℝ) * V 0) 0
  have hsum : HasDerivAt
      (fun t ↦ ∑ k : Fin K, V k.succ / (nstar k.succ + t * h k.succ))
      (∑ k : Fin K, -(V k.succ * h k.succ / nstar k.succ ^ 2)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hinv_deriv (V k.succ) k.succ
  have htot := h0.fun_add hsum
  obtain ⟨hst0, hstk⟩ := neyman_stationarity hK hN hV
  have hval : -(((K : ℝ) * V 0) * h 0 / nstar 0 ^ 2) +
      ∑ k : Fin K, -(V k.succ * h k.succ / nstar k.succ ^ 2) = 0 := by
    have h0eq : ((K : ℝ) * V 0) * h 0 / nstar 0 ^ 2 = neymanScale V N ^ 2 * h 0 := by
      rw [mul_div_right_comm]; exact congrArg (· * h 0) hst0
    have hkeq (k : Fin K) :
        V k.succ * h k.succ / nstar k.succ ^ 2 = neymanScale V N ^ 2 * h k.succ := by
      rw [mul_div_right_comm]; exact congrArg (· * h k.succ) (hstk k)
    have hh' : h 0 + ∑ k : Fin K, h k.succ = 0 := by rwa [← Fin.sum_univ_succ]
    rw [Finset.sum_neg_distrib, h0eq]
    simp_rw [hkeq]
    rw [← Finset.mul_sum, ← neg_add, ← mul_add, hh', mul_zero, neg_zero]
  rw [hval] at htot
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only [trace_trialCovMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nstar, mul_div_assoc]

end NeymanOptimality

/-! ### 2. Perron–Frobenius Simplicity & Positivity for Positive Hermitian Matrices -/

section PerronFrobenius

private lemma eigRepr_apply {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    hA.eigenvectorBasis.repr (A.toEuclideanLin x) i =
      hA.eigenvalues i * hA.eigenvectorBasis.repr x i := by
  have hs : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [OrthonormalBasis.repr_apply_apply, ← hs (hA.eigenvectorBasis i) x]
  have hmv : A.toEuclideanLin (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    ext j; simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) j
  rw [hmv, real_inner_smul_left, OrthonormalBasis.repr_apply_apply]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin K)) :
    ⟪x, A.toEuclideanLin x⟫ =
      ∑ i : Fin K, hA.eigenvalues i * hA.eigenvectorBasis.repr x i ^ 2 := by
  let b := hA.eigenvectorBasis
  rw [← b.repr.inner_map_map x (A.toEuclideanLin x), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (hA.eigenvectorBasis.repr (A.toEuclideanLin x) i) * (b.repr x i) = _
  rw [eigRepr_apply]; ring

private lemma eigenvector_lambdaMax_of_inner_eq {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) {x : EuclideanSpace ℝ (Fin K)}
    (hx : ⟪x, A.toEuclideanLin x⟫ = A.lambdaMax * ‖x‖ ^ 2) :
    A.toEuclideanLin x = A.lambdaMax • x := by
  let b := hA.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin K, b.repr x i ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  have hdiff0 : ∑ i : Fin K, (A.lambdaMax - hA.eigenvalues i) * b.repr x i ^ 2 = 0 := by
    have h1 := inner_toEuclideanLin_eq_sum_eigenvalues hA x
    rw [hx, hnorm, Finset.mul_sum] at h1
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hterm_nn (i : Fin K) : 0 ≤ (A.lambdaMax - hA.eigenvalues i) * b.repr x i ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hA.le_lambdaMax_eigenvalues i)) (sq_nonneg _)
  have heach : ∀ i : Fin K, b.repr (A.toEuclideanLin x) i = b.repr (A.lambdaMax • x) i := by
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nn j)).mp
      hdiff0 i (Finset.mem_univ i)
    rw [eigRepr_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp hi0 with hlam | hr
    · rw [sub_eq_zero.mp hlam]
    · rw [sq_eq_zero_iff.mp hr, mul_zero, mul_zero]
  exact b.repr.injective (PiLp.ext heach)

private lemma inner_toEuclideanLin_eq_sum_sum {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    ⟪x, A.toEuclideanLin x⟫ = ∑ i : Fin K, ∑ j : Fin K, A i j * (x i * x j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posHermitian_unit_eigenvector_const_sign {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hK : 0 < K) (hA : A.IsHermitian) (hpos : ∀ i j : Fin K, 0 < A i j)
    {v : EuclideanSpace ℝ (Fin K)} (hv1 : ‖v‖ = 1)
    (hveig : A.toEuclideanLin v = A.lambdaMax • v) :
    ∃ s : ℝ, s ∈ ({-1, 1} : Set ℝ) ∧ ∀ i : Fin K, 0 < s * v i := by
  let w : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun i ↦ |v i|
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [w, sq_abs] using (EuclideanSpace.real_norm_sq_eq v).symm.trans (by rw [hv1]; norm_num)
  have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hv_inner : ⟪v, A.toEuclideanLin v⟫ = A.lambdaMax := by
    rw [hveig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
  have hv_le_w : ⟪v, A.toEuclideanLin v⟫ ≤ ⟪w, A.toEuclideanLin w⟫ := by
    rw [inner_toEuclideanLin_eq_sum_sum, inner_toEuclideanLin_eq_sum_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hpos i j).le
    simpa [w, abs_mul] using le_abs_self (v i * v j)
  have hw_le_lam : ⟪w, A.toEuclideanLin w⟫ ≤ A.lambdaMax := by
    simpa [hw_norm] using inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hA w
  have hw_inner : ⟪w, A.toEuclideanLin w⟫ = A.lambdaMax :=
    le_antisymm hw_le_lam (hv_inner ▸ hv_le_w)
  have hweig : A.toEuclideanLin w = A.lambdaMax • w :=
    eigenvector_lambdaMax_of_inner_eq hA (by simpa [hw_norm] using hw_inner)
  have hlam_pos : 0 < A.lambdaMax :=
    lt_of_lt_of_le (hpos ⟨0, hK⟩ ⟨0, hK⟩) (diag_le_lambdaMax hA ⟨0, hK⟩)
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin K, w j₀ ≠ 0 := by
    by_contra! h0; exact hw_ne (PiLp.ext h0)
  have hwj0_pos : 0 < w j₀ := lt_of_le_of_ne (abs_nonneg _) hj₀.symm
  have hw_pos (i : Fin K) : 0 < w i := by
    have hrow : A.lambdaMax * w i = ∑ j : Fin K, A i j * w j := by
      have h := congrFun (congrArg WithLp.ofLp hweig) i
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using h.symm
    have hsum_pos : 0 < ∑ j : Fin K, A i j * w j :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hpos i j).le (abs_nonneg _))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hpos i j₀) hwj0_pos⟩
    exact (mul_pos_iff_of_pos_left hlam_pos).mp (hrow.symm ▸ hsum_pos)
  have hgap0 : ∑ i : Fin K, ∑ j : Fin K, A i j * (|v i| * |v j| - v i * v j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin K, ∑ j : Fin K, A i j * (|v i| * |v j|) = ⟪w, A.toEuclideanLin w⟫ := by
      simpa [w] using (inner_toEuclideanLin_eq_sum_sum A w).symm
    have h2 : ∑ i : Fin K, ∑ j : Fin K, A i j * (v i * v j) = ⟪v, A.toEuclideanLin v⟫ :=
      (inner_toEuclideanLin_eq_sum_sum A v).symm
    linarith
  have hterm_nn (i j : Fin K) : 0 ≤ A i j * (|v i| * |v j| - v i * v j) :=
    mul_nonneg (hpos i j).le (sub_nonneg.mpr (by simpa [abs_mul] using le_abs_self (v i * v j)))
  have hprod_pos (i j : Fin K) : 0 < v i * v j := by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j').mp hgap0 i (Finset.mem_univ i)
    have hj0' := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn i j').mp
      hi0 j (Finset.mem_univ j)
    have heq : |v i| * |v j| = v i * v j := by
      linarith [(mul_eq_zero.mp hj0').resolve_left (hpos i j).ne']
    rw [← heq]
    exact mul_pos (hw_pos i) (hw_pos j)
  let i₀ : Fin K := ⟨0, hK⟩
  let s : ℝ := if 0 < v i₀ then 1 else -1
  have hs_mem : s ∈ ({-1, 1} : Set ℝ) := by by_cases h : 0 < v i₀ <;> simp [s, h]
  have hs_sq : s * s = 1 := by by_cases h : 0 < v i₀ <;> simp [s, h]
  have hs0_pos : 0 < s * v i₀ := by
    by_cases h : 0 < v i₀
    · simp [s, h]
    · have hlt : v i₀ < 0 := lt_of_le_of_ne (not_lt.mp h) (abs_pos.mp (hw_pos i₀))
      simp [s, h]; linarith
  refine ⟨s, hs_mem, fun j ↦ ?_⟩
  have hmul_pos : 0 < (s * v i₀) * (s * v j) := by
    have h : (s * v i₀) * (s * v j) = (s * s) * (v i₀ * v j) := by ring
    rw [h, hs_sq, one_mul]; exact hprod_pos i₀ j
  exact (mul_pos_iff_of_pos_left hs0_pos).mp hmul_pos

private lemma posHermitian_orth_eigenvector_eq_zero {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hK : 0 < K) (hA : A.IsHermitian) (hpos : ∀ i j : Fin K, 0 < A i j)
    {ν u : EuclideanSpace ℝ (Fin K)} (hν_pos : ∀ i : Fin K, 0 < ν i)
    (hueig : A.toEuclideanLin u = A.lambdaMax • u) (horth : ⟪ν, u⟫ = 0) : u = 0 := by
  by_contra hu
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u' : EuclideanSpace ℝ (Fin K) := ‖u‖⁻¹ • u
  have hu'1 : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hnu_pos.ne']
  have hu'eig : A.toEuclideanLin u' = A.lambdaMax • u' := by
    simp only [u', map_smul, hueig]; rw [smul_comm]
  obtain ⟨s, _, hs_pos⟩ := posHermitian_unit_eigenvector_const_sign hK hA hpos hu'1 hu'eig
  have hinner_pos : 0 < ⟪ν, s • u'⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, hK⟩, Finset.mem_univ _, ?_⟩
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hs_pos _).le (hν_pos _).le
    · simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (hs_pos _) (hν_pos _)
  have hinner_zero : ⟪ν, s • u'⟫ = 0 := by
    simp only [u', real_inner_smul_right, horth, mul_zero]
  linarith

private lemma posHermitian_pos_topEigenvector {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hK : 0 < K) (hA : A.IsHermitian) (hpos : ∀ i j : Fin K, 0 < A i j) :
    ∃! ν : EuclideanSpace ℝ (Fin K), ‖ν‖ = 1 ∧ (∀ i : Fin K, 0 < ν i) ∧
      A.toEuclideanLin ν = A.lambdaMax • ν := by
  obtain ⟨v, hv1, hveig⟩ := exists_unit_eigenvector_lambdaMax hA hK
  obtain ⟨s, hs_mem, hs_pos⟩ := posHermitian_unit_eigenvector_const_sign hK hA hpos hv1 hveig
  have hs_abs : |s| = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
  let ν : EuclideanSpace ℝ (Fin K) := s • v
  have hν1 : ‖ν‖ = 1 := by simp [ν, norm_smul, hs_abs, hv1]
  have hνpos : ∀ i : Fin K, 0 < ν i := hs_pos
  have hνeig : A.toEuclideanLin ν = A.lambdaMax • ν := by
    simp only [ν, map_smul, hveig]; rw [smul_comm]
  refine ⟨ν, ⟨hν1, hνpos, hνeig⟩, ?_⟩
  rintro u ⟨hu1, hupos, hueig⟩
  let u₀ : EuclideanSpace ℝ (Fin K) := u - ⟪ν, u⟫ • ν
  have hu₀eig : A.toEuclideanLin u₀ = A.lambdaMax • u₀ := by
    simp only [u₀, map_sub, map_smul, hueig, hνeig, smul_sub]; rw [smul_comm]
  have hu₀orth : ⟪ν, u₀⟫ = 0 := by
    simp [u₀, inner_sub_right, real_inner_smul_right, hν1]
  have hu_smul : u = ⟪ν, u⟫ • ν :=
    sub_eq_zero.mp (posHermitian_orth_eigenvector_eq_zero hK hA hpos hνpos hu₀eig hu₀orth)
  have hinner_pos : 0 < ⟪ν, u⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_pos' (fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonneg (hupos i).le (hνpos i).le) ⟨⟨0, hK⟩, Finset.mem_univ _, by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_pos (hupos _) (hνpos _)⟩
  have hnorm_eq : |⟪ν, u⟫| = 1 := by
    simpa [hu1, hν1, norm_smul] using (congrArg norm hu_smul).symm
  have hinner_one : ⟪ν, u⟫ = 1 := by rwa [abs_of_pos hinner_pos] at hnorm_eq
  rw [hu_smul, hinner_one, one_smul]

private lemma posHermitian_spectral_gap {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hK : 0 < K) (hA : A.IsHermitian) (hpos : ∀ i j : Fin K, 0 < A i j)
    {ν : EuclideanSpace ℝ (Fin K)} (hν1 : ‖ν‖ = 1) (hνpos : ∀ i : Fin K, 0 < ν i)
    (hνeig : A.toEuclideanLin ν = A.lambdaMax • ν) :
    ∃ δ > 0, ∀ u : EuclideanSpace ℝ (Fin K), ⟪ν, u⟫ = 0 →
      ⟪u, A.toEuclideanLin u⟫ ≤ (A.lambdaMax - δ) * ‖u‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  let i₀ : Fin K :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin K))) ⟨0, by simpa using hK⟩
  have hi₀_eigval : hA.eigenvalues i₀ = A.lambdaMax := by
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    rw [hA.lambdaMax_eq_eigenvalues₀, Matrix.IsHermitian.eigenvalues]; simp [i₀]
  have hi₀_eig : A.toEuclideanLin (b i₀) = A.lambdaMax • b i₀ := by
    ext j
    simpa [Matrix.toLpLin_apply, hi₀_eigval] using congrFun (hA.mulVec_eigenvectorBasis i₀) j
  have hi₀_smul : b i₀ = ⟪ν, b i₀⟫ • ν := by
    let w := b i₀ - ⟪ν, b i₀⟫ • ν
    have hweig : A.toEuclideanLin w = A.lambdaMax • w := by
      simp only [w, map_sub, map_smul, hi₀_eig, hνeig, smul_sub]; rw [smul_comm]
    have hworth : ⟪ν, w⟫ = 0 := by
      simp [w, inner_sub_right, real_inner_smul_right, hν1]
    exact sub_eq_zero.mp (posHermitian_orth_eigenvector_eq_zero hK hA hpos hνpos hweig hworth)
  have hc_ne : ⟪ν, b i₀⟫ ≠ 0 := by
    intro h0
    have hbi0 : b i₀ = 0 := by simpa [h0] using hi₀_smul
    have hnorm := b.orthonormal.1 i₀
    simp [hbi0] at hnorm
  have hlt (i : Fin K) (hi : i ≠ i₀) : hA.eigenvalues i < A.lambdaMax := by
    refine lt_of_le_of_ne (hA.le_lambdaMax_eigenvalues i) fun heq ↦ ?_
    have hbi_eig : A.toEuclideanLin (b i) = A.lambdaMax • b i := by
      ext j
      simpa [Matrix.toLpLin_apply, heq] using congrFun (hA.mulVec_eigenvectorBasis i) j
    have horth_bi0 : ⟪b i₀, b i⟫ = 0 := b.orthonormal.2 hi.symm
    have horth_nu : ⟪ν, b i⟫ = 0 := by
      have hmul : ⟪ν, b i₀⟫ * ⟪ν, b i⟫ = 0 := by
        simpa [real_inner_smul_left] using (congrArg (⟪·, b i⟫) hi₀_smul).symm.trans horth_bi0
      exact (mul_eq_zero.mp hmul).resolve_left hc_ne
    have hbi0 : b i = 0 := posHermitian_orth_eigenvector_eq_zero hK hA hpos hνpos hbi_eig horth_nu
    have hnorm := b.orthonormal.1 i
    simp [hbi0] at hnorm
  let s : Finset (Fin K) := Finset.univ.erase i₀
  obtain ⟨δ, hδ_pos, hδ_le⟩ :
      ∃ δ > 0, ∀ i : Fin K, i ≠ i₀ → hA.eigenvalues i ≤ A.lambdaMax - δ := by
    by_cases hs : s.Nonempty
    · refine ⟨s.inf' hs (fun i ↦ A.lambdaMax - hA.eigenvalues i), ?_, fun i hi ↦ ?_⟩
      · exact (Finset.lt_inf'_iff hs).mpr fun i hi ↦
          sub_pos.mpr (hlt i (Finset.ne_of_mem_erase hi))
      · have hle := Finset.inf'_le (fun i ↦ A.lambdaMax - hA.eigenvalues i)
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        linarith
    · exact ⟨1, zero_lt_one, fun i hi ↦
        False.elim (hs ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)⟩
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  have hrepr0 : b.repr u i₀ = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hi₀_smul, real_inner_smul_left, hu, mul_zero]
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin K, b.repr u i ^ 2 := by
    rw [← b.repr.norm_map u, EuclideanSpace.real_norm_sq_eq]
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hA u, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    change hA.eigenvalues i₀ * b.repr u i₀ ^ 2 ≤ (A.lambdaMax - δ) * b.repr u i₀ ^ 2
    rw [hrepr0]; simp
  · exact mul_le_mul_of_nonneg_right (hδ_le i hi) (sq_nonneg _)

end PerronFrobenius

/-! ### 3. Appendix F: Top Eigenvector of `neymanCovMatrix` and Derivatives of `tildeP` -/

section BockNeymanSensitivity

private lemma isHermitian_neymanCovMatrix {K : ℕ} (V : Fin (K + 1) → ℝ) (N : ℝ) :
    (neymanCovMatrix V N).IsHermitian := by
  rw [neymanCovMatrix_def]
  exact isHermitian_trialCovMatrix V (neymanAlloc V N)

private lemma neymanCovMatrix_entry_pos {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) (i j : Fin K) :
    0 < neymanCovMatrix V N i j := by
  rw [neymanCovMatrix_eq hK hN hV]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  have hs := neymanScale_pos hK hN hV
  have h0 : 0 < √(V 0 / (K : ℝ)) := Real.sqrt_pos.mpr (div_pos (hV 0) (Nat.cast_pos.mpr hK))
  have hd : 0 ≤ (if i = j then √(V i.succ) else 0) := by
    split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
  exact mul_pos hs (add_pos_of_nonneg_of_pos hd h0)

/-- `neymanCovMatrix V N` has a unique strictly positive unit eigenvector for `lambdaMax`. -/
theorem neymanCovMatrix_pos_topEigenvector {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    ∃! ν : EuclideanSpace ℝ (Fin K), ‖ν‖ = 1 ∧ (∀ k : Fin K, 0 < ν k) ∧
      (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν :=
  posHermitian_pos_topEigenvector hK (isHermitian_neymanCovMatrix V N)
    (neymanCovMatrix_entry_pos hK hN hV)

/-- Bunch–Nielsen–Sørensen formula for the strictly positive top eigenvector `ν` of
`neymanCovMatrix V N`. -/
theorem neyman_bunchNielsenSorensen {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    {ν : EuclideanSpace ℝ (Fin K)} (hν_pos : ∀ k : Fin K, 0 < ν k)
    (hν_eig : (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν) :
    let μ := (neymanCovMatrix V N).lambdaMax / neymanScale V N
    (∀ k : Fin K, √(V k.succ) < μ) ∧
      ∀ k : Fin K, ν k = (√(V 0 / (K : ℝ)) * ∑ j : Fin K, ν j) / (μ - √(V k.succ)) := by
  intro μ
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hsum_pos : 0 < ∑ j : Fin K, ν j :=
    Finset.sum_pos' (fun j _ ↦ (hν_pos j).le) ⟨⟨0, hK⟩, Finset.mem_univ _, hν_pos _⟩
  have hnum_pos : 0 < √(V 0 / (K : ℝ)) * ∑ j : Fin K, ν j :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (hV 0) (Nat.cast_pos.mpr hK))) hsum_pos
  have heq (k : Fin K) : (μ - √(V k.succ)) * ν k = √(V 0 / (K : ℝ)) * ∑ j : Fin K, ν j := by
    have hk := congrFun (congrArg WithLp.ofLp hν_eig) k
    conv_lhs at hk => rw [Matrix.toLpLin_apply, neymanCovMatrix_eq hK hN hV]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, PiLp.smul_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul] at hk
    rw [Matrix.mulVec_diagonal] at hk
    have hones : ((Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))) *ᵥ ν.ofLp) k = ∑ j : Fin K, ν j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hones] at hk
    have hmul : neymanScale V N * (√(V k.succ) * ν k + √(V 0 / (K : ℝ)) * ∑ j : Fin K, ν j) =
        neymanScale V N * (μ * ν k) := by
      calc
        neymanScale V N * (√(V k.succ) * ν k + √(V 0 / (K : ℝ)) * ∑ j : Fin K, ν j)
            = (neymanCovMatrix V N).lambdaMax * ν k := hk
        _ = neymanScale V N * (μ * ν k) := by
              dsimp [μ]; rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']
    have hcancel := mul_left_cancel₀ hs.ne' hmul
    linarith
  have hlt : ∀ k : Fin K, √(V k.succ) < μ := by
    intro k
    have hpos : 0 < (μ - √(V k.succ)) * ν k := by rw [heq k]; exact hnum_pos
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (hν_pos k)).mp hpos)
  refine ⟨hlt, fun k ↦ ?_⟩
  exact (eq_div_iff (sub_pos.mpr (hlt k)).ne').mpr (by rw [mul_comm]; exact heq k)

/-- Appendix F eigenvalue bounds (`revision_v2.tex:1435–1439`) scaled by `neymanScale V N`. -/
theorem neyman_lambdaMax_bounds {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    neymanScale V N * (√((K : ℝ) * V 0) + (∑ k : Fin K, √(V k.succ)) / (K : ℝ)) ≤
        (neymanCovMatrix V N).lambdaMax ∧
      (neymanCovMatrix V N).lambdaMax ≤
        neymanScale V N * (√((K : ℝ) * V 0) +
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
            (fun k : Fin K ↦ √(V k.succ))) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hKsqrt : (K : ℝ) * √(V 0 / (K : ℝ)) = √((K : ℝ) * V 0) := by
    rw [Real.sqrt_div (hV 0).le, Real.sqrt_mul hKpos.le]
    field_simp [(Real.sqrt_pos.mpr hKpos).ne']; rw [Real.sq_sqrt hKpos.le]; ring
  have hquad (x : EuclideanSpace ℝ (Fin K)) :
      ⟪x, (neymanCovMatrix V N).toEuclideanLin x⟫ =
        neymanScale V N * (∑ k : Fin K, √(V k.succ) * x k ^ 2 +
          √(V 0 / (K : ℝ)) * (∑ k : Fin K, x k) ^ 2) := by
    rw [inner_toEuclideanLin_eq_sum_sum, neymanCovMatrix_eq hK hN hV]
    have hsplit (i : Fin K) :
        ∑ j : Fin K, ((neymanScale V N • (Matrix.diagonal (fun k : Fin K ↦ √(V k.succ)) +
          √(V 0 / (K : ℝ)) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)))) i j * (x i * x j)) =
          neymanScale V N * (√(V i.succ) * x i ^ 2 +
            √(V 0 / (K : ℝ)) * x i * ∑ j : Fin K, x j) := by
      have hterm (j : Fin K) :
          (neymanScale V N • (Matrix.diagonal (fun k : Fin K ↦ √(V k.succ)) +
            √(V 0 / (K : ℝ)) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)))) i j * (x i * x j) =
            neymanScale V N * ((if i = j then √(V i.succ) * x i ^ 2 else 0) +
              √(V 0 / (K : ℝ)) * x i * x j) := by
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
          smul_eq_mul, mul_one]
        split_ifs with hij
        · subst hij; ring
        · ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [← Finset.mul_sum]
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sq]
    ring
  refine ⟨?_, ?_⟩
  · let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun _ : Fin K ↦ 1 / √(K : ℝ)
    have hu_norm : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [u, one_div, inv_pow, Real.sq_sqrt hKpos.le, hKpos.ne']
    have hray := inner_toEuclideanLin_le_lambdaMax_mul_norm_sq (isHermitian_neymanCovMatrix V N) u
    rw [hu_norm, mul_one, hquad u] at hray
    have h1 : ∑ k : Fin K, √(V k.succ) * u k ^ 2 = (∑ k : Fin K, √(V k.succ)) / (K : ℝ) := by
      have hu_sq (k : Fin K) : u k ^ 2 = (K : ℝ)⁻¹ := by
        change (1 / √(K : ℝ)) ^ 2 = (K : ℝ)⁻¹
        rw [one_div, inv_pow, Real.sq_sqrt hKpos.le]
      simp_rw [hu_sq, ← Finset.sum_mul, div_eq_mul_inv]
    have h2 : √(V 0 / (K : ℝ)) * (∑ k : Fin K, u k) ^ 2 = √((K : ℝ) * V 0) := by
      have hsum : ∑ _k : Fin K, u _k = √(K : ℝ) := by
        change ∑ _k : Fin K, 1 / √(K : ℝ) = √(K : ℝ)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
        rw [← div_eq_mul_inv, div_sqrt]
      rw [hsum, Real.sq_sqrt hKpos.le, mul_comm, hKsqrt]
    rw [h1, h2] at hray
    linarith
  · let hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
    let M : ℝ := Finset.univ.sup' hne fun k : Fin K ↦ √(V k.succ)
    refine lambdaMax_le_of_forall_inner_le (isHermitian_neymanCovMatrix V N) hK fun x ↦ ?_
    rw [hquad x, EuclideanSpace.real_norm_sq_eq]
    have h1 : ∑ k : Fin K, √(V k.succ) * x k ^ 2 ≤ M * ∑ k : Fin K, x k ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j : Fin K ↦ √(V j.succ))
          (Finset.mem_univ k)) (sq_nonneg _)
    have h2 : (∑ k : Fin K, x k) ^ 2 ≤ (K : ℝ) * ∑ k : Fin K, x k ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin K ↦ (1 : ℝ)) (fun k ↦ x k)
    have h3 : √(V 0 / (K : ℝ)) * (∑ k : Fin K, x k) ^ 2 ≤
        √((K : ℝ) * V 0) * ∑ k : Fin K, x k ^ 2 := by
      calc
        √(V 0 / (K : ℝ)) * (∑ k : Fin K, x k) ^ 2
            ≤ √(V 0 / (K : ℝ)) * ((K : ℝ) * ∑ k : Fin K, x k ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = ((K : ℝ) * √(V 0 / (K : ℝ))) * ∑ k : Fin K, x k ^ 2 := by ring
        _ = √((K : ℝ) * V 0) * ∑ k : Fin K, x k ^ 2 := by rw [hKsqrt]
    have hsum : ∑ k : Fin K, √(V k.succ) * x k ^ 2 + √(V 0 / (K : ℝ)) * (∑ k : Fin K, x k) ^ 2 ≤
        (√((K : ℝ) * V 0) + M) * ∑ k : Fin K, x k ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hs.le
    linarith

/-- Under the heteroscedasticity bound `hcond`, entries of `ν` vary by at most a factor of `2`. -/
theorem neyman_eigenvector_ratio_le_two {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond : ∀ j k : Fin K, √(V j.succ) - √(V k.succ) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0))
    {ν : EuclideanSpace ℝ (Fin K)} (hν_pos : ∀ k : Fin K, 0 < ν k)
    (hν_eig : (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν) :
    ∀ j k : Fin K, ν j ≤ 2 * ν k := by
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨hlt, hformula⟩ := neyman_bunchNielsenSorensen hK hN hV hν_pos hν_eig
  let μ := (neymanCovMatrix V N).lambdaMax / neymanScale V N
  have hμ_lb : √((K : ℝ) * V 0) + (∑ l : Fin K, √(V l.succ)) / (K : ℝ) ≤ μ :=
    (le_div_iff₀ hs).mpr (by simpa [mul_comm] using (neyman_lambdaMax_bounds hK hN hV).1)
  have hsum_pos : 0 < ∑ l : Fin K, ν l :=
    Finset.sum_pos' (fun l _ ↦ (hν_pos l).le) ⟨⟨0, hK⟩, Finset.mem_univ _, hν_pos _⟩
  have hC_pos : 0 < √(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (hV 0) hKpos)) hsum_pos
  intro j k
  have havg : √(V j.succ) - (1 / 2 : ℝ) * √((K : ℝ) * V 0) ≤
      (∑ l : Fin K, √(V l.succ)) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have hle : ∑ _l : Fin K, (√(V j.succ) - (1 / 2 : ℝ) * √((K : ℝ) * V 0)) ≤
        ∑ l : Fin K, √(V l.succ) :=
      Finset.sum_le_sum fun l _ ↦ by linarith [hcond j l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hgap_j : (1 / 2 : ℝ) * √((K : ℝ) * V 0) ≤ μ - √(V j.succ) := by linarith
  have hratio_den : μ - √(V k.succ) ≤ 2 * (μ - √(V j.succ)) := by linarith [hcond j k]
  rw [hformula j, hformula k]
  have hj_pos : 0 < μ - √(V j.succ) := sub_pos.mpr (hlt j)
  have hk_pos : 0 < μ - √(V k.succ) := sub_pos.mpr (hlt k)
  calc
    (√(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l) / (μ - √(V j.succ))
        = (2 * (√(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l)) / (2 * (μ - √(V j.succ))) := by
          field_simp [hj_pos.ne']
    _ ≤ (2 * (√(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l)) / (μ - √(V k.succ)) :=
          div_le_div_of_nonneg_left (by linarith) hk_pos hratio_den
    _ = 2 * ((√(V 0 / (K : ℝ)) * ∑ l : Fin K, ν l) / (μ - √(V k.succ))) := by ring

open scoped Matrix.Norms.L2Operator in
/-- First-order Hellmann–Feynman derivative of `lambdaMax` at a simple Hermitian top eigenvalue. -/
theorem hasDerivAt_lambdaMax_of_gap {K : ℕ} (hK : 0 < K)
    {S : ℝ → Matrix (Fin K) (Fin K) ℝ} {B : Matrix (Fin K) (Fin K) ℝ} {t₀ : ℝ}
    {ν : EuclideanSpace ℝ (Fin K)} {δ : ℝ}
    (hS_herm : ∀ᶠ t in 𝓝 t₀, (S t).IsHermitian)
    (hS_deriv : HasDerivAt S B t₀)
    (hν_norm : ‖ν‖ = 1)
    (hν_eig : (S t₀).toEuclideanLin ν = (S t₀).lambdaMax • ν)
    (hδ_pos : 0 < δ)
    (hδ : ∀ u : EuclideanSpace ℝ (Fin K), ⟪ν, u⟫ = 0 →
      ⟪u, (S t₀).toEuclideanLin u⟫ ≤ ((S t₀).lambdaMax - δ) * ‖u‖ ^ 2) :
    HasDerivAt (fun t ↦ (S t).lambdaMax) ⟪ν, B.toEuclideanLin ν⟫ t₀ := by
  let A := S t₀
  have hA : A.IsHermitian := hS_herm.self_of_nhds
  have hL_bound (M : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) :
      ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact (Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ) M).le_opNorm x |>.trans
      (by rw [Matrix.cstar_norm_def])
  let φLin : Matrix (Fin K) (Fin K) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ⟪ν, M.toEuclideanLin ν⟫
      map_add' := fun M₁ M₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r M ↦ by simp [map_smul, real_inner_smul_right] }
  let φ : Matrix (Fin K) (Fin K) ℝ →L[ℝ] ℝ :=
    φLin.mkContinuous 1 fun M ↦ by
      have h1 : |⟪ν, M.toEuclideanLin ν⟫| ≤ ‖ν‖ * ‖M.toEuclideanLin ν‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖M.toEuclideanLin ν‖ ≤ ‖M‖ * ‖ν‖ := hL_bound M ν
      calc
        ‖φLin M‖ = |⟪ν, M.toEuclideanLin ν⟫| := Real.norm_eq_abs _
        _ ≤ ‖ν‖ * (‖M‖ * ‖ν‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg ν))
        _ = 1 * ‖M‖ := by rw [hν_norm]; ring
  let g : ℝ → ℝ := fun t ↦ ⟪ν, (S t).toEuclideanLin ν⟫
  let r : ℝ → ℝ := fun t ↦ (S t).lambdaMax - g t
  have hg_deriv : HasDerivAt g ⟪ν, B.toEuclideanLin ν⟫ t₀ :=
    φ.hasFDerivAt.comp_hasDerivAt t₀ hS_deriv
  have hg0 : g t₀ = A.lambdaMax := by
    simp only [g, A, hν_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]; ring
  have hr0 : r t₀ = 0 := by simp [r, A, hg0]
  let C₂ : ℝ := 2 / δ
  have hbound : ∀ᶠ t in 𝓝 t₀, 0 ≤ r t ∧ r t ≤ C₂ * ‖S t - A‖ ^ 2 := by
    filter_upwards [hS_herm] with t hSt
    have hr_nn : 0 ≤ r t := by
      have hray := inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hSt ν
      simpa [r, g, hν_norm] using sub_nonneg.mpr hray
    refine ⟨hr_nn, ?_⟩
    obtain ⟨w₀, hw₀1, hw₀eig⟩ := exists_unit_eigenvector_lambdaMax hSt hK
    let w : EuclideanSpace ℝ (Fin K) := if 0 ≤ ⟪ν, w₀⟫ then w₀ else -w₀
    have hw1 : ‖w‖ = 1 := by by_cases h : 0 ≤ ⟪ν, w₀⟫ <;> simp [w, h, hw₀1]
    have hweig : (S t).toEuclideanLin w = (S t).lambdaMax • w := by
      by_cases h : 0 ≤ ⟪ν, w₀⟫ <;> simp [w, h, hw₀eig]
    have hc_nn : 0 ≤ ⟪ν, w⟫ := by
      by_cases h : 0 ≤ ⟪ν, w₀⟫
      · simp [w, h]
      · have hlt : ⟪ν, w₀⟫ < 0 := lt_of_not_ge h
        simp only [w, h, ↓reduceIte, inner_neg_right]; linarith
    let c : ℝ := ⟪ν, w⟫
    let u : EuclideanSpace ℝ (Fin K) := w - c • ν
    have hu_orth : ⟪ν, u⟫ = 0 := by
      simp [u, c, inner_sub_right, real_inner_smul_right, hν_norm]
    have hpyth : c ^ 2 + ‖u‖ ^ 2 = 1 := by
      have hw_split : w = c • ν + u := by simp [u]
      have horth' : ⟪c • ν, u⟫ = 0 := by simp [real_inner_smul_left, hu_orth]
      have hsq := norm_add_sq_real (c • ν) u
      rw [← hw_split, hw1, horth', norm_smul, Real.norm_eq_abs, hν_norm] at hsq
      nlinarith [sq_abs c]
    have hwnu_sq : ‖w - ν‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
      have hsplit : w - ν = (c - 1) • ν + u := by
        simp only [u]; rw [sub_smul, one_smul]; abel
      have horth' : ⟪(c - 1) • ν, u⟫ = 0 := by simp [real_inner_smul_left, hu_orth]
      have hsq := norm_add_sq_real ((c - 1) • ν) u
      rw [← hsplit, horth', norm_smul, Real.norm_eq_abs, hν_norm] at hsq
      nlinarith [sq_abs (c - 1)]
    have hwAw : ⟪w, A.toEuclideanLin w⟫ ≤ A.lambdaMax - δ * ‖u‖ ^ 2 := by
      have hsymA : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      have h1 : ⟪ν, A.toEuclideanLin u⟫ = 0 := by
        rw [← hsymA ν u, hν_eig, real_inner_smul_left, hu_orth, mul_zero]
      have h2 : ⟪u, A.toEuclideanLin ν⟫ = 0 := by
        rw [hν_eig, real_inner_smul_right, real_inner_comm, hu_orth, mul_zero]
      have hw_split : w = c • ν + u := by simp [u]
      have hexp : ⟪w, A.toEuclideanLin w⟫ = c ^ 2 * A.lambdaMax + ⟪u, A.toEuclideanLin u⟫ := by
        calc
          ⟪w, A.toEuclideanLin w⟫
              = ⟪c • ν + u, c • A.toEuclideanLin ν + A.toEuclideanLin u⟫ := by
                rw [hw_split, map_add, map_smul]
          _ = c * (c * ⟪ν, A.toEuclideanLin ν⟫) + c * ⟪ν, A.toEuclideanLin u⟫ +
                c * ⟪u, A.toEuclideanLin ν⟫ + ⟪u, A.toEuclideanLin u⟫ := by
                simp only [inner_add_left, inner_add_right, real_inner_smul_left,
                  real_inner_smul_right]; ring
          _ = c ^ 2 * A.lambdaMax + ⟪u, A.toEuclideanLin u⟫ := by
                rw [h1, h2, hν_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]
                ring
      have hgap_u : ⟪u, A.toEuclideanLin u⟫ ≤ (A.lambdaMax - δ) * ‖u‖ ^ 2 := hδ u hu_orth
      have hc2 : c ^ 2 = 1 - ‖u‖ ^ 2 := by linarith [hpyth]
      rw [hc2] at hexp
      linarith
    let E : Matrix (Fin K) (Fin K) ℝ := S t - A
    have hE : E.IsHermitian := hSt.sub hA
    have hsymE : E.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hE
    have hSt_sub : S t = A + E := by simp [E]
    have hr_upper : r t + δ * ‖u‖ ^ 2 ≤ ⟪w, E.toEuclideanLin w⟫ - ⟪ν, E.toEuclideanLin ν⟫ := by
      have hlamt : (S t).lambdaMax = ⟪w, (S t).toEuclideanLin w⟫ := by
        rw [hweig, real_inner_smul_right, real_inner_self_eq_norm_sq, hw1]; ring
      have hS_w : ⟪w, (S t).toEuclideanLin w⟫ =
          ⟪w, A.toEuclideanLin w⟫ + ⟪w, E.toEuclideanLin w⟫ := by
        rw [hSt_sub, map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right]
      have hS_nu : ⟪ν, (S t).toEuclideanLin ν⟫ =
          A.lambdaMax + ⟪ν, E.toEuclideanLin ν⟫ := by
        rw [hSt_sub, map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
          hν_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]; ring
      dsimp [r, g]; linarith
    have hdiffE : ⟪w, E.toEuclideanLin w⟫ - ⟪ν, E.toEuclideanLin ν⟫ =
        ⟪w - ν, E.toEuclideanLin (w + ν)⟫ := by
      have hcross : ⟪w, E.toEuclideanLin ν⟫ = ⟪ν, E.toEuclideanLin w⟫ := by
        rw [← hsymE w ν, real_inner_comm]
      simp only [inner_sub_left, map_add, inner_add_right]
      linarith
    have hcs : ⟪w - ν, E.toEuclideanLin (w + ν)⟫ ≤ ‖w - ν‖ * (2 * ‖E‖) := by
      have h1 := real_inner_le_norm (w - ν) (E.toEuclideanLin (w + ν))
      have h2 : ‖w + ν‖ ≤ 2 := (norm_add_le w ν).trans (by rw [hw1, hν_norm]; norm_num)
      have h3 : ‖E.toEuclideanLin (w + ν)‖ ≤ 2 * ‖E‖ := by
        calc
          ‖E.toEuclideanLin (w + ν)‖ ≤ ‖E‖ * ‖w + ν‖ := hL_bound E (w + ν)
          _ ≤ ‖E‖ * 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg E)
          _ = 2 * ‖E‖ := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg (w - ν)))
    let M : ℝ := 2 * ‖E‖
    have hamgm : 2 * δ * (‖w - ν‖ * M) ≤ δ ^ 2 * ‖w - ν‖ ^ 2 + M ^ 2 := by
      nlinarith [sq_nonneg (δ * ‖w - ν‖ - M)]
    have hamgm2 : 2 * δ * (‖w - ν‖ * M) ≤ 2 * δ ^ 2 * ‖u‖ ^ 2 + M ^ 2 := by
      have hsq : δ ^ 2 * ‖w - ν‖ ^ 2 ≤ δ ^ 2 * (2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hwnu_sq (sq_nonneg δ)
      linarith
    have hr_mul : 2 * δ * r t ≤ M ^ 2 := by nlinarith
    have hC2 : C₂ * ‖E‖ ^ 2 = M ^ 2 / (2 * δ) := by
      dsimp [C₂, M]; field_simp [hδ_pos.ne']
    rw [hC2]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hslope_S : Tendsto (slope S t₀) (𝓝[≠] t₀) (𝓝 B) := hS_deriv.tendsto_slope
  have hsub_t0 : Tendsto (fun t ↦ S t - A) (𝓝[≠] t₀) (𝓝 0) := by
    have hcont := hS_deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
    simpa [A] using hcont.sub (tendsto_const_nhds (x := A))
  have hupper_tend :
      Tendsto (fun t ↦ C₂ * ‖slope S t₀ t‖ * ‖S t - A‖) (𝓝[≠] t₀) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := C₂)).mul hslope_S.norm).mul hsub_t0.norm
    simpa [mul_assoc] using h
  have hbound_ne : ∀ᶠ t in 𝓝[≠] t₀,
      0 ≤ ‖slope r t₀ t‖ ∧ ‖slope r t₀ t‖ ≤ C₂ * ‖slope S t₀ t‖ * ‖S t - A‖ := by
    filter_upwards [hbound.filter_mono nhdsWithin_le_nhds] with t ⟨hr_nn, hr_le⟩
    refine ⟨norm_nonneg _, ?_⟩
    have hnorm_r : ‖slope r t₀ t‖ = |t - t₀|⁻¹ * r t := by
      rw [slope_def_module, norm_smul, hr0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg hr_nn]
    have hnorm_S : ‖slope S t₀ t‖ = |t - t₀|⁻¹ * ‖S t - A‖ := by
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [hnorm_r, hnorm_S]
    calc
      |t - t₀|⁻¹ * r t ≤ |t - t₀|⁻¹ * (C₂ * ‖S t - A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr (abs_nonneg _))
      _ = C₂ * (|t - t₀|⁻¹ * ‖S t - A‖) * ‖S t - A‖ := by ring
  have hr_norm_tend : Tendsto (fun t ↦ ‖slope r t₀ t‖) (𝓝[≠] t₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (hbound_ne.mono fun _ h ↦ h.1) (hbound_ne.mono fun _ h ↦ h.2)
  have hr_deriv : HasDerivAt r 0 t₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr hr_norm_tend)
  have hsum := hg_deriv.fun_add hr_deriv
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp [r, g]

private lemma inner_ones_toEuclideanLin {K : ℕ} (ν : EuclideanSpace ℝ (Fin K)) :
    ⟪ν, (Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))).toEuclideanLin ν⟫ = (∑ j : Fin K, ν j) ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum_sum]
  simp only [Matrix.of_apply, one_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma inner_singleDiag_toEuclideanLin {K : ℕ} (k : Fin K)
    (ν : EuclideanSpace ℝ (Fin K)) :
    ⟪ν, (Matrix.diagonal (Pi.single k (1 : ℝ))).toEuclideanLin ν⟫ = ν k ^ 2 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    Pi.single_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · simp [sq]
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

open scoped Matrix.Norms.L2Operator in
/-- Exact partial derivative of `tildeP` with respect to control allocation `n 0` at
`neymanAlloc V N` (`revision_v2.tex:1389`). -/
theorem hasDerivAt_tildeP_neyman_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    {ν : EuclideanSpace ℝ (Fin K)} (hν_norm : ‖ν‖ = 1) (hν_pos : ∀ k : Fin K, 0 < ν k)
    (hν_eig : (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν) :
    HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
      (((K : ℝ) * V 0 / neymanAlloc V N 0 ^ 2) *
        (((neymanCovMatrix V N).trace / (K : ℝ) * (∑ j : Fin K, ν j) ^ 2 -
          (neymanCovMatrix V N).lambdaMax) / (neymanCovMatrix V N).lambdaMax ^ 2))
      (neymanAlloc V N 0) := by
  let n := neymanAlloc V N
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  have hS_posdef : (neymanCovMatrix V N).PosDef := by
    rw [neymanCovMatrix_def]
    exact posDef_trialCovMatrix (hV 0).le (fun k ↦ hV k.succ) hn_pos
  have hlam_pos : 0 < (neymanCovMatrix V N).lambdaMax := lambdaMax_pos hS_posdef hK
  obtain ⟨δ, hδ_pos, hδ⟩ := posHermitian_spectral_gap hK (isHermitian_neymanCovMatrix V N)
    (neymanCovMatrix_entry_pos hK hN hV) hν_norm hν_pos hν_eig
  let S : ℝ → Matrix (Fin K) (Fin K) ℝ :=
    fun t ↦ trialCovMatrix V (Function.update n 0 t)
  let D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k : Fin K ↦ V k.succ / n k.succ)
  let J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))
  have hS_eq (t : ℝ) : S t = D + (V 0 / t) • J := by
    simp only [S, trialCovMatrix_def, D, J, Function.update_self]
    rw [show (fun k : Fin K ↦ V k.succ / Function.update n 0 t k.succ) =
        (fun k : Fin K ↦ V k.succ / n k.succ) from
      funext fun k ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero k)]]
  have hS0 : S (n 0) = neymanCovMatrix V N := by
    dsimp [S, n]; rw [Function.update_eq_self, neymanCovMatrix_def]
  let B : Matrix (Fin K) (Fin K) ℝ := (-(V 0 / n 0 ^ 2)) • J
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ V 0 / t) (-(V 0 / n 0 ^ 2)) (n 0) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
      (hasDerivAt_inv (hn_pos 0).ne').const_mul (V 0)
  have hS_deriv : HasDerivAt S B (n 0) :=
    ((hf_deriv.smul_const J).const_add D).congr_of_eventuallyEq (Eventually.of_forall hS_eq)
  have hlam_deriv : HasDerivAt (fun t ↦ (S t).lambdaMax)
      ((-(V 0 / n 0 ^ 2)) * (∑ j : Fin K, ν j) ^ 2) (n 0) := by
    have hν_eig' : (S (n 0)).toEuclideanLin ν = (S (n 0)).lambdaMax • ν := by
      rw [hS0]; exact hν_eig
    have hδ' : ∀ u : EuclideanSpace ℝ (Fin K), ⟪ν, u⟫ = 0 →
        ⟪u, (S (n 0)).toEuclideanLin u⟫ ≤ ((S (n 0)).lambdaMax - δ) * ‖u‖ ^ 2 := by
      rw [hS0]; exact hδ
    have h := hasDerivAt_lambdaMax_of_gap hK
      (Eventually.of_forall fun t ↦ isHermitian_trialCovMatrix V (Function.update n 0 t))
      hS_deriv hν_norm hν_eig' hδ_pos hδ'
    have hB_inner : ⟪ν, B.toEuclideanLin ν⟫ = (-(V 0 / n 0 ^ 2)) * (∑ j : Fin K, ν j) ^ 2 := by
      have hlin : B.toEuclideanLin ν = (-(V 0 / n 0 ^ 2)) • J.toEuclideanLin ν := by
        ext j; simp [B, Matrix.toLpLin_apply]
      rw [hlin, real_inner_smul_right, inner_ones_toEuclideanLin]
    rwa [hB_inner] at h
  have htr_deriv : HasDerivAt (fun t ↦ (S t).trace) (-((K : ℝ) * V 0 / n 0 ^ 2)) (n 0) := by
    have h := ((hf_deriv.const_mul (K : ℝ)).fun_add
      (hasDerivAt_const (n 0) (∑ k : Fin K, V k.succ / n k.succ)))
    have hcongr : (fun t ↦ (S t).trace) =
        fun t ↦ (K : ℝ) * (V 0 / t) + ∑ k : Fin K, V k.succ / n k.succ := by
      ext t
      simp only [S, trace_trialCovMatrix, Function.update_self]
      simp_rw [Function.update_of_ne (Fin.succ_ne_zero _)]
    rw [hcongr]
    convert h using 1; ring
  have hdiv := htr_deriv.fun_div hlam_deriv (by rw [hS0]; exact hlam_pos.ne')
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp_rw [tildeP_def]
  convert hdiv using 1
  rw [hS0]
  field_simp [hK_ne, hlam_pos.ne', (hn_pos 0).ne']
  ring

open scoped Matrix.Norms.L2Operator in
/-- Exact partial derivative of `tildeP` with respect to active-arm allocation `n k.succ` at
`neymanAlloc V N` (`revision_v2.tex:1391`). -/
theorem hasDerivAt_tildeP_neyman_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    {ν : EuclideanSpace ℝ (Fin K)} (hν_norm : ‖ν‖ = 1) (hν_pos : ∀ k : Fin K, 0 < ν k)
    (hν_eig : (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν)
    (k : Fin K) :
    HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
      ((V k.succ / neymanAlloc V N k.succ ^ 2) *
        (((neymanCovMatrix V N).trace * ν k ^ 2 - (neymanCovMatrix V N).lambdaMax) /
          (neymanCovMatrix V N).lambdaMax ^ 2))
      (neymanAlloc V N k.succ) := by
  let n := neymanAlloc V N
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  have hS_posdef : (neymanCovMatrix V N).PosDef := by
    rw [neymanCovMatrix_def]
    exact posDef_trialCovMatrix (hV 0).le (fun j ↦ hV j.succ) hn_pos
  have hlam_pos : 0 < (neymanCovMatrix V N).lambdaMax := lambdaMax_pos hS_posdef hK
  obtain ⟨δ, hδ_pos, hδ⟩ := posHermitian_spectral_gap hK (isHermitian_neymanCovMatrix V N)
    (neymanCovMatrix_entry_pos hK hN hV) hν_norm hν_pos hν_eig
  let S : ℝ → Matrix (Fin K) (Fin K) ℝ :=
    fun t ↦ trialCovMatrix V (Function.update n k.succ t)
  let D₀ : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.diagonal (fun j : Fin K ↦ if j = k then 0 else V j.succ / n j.succ) +
      (V 0 / n 0) • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))
  let Eₖ : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (Pi.single k (1 : ℝ))
  have hS_eq (t : ℝ) : S t = D₀ + (V k.succ / t) • Eₖ := by
    ext i j
    simp only [S, trialCovMatrix_apply, D₀, Eₖ, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Function.update_of_ne (Fin.succ_ne_zero k).symm]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [Function.update_self, add_comm]
      · simp [hik]
    · by_cases hjk' : j = k
      · subst hjk'; simp [hij]
      · simp [hij]
  have hS0 : S (n k.succ) = neymanCovMatrix V N := by
    dsimp [S, n]; rw [Function.update_eq_self, neymanCovMatrix_def]
  let B : Matrix (Fin K) (Fin K) ℝ := (-(V k.succ / n k.succ ^ 2)) • Eₖ
  have hf_deriv :
      HasDerivAt (fun t : ℝ ↦ V k.succ / t) (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
      (hasDerivAt_inv (hn_pos k.succ).ne').const_mul (V k.succ)
  have hS_deriv : HasDerivAt S B (n k.succ) :=
    ((hf_deriv.smul_const Eₖ).const_add D₀).congr_of_eventuallyEq (Eventually.of_forall hS_eq)
  have hlam_deriv : HasDerivAt (fun t ↦ (S t).lambdaMax)
      ((-(V k.succ / n k.succ ^ 2)) * ν k ^ 2) (n k.succ) := by
    have hν_eig' : (S (n k.succ)).toEuclideanLin ν = (S (n k.succ)).lambdaMax • ν := by
      rw [hS0]; exact hν_eig
    have hδ' : ∀ u : EuclideanSpace ℝ (Fin K), ⟪ν, u⟫ = 0 →
        ⟪u, (S (n k.succ)).toEuclideanLin u⟫ ≤ ((S (n k.succ)).lambdaMax - δ) * ‖u‖ ^ 2 := by
      rw [hS0]; exact hδ
    have h := hasDerivAt_lambdaMax_of_gap hK
      (Eventually.of_forall fun t ↦ isHermitian_trialCovMatrix V (Function.update n k.succ t))
      hS_deriv hν_norm hν_eig' hδ_pos hδ'
    have hB_inner : ⟪ν, B.toEuclideanLin ν⟫ = (-(V k.succ / n k.succ ^ 2)) * ν k ^ 2 := by
      have hlin : B.toEuclideanLin ν = (-(V k.succ / n k.succ ^ 2)) • Eₖ.toEuclideanLin ν := by
        ext j; simp [B, Matrix.toLpLin_apply]
      rw [hlin, real_inner_smul_right, inner_singleDiag_toEuclideanLin]
    rwa [hB_inner] at h
  have htr_deriv : HasDerivAt (fun t ↦ (S t).trace) (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
    have h := (hasDerivAt_const (n k.succ)
      ((K : ℝ) * (V 0 / n 0) + ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ)).fun_add hf_deriv
    have hcongr : (fun t ↦ (S t).trace) = fun t ↦
        ((K : ℝ) * (V 0 / n 0) + ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ) +
          V k.succ / t := by
      ext t
      simp only [S, trace_trialCovMatrix, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin K ↦ V j.succ / Function.update n k.succ t j.succ)
        (Finset.mem_univ k), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase k, V j.succ / Function.update n k.succ t j.succ =
          ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.succ_inj.mp h)]
      rw [hrest]; ring
    rw [hcongr]
    simpa only [zero_add] using h
  have hdiv := htr_deriv.fun_div hlam_deriv (by rw [hS0]; exact hlam_pos.ne')
  simp_rw [tildeP_def]
  convert hdiv using 1
  rw [hS0]
  field_simp [hlam_pos.ne', (hn_pos k.succ).ne']
  ring

private lemma ratio_le_two_sum_sq_ge {K : ℕ} (hK : 0 < K) {ν : EuclideanSpace ℝ (Fin K)}
    (hν_pos : ∀ k : Fin K, 0 < ν k) (hratio : ∀ j k : Fin K, ν j ≤ 2 * ν k) (k : Fin K) :
    ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) * ν k ^ 2 ≤ (∑ j : Fin K, ν j) ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  let M : ℝ := Finset.univ.sup' hne ν
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne ν
  have hle_M : ν k ≤ M := Finset.le_sup' ν (Finset.mem_univ k)
  have hM_half : ∀ j : Fin K, M / 2 ≤ ν j := fun j ↦ by linarith [hratio j₀ j, hj₀]
  have hsum_lb : ((K : ℝ) + 1) / 2 * M ≤ ∑ j : Fin K, ν j := by
    rw [← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ j₀), ← hj₀]
    have herase : ∑ _j ∈ Finset.univ.erase j₀, (M / 2) ≤ ∑ j ∈ Finset.univ.erase j₀, ν j :=
      Finset.sum_le_sum fun j _ ↦ hM_half j
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      simp [Nat.cast_sub hK]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at herase
    linarith
  have hM_nn : 0 ≤ M := le_trans (hν_pos k).le hle_M
  have hsq1 : (((K : ℝ) + 1) / 2 * M) ^ 2 ≤ (∑ j : Fin K, ν j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_lb 2
  have hsq2 : ν k ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hν_pos k).le hle_M 2
  have hpos_coeff : 0 ≤ ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) := by positivity
  calc
    ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) * ν k ^ 2
        ≤ ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) * M ^ 2 := mul_le_mul_of_nonneg_left hsq2 hpos_coeff
    _ = (((K : ℝ) + 1) / 2 * M) ^ 2 / (K : ℝ) := by ring
    _ ≤ (∑ j : Fin K, ν j) ^ 2 / (K : ℝ) := div_le_div_of_nonneg_right hsq1 hKpos.le

private lemma bockMinAlloc_deriv_aux {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond_pw : ∀ j k : Fin K, √(V j.succ) - √(V k.succ) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0)) :
    ∃ d0 : ℝ, ∃ dk : Fin K → ℝ,
      HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
        d0 (neymanAlloc V N 0) ∧
      (∀ k : Fin K, HasDerivAt
        (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
        (dk k) (neymanAlloc V N k.succ)) ∧
      (∀ k : Fin K, dk k ≤ d0) ∧ (2 ≤ K → ∀ k : Fin K, dk k < d0) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨ν, ⟨hν1, hνpos, hνeig⟩, _⟩ := neymanCovMatrix_pos_topEigenvector hK hN hV
  have hratio := neyman_eigenvector_ratio_le_two hK hN hV hcond_pw hνpos hνeig
  refine ⟨_, _, hasDerivAt_tildeP_neyman_zero hK hN hV hν1 hνpos hνeig,
    hasDerivAt_tildeP_neyman_succ hK hN hV hν1 hνpos hνeig, ?_, ?_⟩
  · intro k
    obtain ⟨hst0, hstk⟩ := neyman_stationarity hK hN hV
    have hs_pos : 0 ≤ neymanScale V N ^ 2 := sq_nonneg _
    have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
    have hS_posdef : (neymanCovMatrix V N).PosDef := by
      rw [neymanCovMatrix_def]
      exact posDef_trialCovMatrix (hV 0).le (fun j ↦ hV j.succ) hn_pos
    have htr_pos : 0 ≤ (neymanCovMatrix V N).trace := by
      have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
      exact hS_posdef.trace_pos.le
    have hge := ratio_le_two_sum_sq_ge hK hνpos hratio k
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hcoeff : 1 ≤ ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((K : ℝ) - 1)]
    have hconc_le : ν k ^ 2 ≤ (∑ j : Fin K, ν j) ^ 2 / (K : ℝ) :=
      (le_mul_of_one_le_left (sq_nonneg _) hcoeff).trans hge
    have hnum_le : (neymanCovMatrix V N).trace * ν k ^ 2 - (neymanCovMatrix V N).lambdaMax ≤
        (neymanCovMatrix V N).trace / (K : ℝ) * (∑ j : Fin K, ν j) ^ 2 -
          (neymanCovMatrix V N).lambdaMax := by
      have hmul := mul_le_mul_of_nonneg_left hconc_le htr_pos
      have hmul' : (neymanCovMatrix V N).trace * ν k ^ 2 ≤
          (neymanCovMatrix V N).trace / (K : ℝ) * (∑ j : Fin K, ν j) ^ 2 := by
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
      linarith
    rw [hst0, hstk k]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)) hs_pos
  · intro hK2 k
    obtain ⟨hst0, hstk⟩ := neyman_stationarity hK hN hV
    have hs_pos : 0 < neymanScale V N ^ 2 := sq_pos_of_pos (neymanScale_pos hK hN hV)
    have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
    have hS_posdef : (neymanCovMatrix V N).PosDef := by
      rw [neymanCovMatrix_def]
      exact posDef_trialCovMatrix (hV 0).le (fun j ↦ hV j.succ) hn_pos
    have hlam_pos : 0 < (neymanCovMatrix V N).lambdaMax := lambdaMax_pos hS_posdef hK
    have htr_pos : 0 < (neymanCovMatrix V N).trace := by
      have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
      exact hS_posdef.trace_pos
    have hge := ratio_le_two_sum_sq_ge hK hνpos hratio k
    have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hcoeff : 1 < ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hconc_lt : ν k ^ 2 < (∑ j : Fin K, ν j) ^ 2 / (K : ℝ) :=
      (lt_mul_of_one_lt_left (sq_pos_of_pos (hνpos k)) hcoeff).trans_le hge
    have hnum_lt : (neymanCovMatrix V N).trace * ν k ^ 2 - (neymanCovMatrix V N).lambdaMax <
        (neymanCovMatrix V N).trace / (K : ℝ) * (∑ j : Fin K, ν j) ^ 2 -
          (neymanCovMatrix V N).lambdaMax := by
      have hmul := mul_lt_mul_of_pos_left hconc_lt htr_pos
      have hmul' : (neymanCovMatrix V N).trace * ν k ^ 2 <
          (neymanCovMatrix V N).trace / (K : ℝ) * (∑ j : Fin K, ν j) ^ 2 := by
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
      linarith
    rw [hst0, hstk k]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos hlam_pos)) hs_pos

/-- Appendix F (`sec:proofBockRisk`, `revision_v2.tex:1389–1391, 1408–1413, 1449`): for `2 ≤ K`
under Condition `eq:riskConditionBock`, `∂ tildeP / ∂ n_0 > max_{k ≥ 1} ∂ tildeP / ∂ n_k` at
`neymanAlloc`. -/
theorem bockMinAlloc_deriv_gt {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 ≤ K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0)) :
    ∃ d0 : ℝ, ∃ dk : Fin K → ℝ,
      HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
        d0 (neymanAlloc V N 0) ∧
      (∀ k : Fin K, HasDerivAt
        (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
        (dk k) (neymanAlloc V N k.succ)) ∧
      ∀ k : Fin K, dk k < d0 := by
  have hpw : ∀ j k : Fin K, √(V j.succ) - √(V k.succ) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0) :=
    fun j k ↦ by
      linarith [Finset.le_sup' (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ j),
        Finset.inf'_le (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ k)]
  obtain ⟨d0, dk, hd0, hdk, _, hgt⟩ := bockMinAlloc_deriv_aux (by omega) hN hV hpw
  exact ⟨d0, dk, hd0, hdk, hgt hK⟩

/-- Non-strict Appendix F (`sec:proofBockRisk`, `revision_v2.tex:1389–1391, 1408–1413`)
inequality `∂ tildeP / ∂ n_k ≤ ∂ tildeP / ∂ n_0` valid for all `1 ≤ K`. -/
theorem bockMinAlloc_deriv_ge {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 1 ≤ K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k : Fin K ↦ √(V k.succ)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k : Fin K ↦ √(V k.succ)) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0)) :
    ∃ d0 : ℝ, ∃ dk : Fin K → ℝ,
      HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
        d0 (neymanAlloc V N 0) ∧
      (∀ k : Fin K, HasDerivAt
        (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
        (dk k) (neymanAlloc V N k.succ)) ∧
      ∀ k : Fin K, dk k ≤ d0 := by
  have hpw : ∀ j k : Fin K, √(V j.succ) - √(V k.succ) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0) :=
    fun j k ↦ by
      linarith [Finset.le_sup' (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ j),
        Finset.inf'_le (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ k)]
  obtain ⟨d0, dk, hd0, hdk, hge, _⟩ := bockMinAlloc_deriv_aux hK hN hV hpw
  exact ⟨d0, dk, hd0, hdk, hge⟩

/-- Claim 1 (`claim:bockMinAlloc`, `revision_v2.tex:1408–1413, 1427–1451`): for `2 ≤ K` under
Condition `eq:riskConditionBock`, `max_{k ≥ 1} ν k ^ 2 < (∑ j, ν j) ^ 2 / K`. -/
theorem claim_bockMinAlloc {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 ≤ K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    (hcond : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun k : Fin K ↦ √(V k.succ)) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0))
    {ν : EuclideanSpace ℝ (Fin K)} (hν_pos : ∀ k : Fin K, 0 < ν k)
    (hν_eig : (neymanCovMatrix V N).toEuclideanLin ν = (neymanCovMatrix V N).lambdaMax • ν) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
      (fun k : Fin K ↦ ν k ^ 2) < (∑ j : Fin K, ν j) ^ 2 / (K : ℝ) := by
  have hK0 : 0 < K := by omega
  have hpw : ∀ j k : Fin K, √(V j.succ) - √(V k.succ) ≤ (1 / 2 : ℝ) * √((K : ℝ) * V 0) :=
    fun j k ↦ by
      linarith [Finset.le_sup' (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ j),
        Finset.inf'_le (fun i : Fin K ↦ √(V i.succ)) (Finset.mem_univ k)]
  have hratio := neyman_eigenvector_ratio_le_two hK0 hN hV hpw hν_pos hν_eig
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hcoeff : 1 < ((K : ℝ) + 1) ^ 2 / (4 * (K : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  refine (Finset.sup'_lt_iff _).mpr fun k _ ↦ ?_
  exact (lt_mul_of_one_lt_left (sq_pos_of_pos (hν_pos k)) hcoeff).trans_le
    (ratio_le_two_sum_sq_ge hK0 hν_pos hratio k)

/-- For `2 ≤ K`, the effective dimension of `neymanCovMatrix V N` satisfies `tildeP S_NA < K`
(`revision_v2.tex:1403, 1416`). -/
theorem tildeP_neymanCovMatrix_lt_card {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 2 ≤ K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    tildeP (neymanCovMatrix V N) < (K : ℝ) := by
  have hK0 : 0 < K := by omega
  let S := neymanCovMatrix V N
  have hS : S.IsHermitian := isHermitian_neymanCovMatrix V N
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK0 hN hV)).2
  have hS_pd : S.PosDef := by
    rw [show S = trialCovMatrix V (neymanAlloc V N) from neymanCovMatrix_def V N]
    exact posDef_trialCovMatrix (hV 0).le (fun k ↦ hV k.succ) hn_pos
  have hlam_pos : 0 < S.lambdaMax := lambdaMax_pos hS_pd hK0
  have hle : tildeP S ≤ (K : ℝ) := tildeP_le_card hS_pd.posSemidef
  by_contra hnot
  have heq : tildeP S = (K : ℝ) := le_antisymm hle (not_lt.mp hnot)
  have htr : S.trace = (K : ℝ) * S.lambdaMax := by
    rw [tildeP_def] at heq
    exact (div_eq_iff hlam_pos.ne').mp heq
  have hsum_eig : ∑ i : Fin K, hS.eigenvalues i = (K : ℝ) * S.lambdaMax := by
    simpa using hS.trace_eq_sum_eigenvalues.symm.trans htr
  have hsum_gap : ∑ i : Fin K, (S.lambdaMax - hS.eigenvalues i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_eig, sub_self]
  have heig_all : ∀ i : Fin K, hS.eigenvalues i = S.lambdaMax := fun i ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (hS.le_lambdaMax_eigenvalues j)).mp hsum_gap i (Finset.mem_univ i)
    linarith
  let i₀ : Fin K := ⟨0, hK0⟩
  let i₁ : Fin K := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single i₁ 1
  have hnorm0 : ‖e₀‖ ^ 2 = ∑ i : Fin K, hS.eigenvectorBasis.repr e₀ i ^ 2 := by
    rw [← hS.eigenvectorBasis.repr.norm_map e₀, EuclideanSpace.real_norm_sq_eq]
  have hinner0 : ⟪e₀, S.toEuclideanLin e₀⟫ = S.lambdaMax * ‖e₀‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_sum_eigenvalues hS e₀, hnorm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig_all i]
  have heig0 : S.toEuclideanLin e₀ = S.lambdaMax • e₀ :=
    eigenvector_lambdaMax_of_inner_eq hS hinner0
  have h01_zero : ⟪e₁, S.toEuclideanLin e₀⟫ = 0 := by
    have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    rw [heig0, real_inner_smul_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hne]
  have h01_entry : ⟪e₁, S.toEuclideanLin e₀⟫ = S i₁ i₀ := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
  have hpos_entry : 0 < S i₁ i₀ := neymanCovMatrix_entry_pos hK0 hN hV i₁ i₀
  linarith

end BockNeymanSensitivity

/-! ### 4. Linearized KKT Approximation (Approximation `eq:solApprox`, Appendix E) -/

section SolApprox

/-- Partial derivative of `Tr(trialCovMatrix V n)` with respect to control allocation `n 0`. -/
theorem hasDerivAt_trace_trialCovMatrix_zero {K : ℕ} (V n : Fin (K + 1) → ℝ) (hn0 : n 0 ≠ 0) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update n 0 t)).trace)
      (-((K : ℝ) * V 0 / n 0 ^ 2)) (n 0) := by
  have hf : HasDerivAt (fun t : ℝ ↦ V 0 / t) (-(V 0 / n 0 ^ 2)) (n 0) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using (hasDerivAt_inv hn0).const_mul (V 0)
  have htot := (hf.const_mul (K : ℝ)).fun_add
    (hasDerivAt_const (n 0) (∑ k : Fin K, V k.succ / n k.succ))
  have hcongr : (fun t ↦ (trialCovMatrix V (Function.update n 0 t)).trace) =
      fun t ↦ (K : ℝ) * (V 0 / t) + ∑ k : Fin K, V k.succ / n k.succ := by
    ext t
    simp only [trace_trialCovMatrix, Function.update_self]
    simp_rw [Function.update_of_ne (Fin.succ_ne_zero _)]
  rw [hcongr]
  convert htot using 1
  ring

/-- Partial derivative of `Tr(trialCovMatrix V n)` with respect to active-arm allocation
`n k.succ`. -/
theorem hasDerivAt_trace_trialCovMatrix_succ {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K)
    (hnk : n k.succ ≠ 0) :
    HasDerivAt (fun t ↦ (trialCovMatrix V (Function.update n k.succ t)).trace)
      (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
  have hf : HasDerivAt (fun t : ℝ ↦ V k.succ / t) (-(V k.succ / n k.succ ^ 2)) (n k.succ) := by
    simpa only [← div_eq_mul_inv, mul_neg, neg_div] using
      (hasDerivAt_inv hnk).const_mul (V k.succ)
  have htot := (hasDerivAt_const (n k.succ)
    ((K : ℝ) * (V 0 / n 0) + ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ)).fun_add hf
  have hcongr : (fun t ↦ (trialCovMatrix V (Function.update n k.succ t)).trace) =
      fun t ↦ ((K : ℝ) * (V 0 / n 0) + ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ) +
        V k.succ / t := by
    ext t
    simp only [trace_trialCovMatrix, Function.update_of_ne (Fin.succ_ne_zero k).symm]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin K ↦ V j.succ / Function.update n k.succ t j.succ) (Finset.mem_univ k),
      Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase k, V j.succ / Function.update n k.succ t j.succ =
        ∑ j ∈ Finset.univ.erase k, V j.succ / n j.succ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.succ_inj.mp h)]
    rw [hrest]; ring
  rw [hcongr]
  simpa only [zero_add] using htot

/-- Gradient `∇_n Tr(trialCovMatrix V n)` with respect to the arm sample sizes `n`. -/
noncomputable def traceGradTrialCov {K : ℕ} (V n : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.cons (-((K : ℝ) * V 0 / n 0 ^ 2)) (fun k : Fin K ↦ -(V k.succ / n k.succ ^ 2))

theorem traceGradTrialCov_def {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    traceGradTrialCov V n =
      Fin.cons (-((K : ℝ) * V 0 / n 0 ^ 2)) (fun k : Fin K ↦ -(V k.succ / n k.succ ^ 2)) := by
  rfl

@[simp] theorem traceGradTrialCov_zero {K : ℕ} (V n : Fin (K + 1) → ℝ) :
    traceGradTrialCov V n 0 = -((K : ℝ) * V 0 / n 0 ^ 2) := by
  rfl

@[simp] theorem traceGradTrialCov_succ {K : ℕ} (V n : Fin (K + 1) → ℝ) (k : Fin K) :
    traceGradTrialCov V n k.succ = -(V k.succ / n k.succ ^ 2) := by
  rfl

/-- First-order condition `∇_n Tr(S)|_{n^*} = -S_NA^2 · 1` (`eq:foc_base`). -/
theorem traceGradTrialCov_neyman {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) (j : Fin (K + 1)) :
    traceGradTrialCov V (neymanAlloc V N) j = -neymanScale V N ^ 2 := by
  obtain ⟨hst0, hstk⟩ := neyman_stationarity hK hN hV
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [traceGradTrialCov_zero, hst0]
  · simp only [traceGradTrialCov_succ, hstk]

private lemma hasDerivAt_neg_div_sq {c t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(c / t ^ 2)) (2 * c / t₀ ^ 3) t₀ := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t₀) t₀ := by
    simpa using hasDerivAt_pow 2 t₀
  have hinv := (hsq.inv (pow_ne_zero 2 ht₀)).const_mul (-c)
  have hfun : (fun t : ℝ ↦ -(c / t ^ 2)) = fun t ↦ -c * (t ^ 2)⁻¹ := by
    ext t; simp [div_eq_mul_inv]
  rw [hfun]
  convert hinv using 1
  field_simp [ht₀]

private lemma hasDerivAt_pi_fin {n : ℕ} {f : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t₀ : ℝ}
    (h : ∀ i : Fin n, HasDerivAt (fun t ↦ f t i) (v i) t₀) : HasDerivAt f v t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i ↦ hasDerivAt_iff_hasFDerivAt.mp (h i)
  convert hpi using 1
  ext r
  simp

/-- Second partial derivative of `traceGradTrialCov V` along control allocation `n 0` at
`neymanAlloc V N` (`revision_v2.tex:1331–1334`). -/
theorem hasDerivAt_traceGradTrialCov_zero {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    HasDerivAt (fun t ↦ traceGradTrialCov V (Function.update (neymanAlloc V N) 0 t))
      (Pi.single 0 (2 * neymanScale V N ^ 2 / neymanAlloc V N 0)) (neymanAlloc V N 0) := by
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  obtain ⟨hst0, _⟩ := neyman_stationarity hK hN hV
  refine hasDerivAt_pi_fin fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [traceGradTrialCov_zero, Function.update_self, Pi.single_eq_same]
    convert hasDerivAt_neg_div_sq (hn_pos 0).ne' (c := (K : ℝ) * V 0) using 1
    rw [← hst0]; field_simp [(hn_pos 0).ne']
  · simp only [traceGradTrialCov_succ, Function.update_of_ne (Fin.succ_ne_zero k),
      Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
    exact hasDerivAt_const _ _

/-- Second partial derivative of `traceGradTrialCov V` along active-arm allocation `n k.succ` at
`neymanAlloc V N` (`revision_v2.tex:1331–1334`). -/
theorem hasDerivAt_traceGradTrialCov_succ {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) (k : Fin K) :
    HasDerivAt (fun t ↦ traceGradTrialCov V (Function.update (neymanAlloc V N) k.succ t))
      (Pi.single k.succ (2 * neymanScale V N ^ 2 / neymanAlloc V N k.succ))
      (neymanAlloc V N k.succ) := by
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  obtain ⟨_, hstk⟩ := neyman_stationarity hK hN hV
  refine hasDerivAt_pi_fin fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [traceGradTrialCov_zero, Function.update_of_ne (Fin.succ_ne_zero k).symm,
      Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm]
    exact hasDerivAt_const _ _
  · by_cases hjk : j = k
    · subst hjk
      simp only [traceGradTrialCov_succ, Function.update_self, Pi.single_eq_same]
      convert hasDerivAt_neg_div_sq (hn_pos j.succ).ne' (c := V j.succ) using 1
      rw [← hstk j]; field_simp [(hn_pos j.succ).ne']
    · have hne : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
      simp only [traceGradTrialCov_succ, Function.update_of_ne hne, Pi.single_eq_of_ne hne]
      exact hasDerivAt_const _ _

/-- Diagonal Jacobian of `traceGradTrialCov V` at `neymanAlloc V N` (`revision_v2.tex:1331–1334`),
with diagonal entries `2 * neymanScale V N ^ 2 / neymanAlloc V N j`. -/
theorem hasFDerivAt_traceGradTrialCov_neyman {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k) :
    HasFDerivAt (traceGradTrialCov V)
      (ContinuousLinearMap.pi fun j : Fin (K + 1) ↦
        (2 * neymanScale V N ^ 2 / neymanAlloc V N j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K + 1) ↦ ℝ) j)
      (neymanAlloc V N) := by
  have hn_pos := (mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)).2
  obtain ⟨hst0, hstk⟩ := neyman_stationarity hK hN hV
  refine hasFDerivAt_pi.mpr fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
  · have hd : HasDerivAt (fun t : ℝ ↦ -((K : ℝ) * V 0 / t ^ 2))
        (2 * neymanScale V N ^ 2 / neymanAlloc V N 0) (neymanAlloc V N 0) := by
      convert hasDerivAt_neg_div_sq (hn_pos 0).ne' (c := (K : ℝ) * V 0) using 1
      rw [← hst0]; field_simp [(hn_pos 0).ne']
    have hcomp := hd.comp_hasFDerivAt (neymanAlloc V N)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K + 1) ↦ ℝ) 0).hasFDerivAt
    exact hcomp
  · have hd : HasDerivAt (fun t : ℝ ↦ -(V k.succ / t ^ 2))
        (2 * neymanScale V N ^ 2 / neymanAlloc V N k.succ) (neymanAlloc V N k.succ) := by
      convert hasDerivAt_neg_div_sq (hn_pos k.succ).ne' (c := V k.succ) using 1
      rw [← hstk k]; field_simp [(hn_pos k.succ).ne']
    have hcomp := hd.comp_hasFDerivAt (neymanAlloc V N)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (K + 1) ↦ ℝ) k.succ).hasFDerivAt
    exact hcomp

/-- Linearized KKT approximation around `neymanAlloc V N` (`eq:solApprox`,
`revision_v2.tex:404–406, 1340–1348`): solves the linearized stationarity system for the
multiplier shift `S_NA^2 - lamDag`, the fractional allocation perturbation `d k / n_k^*`, and the
allocation-shift monotonicity reversal. -/
theorem solApprox_linearized_kkt {K : ℕ} {V : Fin (K + 1) → ℝ} {N : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hV : ∀ k : Fin (K + 1), 0 < V k)
    {g d : Fin (K + 1) → ℝ} {lamDag : ℝ}
    (hkkt : ∀ k : Fin (K + 1),
      (2 * neymanScale V N ^ 2 / neymanAlloc V N k) * d k + g k +
        (lamDag - neymanScale V N ^ 2) = 0)
    (hd_sum : ∑ k : Fin (K + 1), d k = 0) :
    (neymanScale V N ^ 2 - lamDag = (∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N) ∧
    (∀ k : Fin (K + 1),
      d k / neymanAlloc V N k =
        ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g k) / (2 * neymanScale V N ^ 2)) ∧
    (∀ j k : Fin (K + 1), g j < g k ↔ d k / neymanAlloc V N k < d j / neymanAlloc V N j) := by
  have hs : 0 < neymanScale V N := neymanScale_pos hK hN hV
  have hs2 : 0 < 2 * neymanScale V N ^ 2 := by positivity
  obtain ⟨hn_sum, hn_pos⟩ := mem_feasibleAllocSet_iff.mp (neymanAlloc_mem_feasibleAllocSet hK hN hV)
  have hdk (k : Fin (K + 1)) :
      (2 * neymanScale V N ^ 2) * d k =
        neymanAlloc V N k * (neymanScale V N ^ 2 - lamDag) - neymanAlloc V N k * g k := by
    have hk := hkkt k
    field_simp [(hn_pos k).ne'] at hk ⊢
    linarith
  have hsum_eq :
      0 = N * (neymanScale V N ^ 2 - lamDag) - ∑ j : Fin (K + 1), neymanAlloc V N j * g j := by
    have h1 : ∑ k : Fin (K + 1), (2 * neymanScale V N ^ 2) * d k = 0 := by
      rw [← Finset.mul_sum, hd_sum, mul_zero]
    have h2 :
        ∑ k : Fin (K + 1), (2 * neymanScale V N ^ 2) * d k =
          (∑ k : Fin (K + 1), neymanAlloc V N k) * (neymanScale V N ^ 2 - lamDag) -
            ∑ j : Fin (K + 1), neymanAlloc V N j * g j := by
      simp_rw [hdk, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, hn_sum] at h2
    exact h2
  have hlam : neymanScale V N ^ 2 - lamDag = (∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N :=
    eq_div_of_mul_eq hN.ne' (by linarith)
  have hsol (k : Fin (K + 1)) :
      d k / neymanAlloc V N k =
        ((∑ j : Fin (K + 1), neymanAlloc V N j * g j) / N - g k) / (2 * neymanScale V N ^ 2) := by
    have hk := hkkt k
    have hmul :
        (2 * neymanScale V N ^ 2) * (d k / neymanAlloc V N k) =
          (neymanScale V N ^ 2 - lamDag) - g k := by
      rw [← mul_div_assoc, mul_div_right_comm]; linarith
    rw [← hlam]
    exact eq_div_of_mul_eq hs2.ne' (by linarith)
  refine ⟨hlam, hsol, fun j k ↦ ?_⟩
  rw [hsol k, hsol j, div_lt_div_iff_of_pos_right hs2]
  constructor <;> intro h <;> linarith

end SolApprox

end Papers.arxiv_2602_07404

end
