module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pietro Benedusi, Simone Riva, Luca Belluzzi,
and Stefano Serra-Capizzano, "Analysis of eigenvalue clustering leads to optimal scaling in
numerical radiative transfer", arXiv:2602.21958 (v1), https://arxiv.org/abs/2602.21958.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2602_21958.SpectralAnalysis

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Clustering of the Transfer and Global Radiative Transfer Operators

This module formalizes the asymptotic spectral clustering and invertibility results for the discrete
transfer operator `Λ_N` and the global radiative transfer operator `A_N = I_N - Λ_N Σ_N` of
`arXiv:2602.21958v1` (Section 4.2 `\label{sec:results}`, Theorem 4.7 `\label{th:main3}` and
Theorem 4.8 `\label{th:main4}`, plus Remark 4.5 `\label{comput2}`):

1. **Transfer operator `Λ_N` (Theorem 4.7 `\label{th:main3}`, Remark 4.5 `\label{comput2}`)**:
   - Strong eigenvalue clustering at `0` whenever `max_{k,l} δ_{k,l} → 0`
     (`isStrongEigenvalueCluster_lambdaTransfer_zero`).
   - Weak singular-value clustering `{Λ_N} ~_σ 0` whenever the ray-averaged step bound tends to `0`
     (`isZeroSingularValueDistrib_lambdaTransfer`), plus the 3D `multiDimTransfer` analogue
     (`isZeroSingularValueDistrib_multiDimTransfer`).
   - Strong singular-value and eigenvalue clustering at `0` when `N_r` is uniformly bounded and each
     ray block has bounded Schatten `2`-norm
     (`isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays`,
     `isStrongEigenvalueCluster_lambdaTransfer_of_bdd_rays`), together with a lower bound
     `1 / 5 ≤ ‖Λ^↓‖` (`one_div_five_le_l2_opNorm_lambdaDown_uniform`) and a sharpness
     counterexample (`not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr`) showing that
     `‖Λ_N‖_{S,2} → ∞` and strong singular-value clustering at `0` fail when `N_r → ∞`.
2. **Global radiative transfer operator `A_N = I_N - Λ_N Σ_N` (Theorem 4.8)**:
   - Weak singular-value clustering of `A_N` at `1` (`{A_N - I_N} ~_σ 0`) for sparsely unbounded
     `Λ_N` and `Γ_N` with `N_r → ∞` (`isZeroSingularValueDistrib_globalRTOperator_sub_one`) or
     when `Λ_N ~_σ 0` and `Σ_N` is sparsely unbounded
     (`isZeroSingularValueDistrib_globalRTOperator_sub_one_of_transfer_zero`), plus weak eigenvalue
     clustering at `1` under bounded `γ` with `‖Λ_N‖ = O(1)`
     (`isWeakEigenvalueCluster_globalRTOperator_one_of_bounded`) or Schatten-`2` growth
     `‖Λ_N Σ_N‖_{S,2}² = o(N_s N_r)`
     (`isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO`).
   - Strong clustering of `A_N` at `1` in both eigenvalues and singular values under simultaneous
     2-parameter refinement (`N_s → ∞` and `N_r → ∞`) whenever `γ, Φ, w` are bounded and the
     ray-averaged squared Schatten `2`-norm `(1 / N_r) ∑_k ‖Λ_{[k]}‖_{S,2}²` is bounded, for
     arbitrary ray-decoupled `Λ_space`, 1D `lambdaTransfer`, and 3D `multiDimTransfer`
     (`isStrongCluster_globalRTOperator_lambdaTransfer_one`,
     `isStrongCluster_globalRTOperator_multiDimTransfer_one`).
   - Uniform invertibility and condition-number bounds `‖A_N‖ ≤ 1 + θ`, `‖A_N⁻¹‖ ≤ (1 - θ)⁻¹`
     whenever `‖Λ_N‖ * M_γ M_Φ M_w ≤ θ < 1` (`isUnit_and_l2_opNorm_inv_le_globalRTOperator`).

## Main declarations

- `isStrongEigenvalueCluster_lambdaTransfer_zero`, `isZeroSingularValueDistrib_lambdaTransfer`,
  `isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays`,
  `isStrongEigenvalueCluster_lambdaTransfer_of_bdd_rays`,
  `isZeroSingularValueDistrib_multiDimTransfer`,
  `one_div_five_le_l2_opNorm_lambdaDown_uniform`,
  `not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr`.
- `isZeroSingularValueDistrib_globalRTOperator_sub_one`,
  `isZeroSingularValueDistrib_globalRTOperator_sub_one_of_transfer_zero`,
  `isWeakEigenvalueCluster_globalRTOperator_one_of_bounded`,
  `isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO`,
  `isStrongSingularValueCluster_globalRTOperator_one_of_avg_schatten_le`,
  `isStrongEigenvalueCluster_globalRTOperator_one_of_avg_schatten_le`,
  `isStrongCluster_globalRTOperator_lambdaTransfer_one`,
  `isStrongCluster_globalRTOperator_multiDimTransfer_one`,
  `isUnit_and_l2_opNorm_inv_le_globalRTOperator`.

## Source correspondence

- `main.tex` (`arXiv:2602.21958v1`, Section 4.2
  `\label{sec:results}`):
  - Theorem 4.7, Remark 4.5:
    `isStrongEigenvalueCluster_lambdaTransfer_zero`,
    `isZeroSingularValueDistrib_lambdaTransfer`,
    `isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays`,
    `isStrongEigenvalueCluster_lambdaTransfer_of_bdd_rays`,
    `isZeroSingularValueDistrib_multiDimTransfer`,
    `one_div_five_le_l2_opNorm_lambdaDown_uniform`,
    `not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr`.
  - Theorem 4.8:
    `isZeroSingularValueDistrib_globalRTOperator_sub_one`,
    `isZeroSingularValueDistrib_globalRTOperator_sub_one_of_transfer_zero`,
    `isWeakEigenvalueCluster_globalRTOperator_one_of_bounded`,
    `isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO`,
    `isStrongSingularValueCluster_globalRTOperator_one_of_avg_schatten_le`,
    `isStrongEigenvalueCluster_globalRTOperator_one_of_avg_schatten_le`,
    `isStrongCluster_globalRTOperator_lambdaTransfer_one`,
    `isStrongCluster_globalRTOperator_multiDimTransfer_one`,
    `isUnit_and_l2_opNorm_inv_le_globalRTOperator`.

## Formalization Notes

1. **Strong singular-value clustering claim in Theorem 4.7 (`\label{th:main3}`,
   `arXiv:2602.21958v1`, lines 1115–1126)**: When `N_r` is bounded
   (`isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays`), `‖Λ_N‖_{S,2} = O(1)` and strong
   singular-value clustering at `0` hold. When `N_r → ∞` on a uniform mesh, every block `Λ_{[k]}`
   retains singular value `‖Λ_{[k]}‖ ≥ 1 / 5` and `‖Λ_{[k]}‖_{S,2}^2 ≥ 1 / 25`, so
   `‖Λ_N‖_{S,2} → ∞` and strong singular-value clustering at `0` fails
   (`not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr`), whereas strong eigenvalue
   clustering at `0` (`isStrongEigenvalueCluster_lambdaTransfer_zero`) and weak singular-value
   clustering (`isZeroSingularValueDistrib_lambdaTransfer`) hold for `N_s, N_r → ∞`.
2. **Strong clustering of `A_N` at `1` in Theorem 4.8 (`\label{th:main4}`, `arXiv:2602.21958v1`,
   lines 1128–1138)**: Because neither `Σ_N` nor `Λ_N` is individually strongly clustered at `0`
   when `N_s, N_r → ∞`, strong clustering of `A_N` at `1` does not follow from Theorem 4.6 and
   Theorem 4.7; instead it holds directly under
   simultaneous 2-parameter refinement via the cross-block Hilbert–Schmidt bound
   `schattenNorm_two_sq_globalRTOperator_sub_one_le`
   (`isStrongCluster_globalRTOperator_lambdaTransfer_one`). For unbounded `γ`, `{A_N - I_N} ~_σ 0`
   holds for sparsely unbounded `Λ_N` and `Γ_N`, while `{A_N - I_N} ~_λ 0` additionally uses an
   operator-norm or Schatten-`2` bound
   (`isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_21958

/-! ### 1. Theorem 4.7 and Remark 4.5: Transfer `Λ_N` -/

section Main3

/-- **Strong eigenvalue clustering of `lambdaTransfer` at `0`**: whenever `0 ≤ δ N k l ≤ δ_max N`
and `δ_max N → 0`, all eigenvalues of `Λ_N = lambdaTransfer (lambdaRayBlock ... δ)` lie inside
`B(0, ε)` for sufficiently large `N`, giving strong eigenvalue clustering at `0`. -/
theorem isStrongEigenvalueCluster_lambdaTransfer_zero {N_s N_r : ℕ → ℕ}
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ} {δ_max : ℕ → ℝ}
    (hδ_max : Tendsto δ_max atTop (𝓝 0))
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ δ N k l ≤ δ_max N) :
    Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N))) 0 := by
  rw [Matrix.isStrongEigenvalueCluster_def]
  intro ε hε
  refine ⟨0, ?_⟩
  filter_upwards [hδ_max.eventually (gt_mem_nhds hε)] with N hN
  have hmax_lt : max (0 : ℝ) (δ_max N) < ε := max_lt hε hN
  rw [eigenvalueCountOut_zero_lambdaTransfer_eq_zero (δ_max := max 0 (δ_max N)) (le_max_left _ _)
    (fun k l ↦ ⟨(hδ N k l).1, (hδ N k l).2.trans (le_max_right _ _)⟩) hmax_lt]

/-- **Zero singular-value distribution of `lambdaTransfer`**: whenever `0 ≤ δ N k l ≤ δ_k N k` and
the ray-averaged step bound `(1 / N_r N) ∑ k, δ_k N k → 0` (e.g. `max_{k,l} δ_{k,l} → 0`), `{Λ_N}`
is zero-distributed (`{Λ_N} ~_σ 0`) and weakly clustered at `0` in singular values. -/
theorem isZeroSingularValueDistrib_lambdaTransfer {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ} {δ_k : ∀ N, Fin (N_r N) → ℝ}
    (hδ_nonneg : ∀ N k, 0 ≤ δ_k N k)
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ δ N k l ≤ δ_k N k)
    (havg : Tendsto (fun N ↦ (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), δ_k N k) atTop (𝓝 0)) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N))) := by
  rw [Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd]
  refine Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO two_pos ?_
  refine isLittleO_schattenNorm_two_of_sq_le havg ?_
  filter_upwards [hd.eventually_gt_atTop 0] with N hd_pos
  have hNr_pos : 0 < N_r N := Nat.pos_of_mul_pos_left hd_pos
  have hNr_ne : (N_r N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNr_pos).ne'
  rw [schattenNorm_two_sq_lambdaTransfer]
  calc ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2
      ≤ ∑ k : Fin (N_r N), (N_s N : ℝ) * δ_k N k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [lambdaRayBlock_def]; split_ifs
        · exact schattenNorm_two_sq_lambdaDown_le (hδ_nonneg N k) (hδ N k)
        · exact schattenNorm_two_sq_lambdaUp_le (hδ_nonneg N k) (hδ N k)
    _ = ((N_s N * N_r N : ℕ) : ℝ) * ((1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), δ_k N k) := by
        rw [← Finset.mul_sum, Nat.cast_mul]; field_simp [hNr_ne]

/-- **Strong singular-value clustering of `lambdaTransfer` at `0` in the bounded-`N_r` regime**:
when `N_r N ≤ R_max` is uniformly bounded and each ray block satisfies
`‖blocks N k‖_{S,2} ≤ M_L` (for example `0 ≤ δ N k l` and `N_s N * δ N k l ≤ T_max`),
`‖Λ_N‖_{S,2} ≤ √R_max * M_L = O(1)`, so `{Λ_N}` is strongly clustered at `0` in singular values. -/
theorem isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays {N_s N_r : ℕ → ℕ}
    {R_max : ℕ} (hNr : ∀ᶠ N in atTop, N_r N ≤ R_max)
    {blocks : ∀ N, Fin (N_r N) → Matrix (Fin (N_s N)) (Fin (N_s N)) ℝ}
    {M_L : ℝ} (hM_L : 0 ≤ M_L) (hblocks : ∀ N k, Matrix.schattenNorm 2 (blocks N k) ≤ M_L) :
    Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ lambdaTransfer (blocks N)) 0 := by
  refine Matrix.isStrongSingularValueCluster_zero_of_schattenNorm_le two_pos
    (C := Real.sqrt R_max * M_L) ?_
  filter_upwards [hNr] with N hN
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), schattenNorm_two_sq_lambdaTransfer]
  calc ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (blocks N k) ^ 2
      ≤ ∑ _k : Fin (N_r N), M_L ^ 2 := Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) (hblocks N k) 2
    _ = (N_r N : ℝ) * M_L ^ 2 := by simp
    _ ≤ (R_max : ℝ) * M_L ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (sq_nonneg _)

/-- Bounded-`N_r` strong eigenvalue clustering at `0` for `lambdaTransfer`. -/
theorem isStrongEigenvalueCluster_lambdaTransfer_of_bdd_rays {N_s N_r : ℕ → ℕ}
    {R_max : ℕ} (hNr : ∀ᶠ N in atTop, N_r N ≤ R_max)
    {blocks : ∀ N, Fin (N_r N) → Matrix (Fin (N_s N)) (Fin (N_s N)) ℝ}
    {M_L : ℝ} (hM_L : 0 ≤ M_L) (hblocks : ∀ N k, Matrix.schattenNorm 2 (blocks N k) ≤ M_L) :
    Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ lambdaTransfer (blocks N)) 0 := by
  refine Matrix.isStrongEigenvalueCluster_zero_of_schattenNorm_le two_pos
    (C := Real.sqrt R_max * M_L) ?_
  filter_upwards [hNr] with N hN
  refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), schattenNorm_two_sq_lambdaTransfer]
  calc ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (blocks N k) ^ 2
      ≤ ∑ _k : Fin (N_r N), M_L ^ 2 := Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) (hblocks N k) 2
    _ = (N_r N : ℝ) * M_L ^ 2 := by simp
    _ ≤ (R_max : ℝ) * M_L ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (sq_nonneg _)

/-- 3D long-characteristics zero distribution (`{multiDimTransfer} ~_σ 0`) when the ray-averaged
Hilbert–Schmidt norm per Cartesian node tends to `0` under Schur-bounded interpolation. -/
theorem isZeroSingularValueDistrib_multiDimTransfer {N_s N_r : ℕ → ℕ}
    {ι : ∀ N, Fin (N_r N) → Type*} [∀ N k, Fintype (ι N k)] [∀ N k, DecidableEq (ι N k)]
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    (T_RC : ∀ N k, Matrix (Fin (N_s N)) (ι N k) ℝ)
    (Λ_R : ∀ N k, Matrix (ι N k) (ι N k) ℝ)
    (T_CR : ∀ N k, Matrix (ι N k) (Fin (N_s N)) ℝ)
    {C_RC C_CR : ℝ}
    (hTRC : ∀ N k, ‖T_RC N k‖ ≤ C_RC) (hTCR : ∀ N k, ‖T_CR N k‖ ≤ C_CR)
    (havg : Tendsto (fun N ↦ (C_RC * C_CR) ^ 2 *
        ((1 / ((N_s N * N_r N : ℕ) : ℝ)) *
          ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2)) atTop (𝓝 0)) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ multiDimTransfer (T_RC N) (Λ_R N) (T_CR N)) := by
  rw [Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd]
  refine Matrix.isWeakSingularValueCluster_zero_of_schattenNorm_littleO two_pos ?_
  refine isLittleO_schattenNorm_two_of_sq_le havg ?_
  filter_upwards [hd.eventually_gt_atTop 0] with N hd_pos
  have hd_ne : ((N_s N * N_r N : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  calc Matrix.schattenNorm 2 (multiDimTransfer (T_RC N) (Λ_R N) (T_CR N)) ^ 2
      ≤ (C_RC * C_CR) ^ 2 * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2 :=
        schattenNorm_two_sq_multiDimTransfer_le (T_RC N) (Λ_R N) (T_CR N)
          (hTRC N) (hTCR N)
    _ = ((N_s N * N_r N : ℕ) : ℝ) * ((C_RC * C_CR) ^ 2 *
          ((1 / ((N_s N * N_r N : ℕ) : ℝ)) *
            ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2)) := by
        field_simp [hd_ne]

/-- Lower operator-norm bound for the uniform-step implicit Euler downward transfer matrix
`Λ^↓(N_s, Δτ = 1 / (N_s - 1))`: for every `N_s ≥ 2`,
`1 / 5 ≤ ‖lambdaDown N_s (fun _ ↦ 1 / (N_s - 1))‖`. -/
theorem one_div_five_le_l2_opNorm_lambdaDown_uniform {N_s : ℕ} (hN : 2 ≤ N_s) :
    (1 / 5 : ℝ) ≤ ‖lambdaDown N_s (fun _ ↦ 1 / ((N_s : ℝ) - 1))‖ := by
  let m : ℕ := N_s - 1
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hδ_eq : (1 / ((N_s : ℝ) - 1)) = 1 / (m : ℝ) := by
    congr 1; dsimp [m]; rw [Nat.cast_sub (by omega)]; norm_num
  let δ : Fin (N_s - 1) → ℝ := fun _ ↦ 1 / ((N_s : ℝ) - 1)
  have hδ_nn : ∀ l, 0 ≤ δ l := fun _ ↦ by dsimp [δ]; rw [hδ_eq]; positivity
  let u : EuclideanSpace ℝ (Fin N_s) := WithLp.toLp 2 (fun _ ↦ 1)
  have hu_pos : 0 < ‖u‖ := by
    rw [norm_pos_iff]; intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N_s) ↦ x.ofLp ⟨0, by omega⟩) h
    simp [u] at h0
  have hu_sq : ‖u‖ ^ 2 = (N_s : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u]
  have hrow_val (i : Fin N_s) :
      ((lambdaDown N_s δ).toEuclideanLin u).ofLp i =
        1 - 1 / (1 + 1 / (m : ℝ)) ^ (i : ℕ) := by
    change ∑ j : Fin N_s, lambdaDown N_s δ i j * 1 = _
    simp_rw [mul_one, lambdaDown_apply]
    have hsum := fBoundary_add_sum_fWeight (N_s := N_s)
      (fun l ↦ (by linarith [hδ_nn l] : 1 + δ l ≠ 0)) i
    have hbd : fBoundary N_s δ i = 1 / (1 + 1 / (m : ℝ)) ^ (i : ℕ) := by
      rw [fBoundary_def]; dsimp [δ]; rw [hδ_eq, Finset.prod_const]
      congr 2
      have hcard : #(Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < (i : ℕ))) =
          (i : ℕ) := by
        rw [← Finset.card_range (i : ℕ)]
        refine Finset.card_bij (fun l _ ↦ (l : ℕ)) (fun l hl ↦ by
          simpa using (Finset.mem_filter.mp hl).2) (fun _ _ _ _ h ↦ Fin.ext h)
          fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hk⟩, rfl⟩
      rw [hcard]
    linarith
  have hrow_ge (i : Fin N_s) (hi : m ≤ 2 * (i : ℕ)) :
      (1 / 3 : ℝ) ≤ ((lambdaDown N_s δ).toEuclideanLin u).ofLp i := by
    rw [hrow_val i]
    have hbern : 1 + ((i : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ (i : ℕ) :=
      one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hmR.le]) (i : ℕ)
    have h1 : 1 / (1 + 1 / (m : ℝ)) ^ (i : ℕ) ≤ 1 / (1 + ((i : ℕ) : ℝ) / (m : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      simpa only [mul_one_div] using hbern
    have him : (m : ℝ) ≤ 2 * ((i : ℕ) : ℝ) := by exact_mod_cast hi
    have h2 : 1 / (1 + ((i : ℕ) : ℝ) / (m : ℝ)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiv : (1 / 2 : ℝ) ≤ ((i : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmR]; linarith
      linarith
    linarith
  let S_hi : Finset (Fin N_s) := Finset.univ.filter fun i : Fin N_s ↦ m ≤ 2 * (i : ℕ)
  have hcard_hi : N_s ≤ 2 * S_hi.card := by
    let S_lo : Finset (Fin N_s) := Finset.univ.filter fun i : Fin N_s ↦ 2 * (i : ℕ) < m
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : S_lo ∪ S_hi = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_lo, S_hi,
        iff_true]
      exact Nat.lt_or_ge (2 * (i : ℕ)) m
    have hsum_card : S_lo.card + S_hi.card = N_s := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hlo_le : S_lo.card ≤ S_hi.card := by
      let f : S_lo → S_hi := fun x ↦ ⟨⟨m - (x.1 : ℕ), by
          have hx_lt : (x.1 : ℕ) < N_s := x.1.isLt
          dsimp [m]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp x.2).2; dsimp; omega⟩⟩
      have hf : Function.Injective f := fun a b h ↦ by
        have hv : m - (a.1 : ℕ) = m - (b.1 : ℕ) := congrArg (fun z : S_hi ↦ (z.1 : ℕ)) h
        have ha := (Finset.mem_filter.mp a.2).2
        have hb := (Finset.mem_filter.mp b.2).2
        exact Subtype.ext (Fin.ext (by omega))
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    omega
  have hnorm_sq : (1 / 5 : ℝ) ^ 2 * ‖u‖ ^ 2 ≤ ‖(lambdaDown N_s δ).toEuclideanLin u‖ ^ 2 := by
    rw [hu_sq, EuclideanSpace.norm_sq_eq]
    have hsub : ∑ i ∈ S_hi, (1 / 3 : ℝ) ^ 2 ≤
        ∑ i : Fin N_s, ‖((lambdaDown N_s δ).toEuclideanLin u).ofLp i‖ ^ 2 := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_hi) fun _ _ _ ↦ sq_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (by norm_num) (hrow_ge i (Finset.mem_filter.mp hi).2) 2
    have hcardR : (N_s : ℝ) ≤ 2 * (S_hi.card : ℝ) := by exact_mod_cast hcard_hi
    calc (1 / 5 : ℝ) ^ 2 * (N_s : ℝ)
        ≤ (S_hi.card : ℝ) * (1 / 3 : ℝ) ^ 2 := by linarith
      _ = ∑ _i ∈ S_hi, (1 / 3 : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ _ := hsub
  have hnorm_le : (1 / 5 : ℝ) * ‖u‖ ≤ ‖(lambdaDown N_s δ).toEuclideanLin u‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by simpa [mul_pow] using hnorm_sq)
  exact le_of_mul_le_mul_right (hnorm_le.trans (Matrix.l2_opNorm_mulVec (lambdaDown N_s δ) u))
    hu_pos

/-- **Failure of strong singular-value zero-clustering for `lambdaTransfer` when `N_r → ∞`**: on
the uniform optical-depth grid `δ_{k,l} = 1 / (N + 1)` with `N_s(N) = N + 2`, even
`N_r(N) = 2 * (N + 1)`, and strictly increasing dimension `N_s(N) * N_r(N)`, every ray block
satisfies `‖Λ_{[k]}‖ ≥ 1 / 5` and `‖Λ_{[k]}‖_{S,2}² ≥ 1 / 25`, so `‖Λ_N‖_{S,2}² ≥ 2(N + 1)/25 → ∞`
and `Λ_N` has at least `2 * (N + 1)` singular values `≥ 1 / 5`, refuting strong singular-value
clustering at `0`. -/
theorem not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr :
    let N_s : ℕ → ℕ := fun N ↦ N + 2
    let N_r : ℕ → ℕ := fun N ↦ 2 * (N + 1)
    let δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ := fun N _ _ ↦ 1 / ((N : ℝ) + 1)
    let L_op : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ :=
      fun N ↦ lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N))
    StrictMono (fun N ↦ N_s N * N_r N) ∧
      (∀ N : ℕ, 2 * ((N : ℝ) + 1) / 25 ≤ Matrix.schattenNorm 2 (L_op N) ^ 2) ∧
      (∀ N, 2 * (N + 1) ≤ Matrix.singularValueCountOut 0 (1 / 5) (L_op N)) ∧
      ¬ Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) L_op 0 := by
  intro N_s N_r δ L_op
  have hd_mono : StrictMono (fun N ↦ N_s N * N_r N) := by
    intro a b hab
    dsimp [N_s, N_r]
    nlinarith
  have hδ_eq (N : ℕ) : (1 / ((N_s N : ℝ) - 1)) = 1 / ((N : ℝ) + 1) := by
    dsimp [N_s]; push_cast; ring
  have hblock_norm (N : ℕ) (k : Fin (N_r N)) :
      (1 / 5 : ℝ) ≤ ‖lambdaRayBlock (N_s N) (N_r N) (δ N) k‖ := by
    have hdown := one_div_five_le_l2_opNorm_lambdaDown_uniform (N_s := N_s N)
      (by dsimp [N_s]; omega)
    have hdown' : (1 / 5 : ℝ) ≤ ‖lambdaDown (N_s N) (δ N k)‖ := by
      simpa only [δ, hδ_eq N] using hdown
    rw [lambdaRayBlock_def]; split_ifs
    · exact hdown'
    · rw [lambdaUp_eq_reindex_rev]
      have hre : ‖Matrix.reindex Fin.revPerm Fin.revPerm
          (lambdaDown (N_s N) (δ N k ∘ Fin.rev))‖ =
          ‖lambdaDown (N_s N) (δ N k ∘ Fin.rev)‖ := by
        rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          LinearEquiv.trans_apply, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
          LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
          Matrix.singularValues_toEuclideanLin_reindex]
      rw [hre, show (δ N k ∘ Fin.rev) = δ N k by rfl]
      exact hdown'
  have hblock_frob (N : ℕ) (k : Fin (N_r N)) :
      (1 / 25 : ℝ) ≤ Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2 := by
    have hle := (hblock_norm N k).trans (Matrix.l2_opNorm_le_schattenNorm two_pos _)
    exact (by norm_num : (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2) ▸
      pow_le_pow_left₀ (by norm_num) hle 2
  have hfrob (N : ℕ) : 2 * ((N : ℝ) + 1) / 25 ≤ Matrix.schattenNorm 2 (L_op N) ^ 2 := by
    dsimp [L_op]
    rw [schattenNorm_two_sq_lambdaTransfer]
    calc 2 * ((N : ℝ) + 1) / 25 = (N_r N : ℝ) * (1 / 25 : ℝ) := by
          dsimp [N_r]; push_cast; ring
      _ = ∑ _k : Fin (N_r N), (1 / 25 : ℝ) := by simp
      _ ≤ ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hblock_frob N k
  have hsv_cnt (N : ℕ) : 2 * (N + 1) ≤ Matrix.singularValueCountOut 0 (1 / 5) (L_op N) := by
    dsimp [L_op]
    rw [lambdaTransfer_eq_reindex_blockDiagonal,
      singularValueCountOut_zero_blockDiagonal _ (by norm_num)]
    calc 2 * (N + 1) = ∑ _k : Fin (N_r N), 1 := by simp [N_r]
      _ ≤ ∑ k : Fin (N_r N), Matrix.singularValueCountOut 0 (1 / 5)
            (lambdaRayBlock (N_s N) (N_r N) (δ N) k) :=
          Finset.sum_le_sum fun k _ ↦
            one_le_singularValueCountOut_of_le_l2_opNorm (by dsimp [N_s]; omega) (hblock_norm N k)
  refine ⟨hd_mono, hfrob, hsv_cnt, ?_⟩
  intro hstrong
  obtain ⟨q, hq⟩ := (Matrix.isStrongSingularValueCluster_iff_forall.mp hstrong) (1 / 5)
    (by norm_num)
  have hq' := hq q
  have hc := hsv_cnt q
  omega

end Main3

/-! ### 2. Theorem 4.8: Global Operator `A_N = I_N - Λ_N Σ_N` -/

section Main4

/-- **Weak singular-value clustering of `globalRTOperator` at `1` for unbounded `γ`**: whenever
`{Λ_N}` is sparsely unbounded, `{Γ_N}` is sparsely unbounded, `N_r → ∞`, and `Φ, w` are uniformly
bounded, `{A_N - I_N} ~_σ 0` (`{Λ_N Σ_N} ~_σ 0`) and `{A_N}` is weakly clustered at `1` in singular
values. -/
theorem isZeroSingularValueDistrib_globalRTOperator_sub_one {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop) (hNr : Tendsto N_r atTop atTop)
    {Λ : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΛ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) Λ)
    (hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)))
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) ∧
      Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
  have hS := isZeroSingularValueDistrib_sigmaScattering hd hNr hM_Φ hM_w hγ_su hΦ hw
  have hprod : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ N * sigmaScattering (γ N) (Φ N) (w N)) :=
    hS.mul_left_of_isSparselyUnbounded hΛ_su
  have hsub : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) := by
    simpa only [globalRTOperator_sub_one] using hprod.neg
  have hw_prod : Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ N * sigmaScattering (γ N) (Φ N) (w N)) 0 :=
    (Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd _).mp hprod
  have hw_A : Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
    simpa only [globalRTOperator_def] using
      Matrix.isWeakSingularValueCluster_one_sub_of_zero hw_prod
  exact ⟨hsub, hw_A⟩

/-- Dual two-sided ideal criterion for weak singular-value clustering of `globalRTOperator` at `1`:
whenever `{Λ_N} ~_σ 0`, `{Γ_N}` is sparsely unbounded, and `Φ, w` are uniformly bounded, `{Σ_N}` is
sparsely unbounded and hence `{A_N - I_N} ~_σ 0` and `{A_N}` is weakly clustered at `1` in singular
values. -/
theorem isZeroSingularValueDistrib_globalRTOperator_sub_one_of_transfer_zero {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop)
    {Λ : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {M_Φ M_w : ℝ} (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΛ_zero : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N) Λ)
    (hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)))
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) ∧
      Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
  have hpsi_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N)
      (fun N ↦ psiMatrix (Φ N) * weightMatrix (N_s N) (w N)) := by
    rw [Matrix.isSparselyUnbounded_iff_rank_add_norm]
    let r : ℝ → ℝ := fun M ↦ if M < M_Φ * M_w then 1 else 0
    refine ⟨r, tendsto_const_nhds.congr' ((eventually_ge_atTop (M_Φ * M_w)).mono fun M hM ↦ by
        simp [r, not_lt.mpr hM]), fun M hM ↦ ⟨0, fun N _ ↦ ?_⟩⟩
    by_cases hlt : M < M_Φ * M_w
    · refine ⟨psiMatrix (Φ N) * weightMatrix (N_s N) (w N), 0, by simp, ?_, by simp [hM.le]⟩
      simp only [r, hlt, ↓reduceIte, one_mul, Nat.cast_mul]
      exact_mod_cast (Matrix.rank_le_height (psiMatrix (Φ N) * weightMatrix (N_s N) (w N))).trans
        (by simp)
    · exact ⟨0, psiMatrix (Φ N) * weightMatrix (N_s N) (w N), by simp, by simp [r, hlt],
        (l2_opNorm_psi_mul_weight_le hM_Φ hM_w (hΦ N) (hw N)).trans (not_lt.mp hlt)⟩
  have hS_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N)
      (fun N ↦ sigmaScattering (γ N) (Φ N) (w N)) := by
    simpa only [sigmaScattering_eq_gammaMatrix_mul] using hγ_su.mul hpsi_su
  have hprod := hΛ_zero.mul_right_of_isSparselyUnbounded hS_su
  have hsub : Matrix.IsZeroSingularValueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) := by
    simpa only [globalRTOperator_sub_one] using hprod.neg
  have hw_prod := (Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd _).mp
    hprod
  have hw_A : Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
    simpa only [globalRTOperator_def] using
      Matrix.isWeakSingularValueCluster_one_sub_of_zero hw_prod
  exact ⟨hsub, hw_A⟩

/-- Weak eigenvalue clustering of `A_N = I_N - Λ_N Σ_N` at `1` (hence `{A_N - I_N} ~_λ 0`) under
bounded `γ, Φ, w`, uniformly bounded `‖Λ_N‖ ≤ C_L`, and `N_r → ∞`. -/
theorem isWeakEigenvalueCluster_globalRTOperator_one_of_bounded {N_s N_r : ℕ → ℕ}
    (hd : Tendsto (fun N ↦ N_s N * N_r N) atTop atTop) (hNr : Tendsto N_r atTop atTop)
    {Λ : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {C_L M_γ M_Φ M_w : ℝ}
    (hC_L : 0 ≤ C_L) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΛ : ∀ N, ‖Λ N‖ ≤ C_L) (hγ : ∀ N i k, |γ N i k| ≤ M_γ)
    (hΦ : ∀ N i k k', |Φ N i k k'| ≤ M_Φ) (hw : ∀ N k, |w N k| ≤ M_w) :
    Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 ∧
      Matrix.IsZeroEigenvalueDistrib (fun N ↦ N_s N * N_r N)
        (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) := by
  have hΛ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) Λ := by
    rw [Matrix.isSparselyUnbounded_iff_rank_add_norm]
    let r : ℝ → ℝ := fun M ↦ if M < C_L then 1 else 0
    refine ⟨r, tendsto_const_nhds.congr' ((eventually_ge_atTop C_L).mono fun M hM ↦ by
        simp [r, not_lt.mpr hM]), fun M hM ↦ ⟨0, fun N _ ↦ ?_⟩⟩
    by_cases hlt : M < C_L
    · refine ⟨Λ N, 0, by simp, ?_, by simp [hM.le]⟩
      simp only [r, hlt, ↓reduceIte, one_mul, Nat.cast_mul]
      exact_mod_cast (Matrix.rank_le_height (Λ N)).trans (by simp)
    · exact ⟨0, Λ N, by simp, by simp [r, hlt], (hΛ N).trans (not_lt.mp hlt)⟩
  have hγ_su : Matrix.IsSparselyUnbounded (fun N ↦ N_s N * N_r N) (fun N ↦ gammaMatrix (γ N)) := by
    rw [Matrix.isSparselyUnbounded_iff_rank_add_norm]
    let r : ℝ → ℝ := fun M ↦ if M < M_γ then 1 else 0
    refine ⟨r, tendsto_const_nhds.congr' ((eventually_ge_atTop M_γ).mono fun M hM ↦ by
        simp [r, not_lt.mpr hM]), fun M hM ↦ ⟨0, fun N _ ↦ ?_⟩⟩
    by_cases hlt : M < M_γ
    · refine ⟨gammaMatrix (γ N), 0, by simp, ?_, by simp [hM.le]⟩
      simp only [r, hlt, ↓reduceIte, one_mul, Nat.cast_mul]
      exact_mod_cast (Matrix.rank_le_height (gammaMatrix (γ N))).trans (by simp)
    · exact ⟨0, gammaMatrix (γ N), by simp, by simp [r, hlt],
        (l2_opNorm_gammaMatrix_le hM_γ (hγ N)).trans (not_lt.mp hlt)⟩
  have hprod_sv : Matrix.IsWeakSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ N * sigmaScattering (γ N) (Φ N) (w N)) 0 := by
    have hS := isZeroSingularValueDistrib_sigmaScattering hd hNr hM_Φ hM_w hγ_su hΦ hw
    exact (Matrix.isZeroSingularValueDistrib_iff_isWeakSingularValueCluster_zero hd _).mp
      (hS.mul_left_of_isSparselyUnbounded hΛ_su)
  have hprod_norm : ∀ᶠ N in atTop,
      ‖Λ N * sigmaScattering (γ N) (Φ N) (w N)‖ ≤ C_L * (M_γ * M_Φ * M_w) :=
    Eventually.of_forall fun N ↦ (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hΛ N) (l2_opNorm_sigmaScattering_le hM_γ hM_Φ hM_w (hγ N) (hΦ N) (hw N))
        (norm_nonneg _) hC_L)
  have hprod_ev : Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ N * sigmaScattering (γ N) (Φ N) (w N)) 0 :=
    Matrix.isWeakEigenvalueCluster_zero_of_isWeakSingularValueCluster_of_norm_le
      hprod_sv hprod_norm
  have hA_ev : Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
    simpa only [globalRTOperator_def] using Matrix.isWeakEigenvalueCluster_one_sub_iff.mpr hprod_ev
  have hsub_ev : Matrix.IsZeroEigenvalueDistrib (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) := by
    rw [Matrix.isZeroEigenvalueDistrib_iff_isWeakEigenvalueCluster_zero hd]
    rw [Matrix.isWeakEigenvalueCluster_def] at hprod_ev ⊢
    intro ε hε
    refine (hprod_ev ε hε).congr fun N ↦ ?_
    have hneg : Matrix.eigenvalueCountOut 0 ε
        (globalRTOperator (Λ N) (sigmaScattering (γ N) (Φ N) (w N)) - 1) =
        Matrix.eigenvalueCountOut 0 ε (Λ N * sigmaScattering (γ N) (Φ N) (w N)) := by
      rw [globalRTOperator_sub_one, show -(Λ N * sigmaScattering (γ N) (Φ N) (w N)) =
          (-1 : ℝ) • (Λ N * sigmaScattering (γ N) (Φ N) (w N)) by simp,
        Matrix.eigenvalueCountOut_def, Matrix.eigenvalueCountOut_def,
        Matrix.eigenvalueMultiset_smul, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine Multiset.countP_congr rfl fun z _ ↦ by simp [dist_zero_right]
    rw [hneg]
  exact ⟨hA_ev, hsub_ev⟩

/-- Weak eigenvalue clustering of `globalRTOperator` at `1` for possibly unbounded `γ` under the
Schatten-`2` growth condition `‖Λ_N Σ_N‖_{S,2}² ≤ (N_s N * N_r N) * r_N` with `r_N → 0`
(`‖Λ_N Σ_N‖_{S,2} = o((N_s N * N_r N)^{1/2})`). -/
theorem isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO {N_s N_r : ℕ → ℕ}
    {Λ : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {S_op : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ᶠ N in atTop,
      Matrix.schattenNorm 2 (Λ N * S_op N) ^ 2 ≤ ((N_s N * N_r N : ℕ) : ℝ) * r N) :
    Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ N) (S_op N)) 1 := by
  have hprod_ev : Matrix.IsWeakEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ N * S_op N) 0 :=
    Matrix.isWeakEigenvalueCluster_zero_of_schattenNorm_littleO two_pos
      (isLittleO_schattenNorm_two_of_sq_le hr hbound)
  simpa only [globalRTOperator_def] using Matrix.isWeakEigenvalueCluster_one_sub_iff.mpr hprod_ev

/-- **Strong singular-value clustering of `globalRTOperator` at `1` under bounded ray-averaged
Schatten `2`-norm**: under uniformly bounded `γ, Φ, w` and uniformly bounded ray-averaged squared
Schatten `2`-norm `(1 / N_r) ∑_k ‖Λ_blocks k‖_{S,2}² ≤ C_L` (with arbitrary `N_s, N_r`),
`A_N = 1 - Λ_N Σ_N` is strongly clustered at `1` in singular values (`{A_N}` admits uniform-rank
perturbations of `I_N` within any operator-norm tolerance `ε > 0`). -/
theorem isStrongSingularValueCluster_globalRTOperator_one_of_avg_schatten_le {N_s N_r : ℕ → ℕ}
    {Λ_space : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {Λ_blocks : ∀ N, Fin (N_r N) → Matrix (Fin (N_s N)) (Fin (N_s N)) ℝ}
    (hΛ : ∀ N (i j : Fin (N_s N)) (k k' : Fin (N_r N)),
      Λ_space N (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks N k i j else 0)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {C_L M_γ M_Φ M_w : ℝ}
    (hC_L : 0 ≤ C_L) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (havg : ∀ᶠ N in atTop,
      (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_blocks N k) ^ 2 ≤ C_L)
    (hγ : ∀ N j k, |γ N j k| ≤ M_γ) (hΦ : ∀ N j k k', |Φ N j k k'| ≤ M_Φ)
    (hw : ∀ N k', |w N k'| ≤ M_w) :
    Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ_space N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
  have hprod : Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ_space N * sigmaScattering (γ N) (Φ N) (w N)) 0 := by
    refine Matrix.isStrongSingularValueCluster_zero_of_schattenNorm_le two_pos
      (C := (M_γ * M_Φ * M_w) * Real.sqrt C_L) ?_
    filter_upwards [havg] with N hN
    refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hC_L]
    exact (schattenNorm_two_sq_transfer_mul_sigmaScattering_le (hΛ N) hM_γ hM_Φ hM_w
      (hγ N) (hΦ N) (hw N)).trans (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
  simpa only [globalRTOperator_def] using Matrix.isStrongSingularValueCluster_one_sub_of_zero hprod

/-- **Strong eigenvalue clustering of `globalRTOperator` at `1` under bounded ray-averaged Schatten
`2`-norm**: under uniformly bounded `γ, Φ, w` and uniformly bounded ray-averaged squared Schatten
`2`-norm `(1 / N_r) ∑_k ‖Λ_blocks k‖_{S,2}² ≤ C_L` (with arbitrary `N_s, N_r`), `A_N = 1 - Λ_N Σ_N`
is strongly clustered at `1` in eigenvalues. -/
theorem isStrongEigenvalueCluster_globalRTOperator_one_of_avg_schatten_le {N_s N_r : ℕ → ℕ}
    {Λ_space : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ}
    {Λ_blocks : ∀ N, Fin (N_r N) → Matrix (Fin (N_s N)) (Fin (N_s N)) ℝ}
    (hΛ : ∀ N (i j : Fin (N_s N)) (k k' : Fin (N_r N)),
      Λ_space N (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then Λ_blocks N k i j else 0)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {C_L M_γ M_Φ M_w : ℝ}
    (hC_L : 0 ≤ C_L) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (havg : ∀ᶠ N in atTop,
      (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_blocks N k) ^ 2 ≤ C_L)
    (hγ : ∀ N j k, |γ N j k| ≤ M_γ) (hΦ : ∀ N j k k', |Φ N j k k'| ≤ M_Φ)
    (hw : ∀ N k', |w N k'| ≤ M_w) :
    Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ globalRTOperator (Λ_space N) (sigmaScattering (γ N) (Φ N) (w N))) 1 := by
  have hprod : Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N)
      (fun N ↦ Λ_space N * sigmaScattering (γ N) (Φ N) (w N)) 0 := by
    refine Matrix.isStrongEigenvalueCluster_zero_of_schattenNorm_le two_pos
      (C := (M_γ * M_Φ * M_w) * Real.sqrt C_L) ?_
    filter_upwards [havg] with N hN
    refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hC_L]
    exact (schattenNorm_two_sq_transfer_mul_sigmaScattering_le (hΛ N) hM_γ hM_Φ hM_w
      (hγ N) (hΦ N) (hw N)).trans (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
  simpa only [globalRTOperator_def] using Matrix.isStrongEigenvalueCluster_one_sub_iff.mpr hprod

/-- **Strong clustering of `globalRTOperator` at `1` under simultaneous 2-parameter refinement**:
whenever `γ, Φ, w` are uniformly bounded and every ray has bounded total optical-depth step sum
`0 ≤ δ N k l` and `(N_s N : ℝ) * δ N k l ≤ T_max`, the coupled global operator
`A_N = globalRTOperator (lambdaTransfer (lambdaRayBlock ... δ)) (sigmaScattering ...)` satisfies
`‖A_N - 1‖_{S,2} ≤ M_γ M_Φ M_w √T_max` and is strongly clustered at `1` in both singular values and
eigenvalues, uniformly across arbitrary `(N_s, N_r)`. -/
theorem isStrongCluster_globalRTOperator_lambdaTransfer_one {N_s N_r : ℕ → ℕ}
    {δ : ∀ N, Fin (N_r N) → Fin (N_s N - 1) → ℝ}
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {T_max M_γ M_Φ M_w : ℝ}
    (hT : 0 ≤ T_max) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hδ : ∀ N k l, 0 ≤ δ N k l ∧ (N_s N : ℝ) * δ N k l ≤ T_max)
    (hγ : ∀ N j k, |γ N j k| ≤ M_γ) (hΦ : ∀ N j k k', |Φ N j k k'| ≤ M_Φ)
    (hw : ∀ N k', |w N k'| ≤ M_w) :
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N)))
        (sigmaScattering (γ N) (Φ N) (w N))
    (∀ N, Matrix.schattenNorm 2 (A N - 1) ≤ M_γ * M_Φ * M_w * Real.sqrt T_max) ∧
      Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 := by
  intro A
  have hΛ_entry (N : ℕ) (i j : Fin (N_s N)) (k k' : Fin (N_r N)) :
      lambdaTransfer (lambdaRayBlock (N_s N) (N_r N) (δ N))
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then lambdaRayBlock (N_s N) (N_r N) (δ N) k i j else 0 :=
    lambdaTransfer_finProdFinEquiv _ i j k k'
  have havg_N (N : ℕ) :
      (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N),
        Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2 ≤ T_max := by
    rcases Nat.eq_zero_or_pos (N_r N) with h0 | hpos
    · simp [h0, hT]
    · have hNrR : (0 : ℝ) < N_r N := Nat.cast_pos.mpr hpos
      rcases Nat.eq_zero_or_pos (N_s N) with hNs0 | hNs_pos
      · have hzero : ∀ k, lambdaRayBlock (N_s N) (N_r N) (δ N) k = 0 := fun k ↦ by
          ext i j; exact Fin.elim0 (hNs0 ▸ i)
        simp [hzero, Matrix.schattenNorm_zero two_pos, hT]
      · have hNsR : (0 : ℝ) < N_s N := Nat.cast_pos.mpr hNs_pos
        have hblock (k : Fin (N_r N)) :
            Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2 ≤ T_max := by
          have hstep : ∀ l, 0 ≤ δ N k l ∧ δ N k l ≤ T_max / (N_s N : ℝ) := fun l ↦
            ⟨(hδ N k l).1, (le_div_iff₀ hNsR).mpr (by linarith [(hδ N k l).2])⟩
          have hs : Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2 ≤
              (N_s N : ℝ) * (T_max / (N_s N : ℝ)) := by
            rw [lambdaRayBlock_def]; split_ifs
            · exact schattenNorm_two_sq_lambdaDown_le (div_nonneg hT hNsR.le) hstep
            · exact schattenNorm_two_sq_lambdaUp_le (div_nonneg hT hNsR.le) hstep
          exact hs.trans_eq (mul_div_cancel₀ T_max hNsR.ne')
        calc (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N),
                Matrix.schattenNorm 2 (lambdaRayBlock (N_s N) (N_r N) (δ N) k) ^ 2
            ≤ (1 / (N_r N : ℝ)) * ∑ _k : Fin (N_r N), T_max :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hblock k) (by positivity)
          _ = T_max := by simp; field_simp [hNrR.ne']
  have hnorm (N : ℕ) :
      Matrix.schattenNorm 2 (A N - 1) ≤ M_γ * M_Φ * M_w * Real.sqrt T_max := by
    refine (sq_le_sq₀ (Matrix.schattenNorm_nonneg 2 _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hT]
    exact (schattenNorm_two_sq_globalRTOperator_sub_one_le (hΛ_entry N) hM_γ hM_Φ hM_w
      (hγ N) (hΦ N) (hw N)).trans (mul_le_mul_of_nonneg_left (havg_N N) (sq_nonneg _))
  exact ⟨hnorm,
    isStrongSingularValueCluster_globalRTOperator_one_of_avg_schatten_le hΛ_entry
      hT hM_γ hM_Φ hM_w (Eventually.of_forall havg_N) hγ hΦ hw,
    isStrongEigenvalueCluster_globalRTOperator_one_of_avg_schatten_le hΛ_entry
      hT hM_γ hM_Φ hM_w (Eventually.of_forall havg_N) hγ hΦ hw⟩

/-- **Strong clustering of `globalRTOperator` at `1` in the multi-dimensional long-characteristics
regime**: under uniformly bounded `γ, Φ, w`, operator-norm-bounded interpolation
`‖T_{RC,k}‖ ≤ C_RC`, `‖T_{CR,k}‖ ≤ C_CR`, and bounded ray-averaged squared Schatten `2`-norm
`(1 / N_r) ∑_k ‖Λ_{R,k}‖_{S,2}² ≤ C_R`, the multi-dimensional global operator
`A_N = globalRTOperator (multiDimTransfer T_RC Λ_R T_CR) (sigmaScattering γ Φ w)` is strongly
clustered at `1` in both singular values and eigenvalues. -/
theorem isStrongCluster_globalRTOperator_multiDimTransfer_one {N_s N_r : ℕ → ℕ}
    {ι : ∀ N, Fin (N_r N) → Type*} [∀ N k, Fintype (ι N k)] [∀ N k, DecidableEq (ι N k)]
    (T_RC : ∀ N k, Matrix (Fin (N_s N)) (ι N k) ℝ)
    (Λ_R : ∀ N k, Matrix (ι N k) (ι N k) ℝ)
    (T_CR : ∀ N k, Matrix (ι N k) (Fin (N_s N)) ℝ)
    {γ : ∀ N, Fin (N_s N) → Fin (N_r N) → ℝ}
    {Φ : ∀ N, Fin (N_s N) → Fin (N_r N) → Fin (N_r N) → ℝ}
    {w : ∀ N, Fin (N_r N) → ℝ} {C_RC C_CR C_R M_γ M_Φ M_w : ℝ}
    (hCR_bd : 0 ≤ C_R)
    (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hTRC : ∀ N k, ‖T_RC N k‖ ≤ C_RC) (hTCR : ∀ N k, ‖T_CR N k‖ ≤ C_CR)
    (havg : ∀ᶠ N in atTop,
      (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2 ≤ C_R)
    (hγ : ∀ N j k, |γ N j k| ≤ M_γ) (hΦ : ∀ N j k k', |Φ N j k k'| ≤ M_Φ)
    (hw : ∀ N k', |w N k'| ≤ M_w) :
    let A : ∀ N, Matrix (Fin (N_s N * N_r N)) (Fin (N_s N * N_r N)) ℝ := fun N ↦
      globalRTOperator (multiDimTransfer (T_RC N) (Λ_R N) (T_CR N))
        (sigmaScattering (γ N) (Φ N) (w N))
    Matrix.IsStrongSingularValueCluster (fun N ↦ N_s N * N_r N) A 1 ∧
      Matrix.IsStrongEigenvalueCluster (fun N ↦ N_s N * N_r N) A 1 := by
  intro A
  let blocks : ∀ N, Fin (N_r N) → Matrix (Fin (N_s N)) (Fin (N_s N)) ℝ := fun N k ↦
    multiDimRayBlock (T_RC N k) (Λ_R N k) (T_CR N k)
  have hΛ_entry (N : ℕ) (i j : Fin (N_s N)) (k k' : Fin (N_r N)) :
      multiDimTransfer (T_RC N) (Λ_R N) (T_CR N)
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        if k = k' then blocks N k i j else 0 :=
    lambdaTransfer_finProdFinEquiv (blocks N) i j k k'
  have havg_blocks : ∀ᶠ N in atTop,
      (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (blocks N k) ^ 2 ≤
        (C_RC * C_CR) ^ 2 * C_R := by
    filter_upwards [havg] with N hN
    have hsum_le : ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (blocks N k) ^ 2 ≤
        (C_RC * C_CR) ^ 2 * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hRC_k : 0 ≤ C_RC := (norm_nonneg _).trans (hTRC N k)
      have h1 : Matrix.schattenNorm 2 (blocks N k) ≤
          (C_RC * C_CR) * Matrix.schattenNorm 2 (Λ_R N k) := by
        refine (schattenNorm_two_multiDimRayBlock_le (T_RC N k) (Λ_R N k) (T_CR N k)).trans ?_
        calc ‖T_RC N k‖ * Matrix.schattenNorm 2 (Λ_R N k) * ‖T_CR N k‖
            ≤ C_RC * Matrix.schattenNorm 2 (Λ_R N k) * C_CR :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hTRC N k) (Matrix.schattenNorm_nonneg 2 _))
                (hTCR N k) (norm_nonneg _) (mul_nonneg hRC_k (Matrix.schattenNorm_nonneg 2 _))
          _ = (C_RC * C_CR) * Matrix.schattenNorm 2 (Λ_R N k) := by ring
      simpa [mul_pow] using pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 2 _) h1 2
    rcases Nat.eq_zero_or_pos (N_r N) with hNr0 | hNr_pos
    · simp [hNr0, mul_nonneg (sq_nonneg _) hCR_bd]
    · calc (1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (blocks N k) ^ 2
          ≤ (1 / (N_r N : ℝ)) *
              ((C_RC * C_CR) ^ 2 * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (C_RC * C_CR) ^ 2 *
              ((1 / (N_r N : ℝ)) * ∑ k : Fin (N_r N), Matrix.schattenNorm 2 (Λ_R N k) ^ 2) := by
            ring
        _ ≤ (C_RC * C_CR) ^ 2 * C_R := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  exact ⟨isStrongSingularValueCluster_globalRTOperator_one_of_avg_schatten_le hΛ_entry
      (mul_nonneg (sq_nonneg _) hCR_bd) hM_γ hM_Φ hM_w havg_blocks hγ hΦ hw,
    isStrongEigenvalueCluster_globalRTOperator_one_of_avg_schatten_le hΛ_entry
      (mul_nonneg (sq_nonneg _) hCR_bd) hM_γ hM_Φ hM_w havg_blocks hγ hΦ hw⟩

/-- Uniform invertibility and condition-number bound for `A = globalRTOperator Λ Σ`: whenever
`‖Λ‖ ≤ C_L`, `|γ| ≤ M_γ`, `|Φ| ≤ M_Φ`, `|w| ≤ M_w`, and `C_L * (M_γ * M_Φ * M_w) ≤ θ < 1`,
`A` is invertible with `‖A‖ ≤ 1 + θ` and `‖A⁻¹‖ ≤ (1 - θ)⁻¹`. -/
theorem isUnit_and_l2_opNorm_inv_le_globalRTOperator {N_s N_r : ℕ}
    {Λ : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ}
    {γ : Fin N_s → Fin N_r → ℝ} {Φ : Fin N_s → Fin N_r → Fin N_r → ℝ} {w : Fin N_r → ℝ}
    {C_L M_γ M_Φ M_w θ : ℝ} (hC_L : 0 ≤ C_L) (hM_γ : 0 ≤ M_γ) (hM_Φ : 0 ≤ M_Φ) (hM_w : 0 ≤ M_w)
    (hΛ : ‖Λ‖ ≤ C_L) (hγ : ∀ j k, |γ j k| ≤ M_γ) (hΦ : ∀ j k k', |Φ j k k'| ≤ M_Φ)
    (hw : ∀ k', |w k'| ≤ M_w) (hθ : C_L * (M_γ * M_Φ * M_w) ≤ θ) (hθ_lt : θ < 1) :
    let A := globalRTOperator Λ (sigmaScattering γ Φ w)
    IsUnit A ∧ ‖A‖ ≤ 1 + θ ∧ ‖A⁻¹‖ ≤ (1 - θ)⁻¹ := by
  intro A
  have hprod : ‖Λ * sigmaScattering γ Φ w‖ ≤ θ :=
    (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hΛ (l2_opNorm_sigmaScattering_le hM_γ hM_Φ hM_w hγ hΦ hw)
        (norm_nonneg _) hC_L).trans hθ)
  have h1A : ‖1 - A‖ ≤ θ := by simpa [A, one_sub_globalRTOperator] using hprod
  have hA1 : ‖A - 1‖ < 1 := by rw [norm_sub_rev]; exact h1A.trans_lt hθ_lt
  refine ⟨Matrix.isUnit_of_l2_opNorm_sub_one_lt_one hA1, ?_,
    Matrix.l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt h1A hθ_lt⟩
  calc ‖A‖ = ‖(1 : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) -
          (Λ * sigmaScattering γ Φ w)‖ := rfl
    _ ≤ ‖(1 : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ)‖ +
          ‖Λ * sigmaScattering γ Φ w‖ := norm_sub_le _ _
    _ ≤ 1 + θ := add_le_add Matrix.l2_opNorm_one_le hprod

end Main4

end Papers.arxiv_2602_21958

end
