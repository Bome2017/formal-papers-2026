module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.AsymptoticNormality
public import Papers.arxiv_2608_00201.EigenGrowth
public import Papers.arxiv_2608_00201.LowerBoundAndErrata

import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Optimal Item Selection under Weighted A-Optimality in MCAT

This module builds on `Papers.«arxiv-2608.00201».R1Conditions`,
`Papers.«arxiv-2608.00201».EigenGrowth`, `Papers.«arxiv-2608.00201».AsymptoticNormality`, and
`Papers.«arxiv-2608.00201».LowerBoundAndErrata` to complete the weighted A-optimality theory under
regime R1 (`AssR1`):

1. **Deterministic plug-in convergence**: `tendsto_avgInfo_and_freq_of_weightedAOpt_of_tendsto`.
2. **Probabilistic eigen-growth and Theorem 4.2 verification (Proposition 1 / Remark 4.4)**:
   `m2pl_r1_weightedAOpt_assEigenGrowth`, `r1_weightedAOpt_verifies_normality_assumptions`, and
   `m2plMLE_normality_r1_of_weightedAOpt`.
3. **Theorem 4.1 (Parts 1 & 3) and asymptotic optimality efficiency ratio**:
   `m2pl_weightedAOpt_empFreq_tendsto_ae`, `m2pl_weightedAOpt_wmse_tendsto_min`, and
   `m2pl_weightedAOpt_limsup_wmse_div_le_one` (covering both first-order locally unbiased
   competitors and unconditional local asymptotic minimax bounds over all adaptive rules and
   estimators).

## Main declarations

- `Papers.«arxiv-2608.00201».tendsto_avgInfo_and_freq_of_weightedAOpt_of_tendsto`.
- `Papers.«arxiv-2608.00201».m2pl_r1_weightedAOpt_assEigenGrowth`,
  `Papers.«arxiv-2608.00201».r1_weightedAOpt_verifies_normality_assumptions`,
  `Papers.«arxiv-2608.00201».m2plMLE_normality_r1_of_weightedAOpt`.
- `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_empFreq_tendsto_ae`,
  `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_wmse_tendsto_min`,
  `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_limsup_wmse_div_le_one`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201`):
- `\label{thm:optimality}` (Parts 1 & 3), `\label{eq:freqlimit}`, `\label{eq:upperbound}`,
  `\label{rem:unbiased}`:
  `Papers.«arxiv-2608.00201».tendsto_avgInfo_and_freq_of_weightedAOpt_of_tendsto`,
  `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_empFreq_tendsto_ae`,
  `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_wmse_tendsto_min`,
  `Papers.«arxiv-2608.00201».m2pl_weightedAOpt_limsup_wmse_div_le_one`.
- `\label{rem:r1-normality-verification}`:
  `Papers.«arxiv-2608.00201».r1_weightedAOpt_verifies_normality_assumptions`,
  `Papers.«arxiv-2608.00201».m2plMLE_normality_r1_of_weightedAOpt`.

## Formalization notes

- Per `Papers.«arxiv-2608.00201».AdaptiveLikelihood` and `Papers.«arxiv-2608.00201».EigenGrowth`,
  weighted A-optimal selection in dimension `d ≥ 2` operates from a full-rank warm-start prefix
  (`IsWeightedAOptFrom`). Because finite-sample unbiasedness on open sets is vacuous, the
  efficiency ratio `m2pl_weightedAOpt_limsup_wmse_div_le_one` compares against first-order locally
  unbiased adaptive competitors (`liminf_wmse_ge_of_firstOrderUnbiased`) and against all adaptive
  rule--estimator pairs via the local asymptotic minimax bound
  (`repaired_thm_optimality_lowerBound_vanTrees`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped BigOperators InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### Deterministic Design and Frequency Convergence under Consistent Plug-in Estimates -/

section ConsistentPlugInConvergence

private lemma mem_convexHull_range_iff_exists_simplex_sum {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : ℕ} (f : Fin M → E) (A : E) :
    A ∈ convexHull ℝ (Set.range f) ↔
      ∃ π : Fin M → ℝ, (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∑ a, π a • f a = A := by
  classical
  constructor
  · intro hA
    rw [mem_convexHull_iff_exists_fintype (R := ℝ)] at hA
    obtain ⟨κ, _, w, z, hw0, hw1, hz, rfl⟩ := hA
    choose idx hidx using fun i : κ ↦ hz i
    let π : Fin M → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = a), w i
    refine ⟨π, fun a ↦ Finset.sum_nonneg fun i _ ↦ hw0 i, ?_, ?_⟩
    · dsimp only [π]
      exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := idx) (fun _ _ ↦ Finset.mem_univ _) w).trans hw1
    · calc ∑ a : Fin M, π a • f a
          = ∑ a : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = a), w i • f a :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul
        _ = ∑ a : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = a), w i • z i :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ by
              rw [← (Finset.mem_filter.mp hi).2, hidx i]
        _ = ∑ i : κ, w i • z i :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := idx) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ w i • z i)
  · rintro ⟨π, hπ0, hπ1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hπ0 a) hπ1
      fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩

private lemma l2_opNorm_inv_le_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : c • (1 : Matrix ι ι ℝ) ≤ A) : ‖A⁻¹‖ ≤ c⁻¹ := by
  have hc1 : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hinv_le : A⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
    have h1 := posDef_inv_le_inv_of_le hc1 hA hle
    have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul, Matrix.one_mul]
    rwa [hinv] at h1
  rw [hA.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : ι := e ⟨0, Fintype.card_pos⟩
  let v : EuclideanSpace ℝ ι := hA.inv.isHermitian.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hA.inv.isHermitian.eigenvectorBasis.norm_eq_one i₀
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hv_norm, one_pow]
  have heig : hA.inv.isHermitian.eigenvalues i₀ =
      hA.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simp [i₀, Matrix.IsHermitian.eigenvalues, e]
  have hquad : v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp) =
      hA.inv.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [← heig, hA.inv.isHermitian.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul,
      hv_dot, mul_one]
  have hle_quad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg, hquad, hv_dot, mul_one] at hle_quad
  exact hle_quad

private lemma abs_trace_weightSqDiag_mul_le {d_I d_N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :
    |(weightSqDiag d_I d_N δ * X).trace| ≤ (Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) * ‖X‖ := by
  have hW_norm : ‖weightSqDiag d_I d_N δ‖ ≤ 1 := by
    rw [weightSqDiag_def, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      cases i <;> simp [Real.norm_of_nonneg hδ0.le, hδ1]
  have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (weightSqDiag d_I d_N δ * X)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg X) hW_norm)) (Nat.cast_nonneg _))

private lemma l2_opNorm_inv_sub_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖B - A‖ * ‖B⁻¹‖ := by
  have hdiff : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.mul_one,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul]
  rw [hdiff]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private lemma m2plItemInfo_conj_eq_vecMulVec {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {M_mat : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hM : M_mat.PosDef)
    (a : Fin M) :
    M_mat⁻¹ * Matrix.vecMulVec (α a).ofLp (α a).ofLp * M_mat⁻¹ =
      Matrix.vecMulVec (M_mat⁻¹ *ᵥ (α a).ofLp) (M_mat⁻¹ *ᵥ (α a).ofLp) := by
  have hsym : (M_mat⁻¹)ᵀ = M_mat⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  ext i k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  calc ∑ s : Fin d_I ⊕ Fin d_N,
        (∑ r : Fin d_I ⊕ Fin d_N, M_mat⁻¹ i r * ((α a).ofLp r * (α a).ofLp s)) * M_mat⁻¹ s k
      = ∑ s : Fin d_I ⊕ Fin d_N,
          (∑ r : Fin d_I ⊕ Fin d_N, M_mat⁻¹ i r * (α a).ofLp r) * (M_mat⁻¹ k s * (α a).ofLp s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsym_sk : M_mat⁻¹ s k = M_mat⁻¹ k s := by simpa using congrFun (congrFun hsym k) s
        rw [hsym_sk, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = (∑ r : Fin d_I ⊕ Fin d_N, M_mat⁻¹ i r * (α a).ofLp r) *
          ∑ s : Fin d_I ⊕ Fin d_N, M_mat⁻¹ k s * (α a).ofLp s :=
        (Finset.mul_sum Finset.univ _ _).symm

private lemma drop_approx_of_posDef {d_I d_N M : ℕ} {δ L K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : 0 < L) (hK : 0 ≤ K)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {t : ℕ} (ht : 1 ≤ t) {M_mat : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM : M_mat.PosDef) (hM_n : ‖M_mat⁻¹‖ ≤ L) (a : Fin M)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (hQ_n : ‖m2plItemInfo α b a θ‖ ≤ K) :
    |((t : ℝ) + 1) * (weightedAOptCriterion δ M_mat⁻¹ -
        weightedAOptCriterion δ (M_mat + (t : ℝ)⁻¹ • m2plItemInfo α b a θ)⁻¹) -
      (weightSqDiag d_I d_N δ * (M_mat⁻¹ * m2plItemInfo α b a θ * M_mat⁻¹)).trace| ≤
      ((1 + (Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) * L * K) *
        ((Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ) * L ^ 2 * K)) / (t : ℝ) := by
  set d : ℝ := (Fintype.card (Fin d_I ⊕ Fin d_N) : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  set S : ℝ := (weightSqDiag d_I d_N δ * (M_mat⁻¹ * m2plItemInfo α b a θ * M_mat⁻¹)).trace
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let w := (t : ℝ)⁻¹ * m2plScalarFisher α b a θ
  have hmat_eq : M_mat + (t : ℝ)⁻¹ • m2plItemInfo α b a θ =
      M_mat + w • Matrix.vecMulVec (α a).ofLp (α a).ofLp := by
    rw [m2plItemInfo_def, smul_smul]
  have hdrop := one_step_weighted_drop δ hM (mul_nonneg (inv_nonneg.mpr ht_pos.le)
    (m2plScalarFisher_nonneg α b a θ)) (α a).ofLp
  rw [← hmat_eq] at hdrop
  let R := (M_mat⁻¹ * m2plItemInfo α b a θ).trace
  have hconj := m2plItemInfo_conj_eq_vecMulVec α hM a
  have hS_tr : S = m2plScalarFisher α b a θ * ((M_mat⁻¹ *ᵥ (α a).ofLp) ⬝ᵥ
      (weightSqDiag d_I d_N δ *ᵥ (M_mat⁻¹ *ᵥ (α a).ofLp))) := by
    dsimp only [S]
    rw [m2plItemInfo_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, hconj, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_comm]
  have hS_eq : w * ((M_mat⁻¹ *ᵥ (α a).ofLp) ⬝ᵥ
      (weightSqDiag d_I d_N δ *ᵥ (M_mat⁻¹ *ᵥ (α a).ofLp))) = (t : ℝ)⁻¹ * S := by
    rw [hS_tr]; dsimp only [w]; ring
  have hR_tr : R = m2plScalarFisher α b a θ * ((α a).ofLp ⬝ᵥ (M_mat⁻¹ *ᵥ (α a).ofLp)) := by
    dsimp only [R]; rw [m2plItemInfo_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have hR_eq : w * ((α a).ofLp ⬝ᵥ (M_mat⁻¹ *ᵥ (α a).ofLp)) = (t : ℝ)⁻¹ * R := by
    rw [hR_tr]; dsimp only [w]; ring
  have hR_nn : 0 ≤ R := by
    rw [hR_tr]; exact mul_nonneg (m2plScalarFisher_nonneg α b a θ)
      (by simpa [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg _)
  have hS_nn : 0 ≤ S := by
    rw [hS_tr]; exact mul_nonneg (m2plScalarFisher_nonneg α b a θ)
      (by simpa [star_trivial] using
        (weightSqDiag_posDef hδ0).posSemidef.dotProduct_mulVec_nonneg (M_mat⁻¹ *ᵥ (α a).ofLp))
  have hR_le : R ≤ d * L * K := by
    have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (M_mat⁻¹ * m2plItemInfo α b a θ)
    rw [Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans
      ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hM_n hQ_n
        (norm_nonneg _) hL.le)) hd_nn).trans_eq (by ring))
  have hS_le : S ≤ d * L ^ 2 * K := by
    have h1 := abs_trace_weightSqDiag_mul_le hδ0 hδ1 (M_mat⁻¹ * m2plItemInfo α b a θ * M_mat⁻¹)
    have h2 : ‖M_mat⁻¹ * m2plItemInfo α b a θ * M_mat⁻¹‖ ≤ L ^ 2 * K :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hM_n hQ_n (norm_nonneg _) hL.le)) hM_n (norm_nonneg _)
        (mul_nonneg hL.le hK)).trans_eq (by ring))
    exact ((le_abs_self _).trans h1).trans
      ((mul_le_mul_of_nonneg_left h2 hd_nn).trans_eq (by ring))
  have hden_pos : 0 < (t : ℝ) + R := add_pos_of_pos_of_nonneg ht_pos hR_nn
  rw [hdrop, hS_eq, hR_eq]
  have hdiff_eq : ((t : ℝ) + 1) * ((t : ℝ)⁻¹ * S / (1 + (t : ℝ)⁻¹ * R)) - S =
      ((1 - R) / ((t : ℝ) + R)) * S := by field_simp [ht_pos.ne', hden_pos.ne']; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg hS_nn, abs_div, abs_of_pos hden_pos]
  have hnum_le : |1 - R| ≤ 1 + d * L * K := by rw [abs_le]; constructor <;> linarith
  have hc1_nn : 0 ≤ 1 + d * L * K :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg hd_nn hL.le) hK)
  have hc2_nn : 0 ≤ (1 + d * L * K) / (t : ℝ) := div_nonneg hc1_nn ht_pos.le
  calc (|1 - R| / ((t : ℝ) + R)) * S ≤ ((1 + d * L * K) / (t : ℝ)) * (d * L ^ 2 * K) :=
        mul_le_mul (div_le_div₀ hc1_nn hnum_le ht_pos (by linarith)) hS_le hS_nn hc2_nn
    _ = ((1 + d * L * K) * (d * L ^ 2 * K)) / (t : ℝ) := by ring

private lemma cesaro_decay_of_step_ineq {g η : ℕ → ℝ} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hg_nn : ∀ t, t₀ ≤ t → 0 ≤ g t)
    (hstep : ∀ t, t₀ ≤ t → (t : ℝ) * g (t + 1) ≤ ((t : ℝ) - 1) * g t + η t)
    (hη_tend : Tendsto η atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun t ↦ ((t : ℝ) - 1) * g t
  have htele : ∀ n, t₀ ≤ n → u n ≤ u t₀ + ∑ t ∈ Finset.Ico t₀ n, η t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hu_succ : u (k + 1) = (k : ℝ) * g (k + 1) := by dsimp only [u]; push_cast; ring
      rw [hu_succ, Finset.sum_Ico_succ_top hk]; linarith [hstep k hk]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hη_tend (ε / 2) (half_pos hε)
  let N : ℕ := max (max t₀ 2) N₀
  have hNt₀ : t₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hNN₀ : N₀ ≤ N := le_max_right _ _
  let C_init : ℝ := u t₀ + ∑ t ∈ Finset.Ico t₀ N, η t
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * max C_init 0 / ε + 1)
  refine ⟨max (N + 1) K, fun n hn ↦ ?_⟩
  have hn_N : N ≤ n := by omega
  have hn_t₀ : t₀ ≤ n := hNt₀.trans hn_N
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hsplit : ∑ t ∈ Finset.Ico t₀ n, η t =
      ∑ t ∈ Finset.Ico t₀ N, η t + ∑ t ∈ Finset.Ico N n, η t :=
    (Finset.sum_Ico_consecutive η hNt₀ hn_N).symm
  have htail : ∑ t ∈ Finset.Ico N n, η t ≤ ((n : ℝ) - (N : ℝ)) * (ε / 2) := by
    have hterm : ∀ t ∈ Finset.Ico N n, η t ≤ ε / 2 := fun t ht ↦ by
      have h1 := hN₀ t (hNN₀.trans (Finset.mem_Ico.mp ht).1)
      rw [Real.dist_eq, sub_zero] at h1; exact (le_abs_self _).trans h1.le
    calc ∑ t ∈ Finset.Ico N n, η t ≤ ∑ _t ∈ Finset.Ico N n, (ε / 2) := Finset.sum_le_sum hterm
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ = ((n : ℝ) - (N : ℝ)) * (ε / 2) := by rw [Nat.cast_sub hn_N]
  have hun : u n ≤ C_init + ((n : ℝ) - (N : ℝ)) * (ε / 2) := by linarith [htele n hn_t₀]
  have hratio : ((n : ℝ) - (N : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hn1_pos]
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (ht₀.trans hNt₀)
    linarith
  have hC_lt : C_init / ((n : ℝ) - 1) < ε / 2 := by
    have hn_gt : 2 * max C_init 0 / ε + 1 < (n : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast (le_max_right _ _).trans hn)
    have hmul : max C_init 0 < (ε / 2) * ((n : ℝ) - 1) := by
      have h1 : 2 * max C_init 0 / ε < (n : ℝ) - 1 := by linarith
      have h2 := (div_lt_iff₀ hε).mp h1; linarith
    exact (div_lt_iff₀ hn1_pos).mpr ((le_max_left C_init 0).trans_lt hmul)
  have hg_lt : g n < ε := by
    have h1 : g n ≤ C_init / ((n : ℝ) - 1) +
        (((n : ℝ) - (N : ℝ)) / ((n : ℝ) - 1)) * (ε / 2) := by
      have hdiv := div_le_div_of_nonneg_right hun hn1_pos.le
      have hu_div : u n / ((n : ℝ) - 1) = g n := by
        dsimp only [u]; field_simp [hn1_pos.ne']
      rw [hu_div] at hdiv
      have hrhs : (C_init + ((n : ℝ) - (N : ℝ)) * (ε / 2)) / ((n : ℝ) - 1) =
          C_init / ((n : ℝ) - 1) + (((n : ℝ) - (N : ℝ)) / ((n : ℝ) - 1)) * (ε / 2) := by ring
      linarith
    have h2 : (((n : ℝ) - (N : ℝ)) / ((n : ℝ) - 1)) * (ε / 2) ≤ ε / 2 :=
      mul_le_of_le_one_left (half_pos hε).le hratio
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn n hn_t₀)]; exact hg_lt

private lemma tendsto_of_weightedAOpt_tendsto_in_convexHull {d_I d_N M : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ)
    (mat : Fin M → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM_star : M_star ∈ convexHull ℝ (Set.range mat) ∧ M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range mat) | A.PosDef} M_star)
    {B : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} {t₀ : ℕ} {c₁ : ℝ}
    (hc₁ : 0 < c₁)
    (hB_mem : ∀ t, t₀ ≤ t → B t ∈ convexHull ℝ (Set.range mat))
    (hB_lo : ∀ t, t₀ ≤ t → c₁ • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ B t)
    (hval : Tendsto (fun t ↦ weightedAOptCriterion δ (B t)⁻¹) atTop
      (𝓝 (weightedAOptCriterion δ M_star⁻¹))) :
    Tendsto B atTop (𝓝 M_star) := by
  classical
  let K : Set (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) := convexHull ℝ (Set.range mat)
  let K₁ : Set (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) :=
    K ∩ {A | c₁ • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ A}
  have hK₁_cpt : IsCompact K₁ :=
    ((Set.finite_range mat).isCompact_convexHull ℝ).inter_right
      (isClosed_le continuous_const continuous_id)
  have hK₁_pd : ∀ A ∈ K₁, A.PosDef := fun A ⟨_, hAle⟩ ↦ by
    simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hc₁).add_posSemidef
      (Matrix.le_iff.mp hAle)
  let Φ_tr : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ → ℝ :=
    fun A ↦ (weightSqDiag d_I d_N δ * A⁻¹).trace
  rw [tendsto_nhds]; intro U hU_open hM_star_U; by_contra hnot_ev
  have hfreq : ∃ᶠ t in atTop, t₀ ≤ t ∧ B t ∉ U := Filter.frequently_atTop.mpr fun N ↦ by
    by_contra hnone; push Not at hnone; apply hnot_ev
    filter_upwards [Filter.eventually_ge_atTop (max N t₀)] with t ht
    exact hnone t ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  let G : Filter ℕ := atTop ⊓ 𝓟 {t : ℕ | t₀ ≤ t ∧ B t ∉ U}
  have _ : G.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have _ : (Filter.map B G).NeBot := Filter.NeBot.map inferInstance B
  have hFG_le : Filter.map B G ≤ 𝓟 (K₁ \ U) :=
    Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Filter.mem_inf_of_right fun t ⟨ht, hU⟩ ↦
      ⟨⟨hB_mem t ht, hB_lo t ht⟩, hU⟩
  obtain ⟨M₀, hM₀_KU, hM₀_cl⟩ := (hK₁_cpt.diff hU_open) (f := Filter.map B G) hFG_le
  have hM₀_pd : M₀.PosDef := hK₁_pd M₀ hM₀_KU.1
  have hΦ_cont : ContinuousAt Φ_tr M₀ := by
    have hinv : ContinuousAt (fun X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ ↦ X⁻¹) M₀ :=
      continuousAt_matrix_inv M₀
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hM₀_pd.det_pos.ne')
    have htr : Continuous (fun X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ ↦
        (weightSqDiag d_I d_N δ * X).trace) := by unfold Matrix.trace; fun_prop
    exact htr.continuousAt.comp hinv
  have hval_cl : ClusterPt (Φ_tr M₀) (Filter.map (fun t ↦ Φ_tr (B t)) G) := by
    simpa [Filter.map_map, Function.comp_def] using hM₀_cl.map hΦ_cont Filter.tendsto_map
  have hval_tr : Tendsto (fun t ↦ Φ_tr (B t)) G (𝓝 (weightedAOptCriterion δ M_star⁻¹)) := by
    have hG_ge : ∀ᶠ t in G, t₀ ≤ t := Filter.mem_inf_of_right fun _ ht ↦ ht.1
    exact (hval.mono_left inf_le_left).congr' (hG_ge.mono fun t ht ↦
      weightedAOptCriterion_eq_trace_mul δ
        (hK₁_pd (B t) ⟨hB_mem t ht, hB_lo t ht⟩).inv.posSemidef)
  have hval_eq : weightedAOptCriterion δ M₀⁻¹ = weightedAOptCriterion δ M_star⁻¹ := by
    have h1 := eq_of_nhds_neBot (hval_cl.mono hval_tr)
    rwa [weightedAOptCriterion_eq_trace_mul δ hM₀_pd.inv.posSemidef]
  have hM₀_eq : M₀ = M_star := by
    by_contra hne
    let Hm := (1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M_star
    have hHm_mem : Hm ∈ K := (convex_convexHull ℝ _) hM₀_KU.1.1 hM_star.1
      (by norm_num) (by norm_num) (by norm_num)
    have hHm_pd : Hm.PosDef := (hM₀_pd.smul (by norm_num)).add (hM_star.2.1.smul (by norm_num))
    have hlt := (strictConvexOn_weightedAOpt_inv hδ0).2 hM₀_pd hM_star.2.1 hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmin : weightedAOptCriterion δ M_star⁻¹ ≤ weightedAOptCriterion δ Hm⁻¹ :=
      isMinOn_iff.mp hM_star.2.2 Hm ⟨hHm_mem, hHm_pd⟩
    simp only [smul_eq_mul] at hlt
    change weightedAOptCriterion δ Hm⁻¹ < _ at hlt
    linarith
  exact hM₀_KU.2 (hM₀_eq ▸ hM_star_U)

private lemma tendsto_freq_of_tendsto_avgInfo {d_I d_N M : ℕ} {δ : ℝ}
    (I_star : Fin M → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM_star_pd : M_star.PosDef)
    (hM_star_min : IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
      {A ∈ convexHull ℝ (Set.range I_star) | A.PosDef} M_star)
    {seq : ℕ → Fin M}
    (havg_tend : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, I_star (seq s))
      atTop (𝓝 M_star))
    {π_star : Fin M → ℝ} (hπ0 : ∀ a, 0 ≤ π_star a) (hπ1 : ∑ a, π_star a = 1)
    (hπ_pd : (∑ a, π_star a • I_star a).PosDef)
    (hπ_uniq : ∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
      (∑ a, π a • I_star a).PosDef →
      weightedAOptCriterion δ (∑ a, π_star a • I_star a)⁻¹ ≤
        weightedAOptCriterion δ (∑ a, π a • I_star a)⁻¹ ∧
      (weightedAOptCriterion δ (∑ a, π_star a • I_star a)⁻¹ =
        weightedAOptCriterion δ (∑ a, π a • I_star a)⁻¹ → π = π_star)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Pi.single (seq s) (1 : ℝ))
      atTop (𝓝 π_star) := by
  classical
  let Δ : Set (Fin M → ℝ) := {π | (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1}
  have hΔ_eq : Δ = (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {π | ∑ a, π a = 1} := by
    ext π; simp only [Δ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · rintro ⟨h0, h1⟩; refine ⟨fun a ↦ ⟨h0 a, ?_⟩, h1⟩
      rw [← h1]; exact Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_univ a)
    · rintro ⟨h01, h1⟩; exact ⟨fun a ↦ (h01 a).1, h1⟩
  have hΔ_cpt : IsCompact Δ := by
    rw [hΔ_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  let π_bar : ℕ → Fin M → ℝ := fun t ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Pi.single (seq s) (1 : ℝ)
  have hπ_bar_mem : ∀ t, 1 ≤ t → π_bar t ∈ Δ := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    refine ⟨fun a ↦ ?_, ?_⟩
    · simp only [π_bar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (Finset.sum_nonneg fun s _ ↦ by
        by_cases h : seq s = a <;> simp [h])
    · simp only [π_bar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]; simp [Nat.card_Icc, ht_pos.ne']
  let avgMat : (Fin M → ℝ) → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    fun π ↦ ∑ a : Fin M, π a • I_star a
  have havgMat_cont : Continuous avgMat := by dsimp only [avgMat]; fun_prop
  have havgMat_bar : ∀ t, 1 ≤ t → avgMat (π_bar t) =
      (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, I_star (seq s) := fun t _ ↦ by
    dsimp only [avgMat, π_bar]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
    congr 1; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ by simp [Pi.single_apply]
  rw [tendsto_nhds]; intro U hU_open hπ_U; by_contra hnot_ev
  have hfreq : ∃ᶠ t in atTop, 1 ≤ t ∧ π_bar t ∉ U := Filter.frequently_atTop.mpr fun N ↦ by
    by_contra hnone; push Not at hnone; apply hnot_ev
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with t ht
    exact hnone t ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
  let G : Filter ℕ := atTop ⊓ 𝓟 {t : ℕ | 1 ≤ t ∧ π_bar t ∉ U}
  have _ : G.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have _ : (Filter.map π_bar G).NeBot := Filter.NeBot.map inferInstance π_bar
  have hFG_le : Filter.map π_bar G ≤ 𝓟 (Δ \ U) :=
    Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Filter.mem_inf_of_right fun t ⟨ht, hU⟩ ↦
      ⟨hπ_bar_mem t ht, hU⟩
  obtain ⟨π₀, hπ₀_mem, hπ₀_cl⟩ := (hΔ_cpt.diff hU_open) (f := Filter.map π_bar G) hFG_le
  have hmat_cl : ClusterPt (avgMat π₀) (Filter.map (fun t ↦ avgMat (π_bar t)) G) := by
    simpa [Filter.map_map, Function.comp_def] using
      hπ₀_cl.map havgMat_cont.continuousAt Filter.tendsto_map
  have hmat_tend : Tendsto (fun t ↦ avgMat (π_bar t)) G (𝓝 M_star) := by
    have hG_ge : ∀ᶠ t in G, 1 ≤ t := Filter.mem_inf_of_right fun _ ht ↦ ht.1
    exact (havg_tend.mono_left inf_le_left).congr' (hG_ge.mono fun t ht ↦ (havgMat_bar t ht).symm)
  have hmat_eq : avgMat π₀ = M_star := eq_of_nhds_neBot (hmat_cl.mono hmat_tend)
  have hπ₀_pd : (avgMat π₀).PosDef := hmat_eq ▸ hM_star_pd
  have hstar_mem : avgMat π_star ∈ {A ∈ convexHull ℝ (Set.range I_star) | A.PosDef} :=
    ⟨(mem_convexHull_range_iff_exists_simplex_sum I_star _).mpr ⟨π_star, hπ0, hπ1, rfl⟩, hπ_pd⟩
  have hle1 : weightedAOptCriterion δ M_star⁻¹ ≤ weightedAOptCriterion δ (avgMat π_star)⁻¹ :=
    hM_star_min hstar_mem
  have hle2 : weightedAOptCriterion δ (avgMat π_star)⁻¹ ≤ weightedAOptCriterion δ (avgMat π₀)⁻¹ :=
    (hπ_uniq π₀ hπ₀_mem.1.1 hπ₀_mem.1.2 hπ₀_pd).1
  have heq_val : weightedAOptCriterion δ (avgMat π_star)⁻¹ =
      weightedAOptCriterion δ (avgMat π₀)⁻¹ := le_antisymm hle2 (by rwa [hmat_eq])
  have hπ₀_eq : π₀ = π_star := (hπ_uniq π₀ hπ₀_mem.1.1 hπ₀_mem.1.2 hπ₀_pd).2 heq_val
  exact hπ₀_mem.2 (hπ₀_eq ▸ hπ_U)

/-- **Deterministic design and frequency convergence under consistent plug-in estimates**:
under `0 < d_I`, `0 < δ ≤ 1`, compact `Θ`, `AssDimension α`, `θ_star ∈ Θ`, and any plug-in sequence
`θ_seq` in `Θ` converging to `θ_star`, any weighted A-optimal sequence `seq` satisfying
`IsWeightedAOptFrom α b δ t₀ seq θ_seq` satisfies:
1. `weightedAOptCriterion δ ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star)⁻¹ →
    weightedAOptCriterion δ M_star⁻¹`,
2. `(t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star → M_star`, and
3. `(t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Pi.single (seq s) (1 : ℝ) → π_star` whenever `π_star` is
   the unique simplex minimizer of `π ↦ weightedAOptCriterion δ (∑ a, π a • I_a(θ_star))⁻¹`
   over full-rank mixtures. -/
theorem tendsto_avgInfo_and_freq_of_weightedAOpt_of_tendsto {d_I d_N M : ℕ} (hdI : 0 < d_I)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ : IsCompact Θ)
    (hdim : AssDimension α) {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hθ_star : θ_star ∈ Θ) {t₀ : ℕ} {seq : ℕ → Fin M}
    {θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hθ_mem : ∀ t, θ_seq t ∈ Θ) (hopt_seq : IsWeightedAOptFrom α b δ t₀ seq θ_seq)
    (htend : Tendsto θ_seq atTop (𝓝 θ_star))
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM_star : M_star ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) ∧
      M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) | A.PosDef} M_star) :
    Tendsto (fun t : ℕ ↦ weightedAOptCriterion δ ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star)⁻¹)
      atTop (𝓝 (weightedAOptCriterion δ M_star⁻¹)) ∧
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star) atTop (𝓝 M_star) ∧
    (∀ π_star : Fin M → ℝ,
      (∀ a, 0 ≤ π_star a) → ∑ a, π_star a = 1 →
      (∑ a, π_star a • m2plItemInfo α b a θ_star).PosDef →
      (∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
        (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
        weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ ≤
          weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ ∧
        (weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ =
          weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ → π = π_star)) →
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, Pi.single (seq s) (1 : ℝ))
        atTop (𝓝 π_star)) := by
  have _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  let G₀ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    (t₀ : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t₀, Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp
  have hG₀_pd : G₀.PosDef := by
    have hpd_cum : (m2plCumInfo α b seq t₀ θ_star).PosDef :=
      m2plCumInfo_posDef_of_posDef hopt_seq.2.1.choose_spec θ_star
    have hspan : Submodule.span ℝ (α '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) = ⊤ :=
      (m2plCumInfo_posDef_iff_span α b seq t₀ θ_star).mp hpd_cum
    have hG₀_eq : G₀ = empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t₀ := rfl
    rw [hG₀_eq, empiricalInfoMatrix_eq_infoMatrix (fun a ↦ (α a).ofLp) seq hopt_seq.1,
      infoMatrix_posDef_iff_span_eq_top, DiscreteDesign.empirical_support]
    let e := WithLp.linearEquiv 2 ℝ (Fin d_I ⊕ Fin d_N → ℝ)
    rw [Finset.coe_image]
    have him : ((fun a ↦ (α a).ofLp) '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) =
        e.toLinearMap '' (α '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) := by
      ext x; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
    rw [him, ← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearEquiv.range e
  obtain ⟨m₁, c_G, hm₁_pos, hc_G_pos, _, hbounds⟩ :=
    m2pl_minEig_lower_bound_of_weightedAOpt hdI hδ0 hδ1 α b hΘ hdim hopt_seq.1 hG₀_pd
  let I_star : Fin M → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    fun a ↦ m2plItemInfo α b a θ_star
  let B : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    fun t ↦ (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star
  let A : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ :=
    fun t ↦ (t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ_seq t)
  have ht₀_ge1 : 1 ≤ t₀ := hopt_seq.1
  have hB_mem : ∀ t, t₀ ≤ t → B t ∈ convexHull ℝ (Set.range I_star) := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (ht₀_ge1.trans ht)
    rw [show B t = ∑ s ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ • I_star (seq s) by
      simp [B, m2plCumInfo_def, Finset.smul_sum, I_star]]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr ht_pos.le)
      (by simp [Nat.card_Icc, ht_pos.ne']) fun s _ ↦ subset_convexHull ℝ _ ⟨seq s, rfl⟩
  let c₁ : ℝ := m₁ * c_G
  have hc₁_pos : 0 < c₁ := mul_pos hm₁_pos hc_G_pos
  have hloewner_ge : ∀ (t : ℕ), t₀ ≤ t → ∀ θ ∈ Θ,
      c₁ • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤
        (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ := fun t ht θ hθ ↦
    smul_one_le_of_minEig_ge ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial _))
      ((hbounds θ_seq seq hθ_mem hopt_seq rfl t ht).2 θ hθ)
  have hB_lo : ∀ t, t₀ ≤ t → c₁ • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ B t :=
    fun t ht ↦ hloewner_ge t ht θ_star hθ_star
  have hA_lo : ∀ t, t₀ ≤ t → c₁ • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤ A t :=
    fun t ht ↦ hloewner_ge t ht (θ_seq t) (hθ_mem t)
  have hB_pd : ∀ t, t₀ ≤ t → (B t).PosDef := fun t ht ↦
    (m2plCumInfo_posDef_of_ge α b seq hopt_seq.2.1.choose_spec t ht θ_star).smul
      (inv_pos.mpr (Nat.cast_pos.mpr (ht₀_ge1.trans ht)))
  have hA_pd : ∀ t, t₀ ≤ t → (A t).PosDef := fun t ht ↦
    (m2plCumInfo_posDef_of_ge α b seq hopt_seq.2.1.choose_spec t ht (θ_seq t)).smul
      (inv_pos.mpr (Nat.cast_pos.mpr (ht₀_ge1.trans ht)))
  let γ : ℝ := max (∑ k : Fin M, ‖α k‖) 1
  have hγ_pos : 0 < γ := by positivity
  have hγ_b : ∀ a, ‖α a‖ ≤ γ := fun a ↦
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)).trans (le_max_left _ _)
  let K : ℝ := γ ^ 2
  have hK_pos : 0 < K := sq_pos_of_pos hγ_pos
  have hI_norm : ∀ a θ, ‖m2plItemInfo α b a θ‖ ≤ K := fun a θ ↦ by
    rw [l2_opNorm_m2plItemInfo]
    exact (mul_le_of_le_one_left (sq_nonneg _)
      ((m2plScalarFisher_le_quarter α b a θ).trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hγ_b a) 2)
  have hB_norm_inv : ∀ t, t₀ ≤ t → ‖(B t)⁻¹‖ ≤ c₁⁻¹ := fun t ht ↦
    l2_opNorm_inv_le_of_smul_one_le (hB_pd t ht) hc₁_pos (hB_lo t ht)
  have hA_norm_inv : ∀ t, t₀ ≤ t → ‖(A t)⁻¹‖ ≤ c₁⁻¹ := fun t ht ↦
    l2_opNorm_inv_le_of_smul_one_le (hA_pd t ht) hc₁_pos (hA_lo t ht)
  let L : ℝ := c₁⁻¹
  have hL_pos : 0 < L := inv_pos.mpr hc₁_pos
  let d : ℝ := Fintype.card (Fin d_I ⊕ Fin d_N)
  have hS_diff : ∀ {M₁ M₂ Q₁ Q₂ : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ},
      M₁.PosDef → M₂.PosDef → ‖M₁⁻¹‖ ≤ L → ‖M₂⁻¹‖ ≤ L → ‖Q₁‖ ≤ K → ‖Q₂‖ ≤ K →
      |(weightSqDiag d_I d_N δ * (M₁⁻¹ * Q₁ * M₁⁻¹)).trace -
          (weightSqDiag d_I d_N δ * (M₂⁻¹ * Q₂ * M₂⁻¹)).trace| ≤
        d * (2 * L ^ 3 * K * ‖M₁ - M₂‖ + L ^ 2 * ‖Q₁ - Q₂‖) := by
    intro M₁ M₂ Q₁ Q₂ hM₁ hM₂ hM₁_n hM₂_n hQ₁_n hQ₂_n
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
    refine (abs_trace_weightSqDiag_mul_le hδ0 hδ1 _).trans (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _))
    have hid : M₁⁻¹ * Q₁ * M₁⁻¹ - M₂⁻¹ * Q₂ * M₂⁻¹ =
        (M₁⁻¹ - M₂⁻¹) * Q₁ * M₁⁻¹ + M₂⁻¹ * (Q₁ - Q₂) * M₁⁻¹ + M₂⁻¹ * Q₂ * (M₁⁻¹ - M₂⁻¹) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hid]
    have hinv_diff : ‖M₁⁻¹ - M₂⁻¹‖ ≤ L ^ 2 * ‖M₁ - M₂‖ := by
      have hb : ‖M₂ - M₁‖ ≤ ‖M₁ - M₂‖ := le_of_eq (norm_sub_rev M₂ M₁)
      exact ((l2_opNorm_inv_sub_inv_le hM₁ hM₂).trans
        (mul_le_mul (mul_le_mul hM₁_n hb (norm_nonneg _) hL_pos.le) hM₂_n
          (norm_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg _)))).trans_eq (by ring)
    have h1 : ‖(M₁⁻¹ - M₂⁻¹) * Q₁ * M₁⁻¹‖ ≤ L ^ 3 * K * ‖M₁ - M₂‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hinv_diff hQ₁_n (norm_nonneg _) (by positivity))) hM₁_n (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    have h2 : ‖M₂⁻¹ * (Q₁ - Q₂) * M₁⁻¹‖ ≤ L ^ 2 * ‖Q₁ - Q₂‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hM₂_n (norm_nonneg _))) hM₁_n (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    have h3 : ‖M₂⁻¹ * Q₂ * (M₁⁻¹ - M₂⁻¹)‖ ≤ L ^ 3 * K * ‖M₁ - M₂‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hM₂_n hQ₂_n (norm_nonneg _) hL_pos.le)) hinv_diff (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    have h12 : ‖(M₁⁻¹ - M₂⁻¹) * Q₁ * M₁⁻¹ + M₂⁻¹ * (Q₁ - Q₂) * M₁⁻¹‖ ≤
        L ^ 3 * K * ‖M₁ - M₂‖ + L ^ 2 * ‖Q₁ - Q₂‖ :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    exact ((norm_add_le _ _).trans (add_le_add h12 h3)).trans (by linarith)
  have hAB_norm : ∀ t, 1 ≤ t → ‖B t - A t‖ ≤ (1 / 4 : ℝ) * γ ^ 3 * ‖θ_seq t - θ_star‖ := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [show B t - A t = (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t,
        (m2plItemInfo α b (seq s) θ_star - m2plItemInfo α b (seq s) (θ_seq t)) by
      dsimp only [B, A]; rw [← smul_sub, m2plCumInfo_def, m2plCumInfo_def, Finset.sum_sub_distrib]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    have hsum : ‖∑ s ∈ Finset.Icc 1 t,
        (m2plItemInfo α b (seq s) θ_star - m2plItemInfo α b (seq s) (θ_seq t))‖ ≤
        (t : ℝ) * ((1 / 4 : ℝ) * γ ^ 3 * ‖θ_seq t - θ_star‖) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s ∈ Finset.Icc 1 t,
          ‖m2plItemInfo α b (seq s) θ_star - m2plItemInfo α b (seq s) (θ_seq t)‖ ≤
            (1 / 4 : ℝ) * γ ^ 3 * ‖θ_seq t - θ_star‖ := fun s _ ↦ by
        refine (l2_opNorm_m2plItemInfo_sub_le α b (seq s) θ_star (θ_seq t)).trans ?_
        rw [norm_sub_rev]; gcongr; exact hγ_b (seq s)
      exact (Finset.sum_le_sum hterm).trans (by simp [Nat.card_Icc])
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ht_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul
  have hI_diff : ∀ t a, ‖I_star a - m2plItemInfo α b a (θ_seq t)‖ ≤
      (1 / 4 : ℝ) * γ ^ 3 * ‖θ_seq t - θ_star‖ := fun t a ↦ by
    refine (l2_opNorm_m2plItemInfo_sub_le α b a θ_star (θ_seq t)).trans ?_
    rw [norm_sub_rev]; gcongr; exact hγ_b a
  let S_fn (M Q : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) : ℝ :=
    (weightSqDiag d_I d_N δ * (M⁻¹ * Q * M⁻¹)).trace
  let C_approx : ℝ := (1 + d * L * K) * (d * L ^ 2 * K)
  let C_pert : ℝ := d * (2 * L ^ 3 * K * ((1 / 4 : ℝ) * γ ^ 3) + L ^ 2 * ((1 / 4 : ℝ) * γ ^ 3))
  let η : ℕ → ℝ := fun t ↦ 2 * C_pert * ‖θ_seq t - θ_star‖ + 3 * C_approx / (t : ℝ)
  let g : ℕ → ℝ := fun t ↦ weightedAOptCriterion δ (B t)⁻¹ - weightedAOptCriterion δ M_star⁻¹
  have hg_nn : ∀ t, t₀ ≤ t → 0 ≤ g t := fun t ht ↦
    sub_nonneg.mpr (hM_star.2.2 ⟨hB_mem t ht, hB_pd t ht⟩)
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 2 * C_pert * ‖θ_seq t - θ_star‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * C_pert)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp htend)
    have h2 : Tendsto (fun t : ℕ ↦ 3 * C_approx / (t : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := 3 * C_approx)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using h1.add h2
  obtain ⟨π_star_ex, hπ_ex0, hπ_ex1, hπ_ex_eq⟩ :=
    (mem_convexHull_range_iff_exists_simplex_sum I_star M_star).mp hM_star.1
  have hstep_ineq : ∀ t, t₀ ≤ t → (t : ℝ) * g (t + 1) ≤ ((t : ℝ) - 1) * g t + η t := by
    intro t ht
    have ht1 : 1 ≤ t := ht₀_ge1.trans ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hB_succ_rel : (((t : ℝ) + 1) / (t : ℝ)) • B (t + 1) =
        B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)) := by
      have hsum : ((t : ℝ) + 1) • B (t + 1) = (t : ℝ) • B t + I_star (seq (t + 1)) := by
        dsimp only [B, I_star]
        rw [smul_smul, show ((t : ℝ) + 1) * ((t + 1 : ℕ) : ℝ)⁻¹ = 1 by
            push_cast; field_simp [ht1_pos.ne'],
          one_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, m2plCumInfo_succ]
      calc (((t : ℝ) + 1) / (t : ℝ)) • B (t + 1)
          = (t : ℝ)⁻¹ • (((t : ℝ) + 1) • B (t + 1)) := by
            rw [div_eq_inv_mul, mul_smul]
        _ = (t : ℝ)⁻¹ • ((t : ℝ) • B t + I_star (seq (t + 1))) := by rw [hsum]
        _ = B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hB_succ_inv : ((t : ℝ) / ((t : ℝ) + 1)) • (B (t + 1))⁻¹ =
        (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹ := by
      rw [← hB_succ_rel]; refine (Matrix.inv_eq_right_inv ?_).symm
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (((t : ℝ) + 1) / (t : ℝ)) *
          ((t : ℝ) / ((t : ℝ) + 1)) = 1 by field_simp [ht_pos.ne', ht1_pos.ne'], one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB_pd (t + 1) (by omega)).det_pos.ne')]
    have hlin_succ : (t : ℝ) * weightedAOptCriterion δ (B (t + 1))⁻¹ =
        ((t : ℝ) + 1) * weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹ := by
      have h1 := congrArg (weightedAOptCriterion δ) hB_succ_inv
      have hpd_lhs : (((t : ℝ) / ((t : ℝ) + 1)) • (B (t + 1))⁻¹).PosDef :=
        (hB_pd (t + 1) (by omega)).inv.smul (div_pos ht_pos ht1_pos)
      rw [weightedAOptCriterion_eq_trace_mul δ hpd_lhs.posSemidef, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul,
        ← weightedAOptCriterion_eq_trace_mul δ (hB_pd (t + 1) (by omega)).inv.posSemidef] at h1
      have hmul := congrArg (((t : ℝ) + 1) * ·) h1
      rw [← mul_assoc, mul_div_cancel₀ _ ht1_pos.ne'] at hmul; exact hmul
    have hS_AB : ∀ a : Fin M,
        |S_fn (B t) (I_star a) - S_fn (A t) (m2plItemInfo α b a (θ_seq t))| ≤
          C_pert * ‖θ_seq t - θ_star‖ := fun a ↦ by
      have h := hS_diff (hB_pd t ht) (hA_pd t ht) (hB_norm_inv t ht) (hA_norm_inv t ht)
        (hI_norm a θ_star) (hI_norm a (θ_seq t))
      have hb1 : 2 * L ^ 3 * K * ‖B t - A t‖ +
            L ^ 2 * ‖I_star a - m2plItemInfo α b a (θ_seq t)‖ ≤
          (2 * L ^ 3 * K * ((1 / 4 : ℝ) * γ ^ 3) + L ^ 2 * ((1 / 4 : ℝ) * γ ^ 3)) *
            ‖θ_seq t - θ_star‖ := by
        have hba := hAB_norm t ht1; have hid := hI_diff t a
        nlinarith [mul_nonneg (pow_nonneg hL_pos.le 3) hK_pos.le, sq_nonneg L]
      exact h.trans ((mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)).trans_eq (by
        dsimp only [C_pert]; ring))
    have hopt_a : ∀ a : Fin M,
        weightedAOptCriterion δ (A t)⁻¹ -
          weightedAOptCriterion δ (A t + (t : ℝ)⁻¹ • m2plItemInfo α b a (θ_seq t))⁻¹ ≤
        weightedAOptCriterion δ (A t)⁻¹ -
          weightedAOptCriterion δ
            (A t + (t : ℝ)⁻¹ • m2plItemInfo α b (seq (t + 1)) (θ_seq t))⁻¹ := by
      intro a; refine sub_le_sub_left ?_ _
      have hst := hopt_seq.2.2 t ht a
      have hAt_eq : m2plCumInfo α b seq t (θ_seq t) = (t : ℝ) • A t := by
        dsimp only [A]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      have hΦ_sc : ∀ c : Fin M,
          weightedAOptCriterion δ
              (m2plCumInfo α b seq t (θ_seq t) + m2plItemInfo α b c (θ_seq t))⁻¹ =
            (t : ℝ)⁻¹ *
              weightedAOptCriterion δ (A t + (t : ℝ)⁻¹ • m2plItemInfo α b c (θ_seq t))⁻¹ :=
        fun c ↦ by
          have hpd_c : (A t + (t : ℝ)⁻¹ • m2plItemInfo α b c (θ_seq t)).PosDef :=
            (hA_pd t ht).add_posSemidef
              ((m2plItemInfo_posSemidef α b c (θ_seq t)).smul (inv_nonneg.mpr ht_pos.le))
          have hsc : (t : ℝ) • (A t + (t : ℝ)⁻¹ • m2plItemInfo α b c (θ_seq t)) =
              m2plCumInfo α b seq t (θ_seq t) + m2plItemInfo α b c (θ_seq t) := by
            rw [smul_add, ← hAt_eq, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
          have hinv_sc : (t : ℝ)⁻¹ • (A t + (t : ℝ)⁻¹ • m2plItemInfo α b c (θ_seq t))⁻¹ =
              (m2plCumInfo α b seq t (θ_seq t) + m2plItemInfo α b c (θ_seq t))⁻¹ := by
            rw [← hsc]; refine (Matrix.inv_eq_right_inv ?_).symm
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd_c.det_pos.ne')]
          rw [← hinv_sc,
            weightedAOptCriterion_eq_trace_mul δ (hpd_c.inv.smul (inv_pos.mpr ht_pos)).posSemidef,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            weightedAOptCriterion_eq_trace_mul δ hpd_c.inv.posSemidef]
      rw [hΦ_sc (seq (t + 1)), hΦ_sc a] at hst
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr ht_pos)).mp hst
    have hdrop_lb : ∀ a : Fin M, S_fn (B t) (I_star a) - η t ≤ ((t : ℝ) + 1) *
        (weightedAOptCriterion δ (B t)⁻¹ -
          weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹) := by
      intro a
      have ha1 := drop_approx_of_posDef hδ0 hδ1 hL_pos hK_pos.le α b ht1 (hA_pd t ht)
        (hA_norm_inv t ht) a (θ_seq t) (hI_norm a (θ_seq t))
      have ha2 := drop_approx_of_posDef hδ0 hδ1 hL_pos hK_pos.le α b ht1 (hB_pd t ht)
        (hB_norm_inv t ht) (seq (t + 1)) θ_star (hI_norm (seq (t + 1)) θ_star)
      have ha3 := drop_approx_of_posDef hδ0 hδ1 hL_pos hK_pos.le α b ht1 (hA_pd t ht)
        (hA_norm_inv t ht) (seq (t + 1)) (θ_seq t) (hI_norm (seq (t + 1)) (θ_seq t))
      have hAopt := mul_le_mul_of_nonneg_left (hopt_a a) ht1_pos.le
      have hS_a := (abs_le.mp (hS_AB a)).2
      have hS_next := (abs_le.mp (hS_AB (seq (t + 1)))).1
      have h1a := (abs_le.mp ha1).1
      have h2a := (abs_le.mp ha2).1
      have h3a := (abs_le.mp ha3).2
      dsimp only [η, S_fn, I_star] at hS_a hS_next ⊢
      have hC_eq : 3 * C_approx / (t : ℝ) = 3 * (C_approx / (t : ℝ)) := mul_div_assoc _ _ _
      rw [hC_eq]
      dsimp only [C_approx, d]
      linarith
    have hdrop_M_star : S_fn (B t) M_star - η t ≤ ((t : ℝ) + 1) *
        (weightedAOptCriterion δ (B t)⁻¹ -
          weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹) := by
      have havg := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
        mul_le_mul_of_nonneg_left (hdrop_lb a) (hπ_ex0 a)
      have hLHS : ∑ a : Fin M, π_star_ex a * (S_fn (B t) (I_star a) - η t) =
          S_fn (B t) M_star - η t := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_ex1, one_mul]
        congr 1; simp only [S_fn, ← hπ_ex_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      have hRHS : ∑ a : Fin M, π_star_ex a * (((t : ℝ) + 1) *
            (weightedAOptCriterion δ (B t)⁻¹ -
              weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹)) =
          ((t : ℝ) + 1) * (weightedAOptCriterion δ (B t)⁻¹ -
            weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹) := by
        rw [← Finset.sum_mul, hπ_ex1, one_mul]
      linarith
    have htan := weightedAOpt_inv_tangent_ineq hδ0.le (hB_pd t ht) hM_star.2.1
    have hB_tr := weightedAOptCriterion_eq_trace_mul δ (hB_pd t ht).inv.posSemidef
    have hsplit_lhs : (t : ℝ) * g (t + 1) = (t : ℝ) * g t +
        weightedAOptCriterion δ (B t)⁻¹ -
        ((t : ℝ) + 1) * (weightedAOptCriterion δ (B t)⁻¹ -
          weightedAOptCriterion δ (B t + (t : ℝ)⁻¹ • I_star (seq (t + 1)))⁻¹) := by
      dsimp only [g]; rw [mul_sub, hlin_succ]; ring
    linarith
  have hg_tend : Tendsto g atTop (𝓝 0) :=
    cesaro_decay_of_step_ineq ht₀_ge1 hg_nn hstep_ineq hη_tend
  have hval_tend : Tendsto (fun t : ℕ ↦ weightedAOptCriterion δ (B t)⁻¹) atTop
      (𝓝 (weightedAOptCriterion δ M_star⁻¹)) := by
    simpa [g] using hg_tend.add_const (weightedAOptCriterion δ M_star⁻¹)
  have hB_tend : Tendsto B atTop (𝓝 M_star) :=
    tendsto_of_weightedAOpt_tendsto_in_convexHull hδ0 I_star hM_star hc₁_pos hB_mem hB_lo hval_tend
  refine ⟨hval_tend, hB_tend, fun π_star hπ0 hπ1 hπ_pd hπ_uniq ↦ ?_⟩
  exact tendsto_freq_of_tendsto_avgInfo I_star hM_star.2.1 hM_star.2.2 hB_tend hπ0 hπ1 hπ_pd hπ_uniq

end ConsistentPlugInConvergence

/-! ### Probabilistic R1 Eigen-Growth, Remark 4.4, and Theorem 4.1(1),(3) -/

section R1OptimalSelection

private lemma posDef_empMat_of_cumInfo_posDef {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {seq : ℕ → Fin M} {t₀ : ℕ} (ht₀ : 1 ≤ t₀) {θ₀ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hpd : (m2plCumInfo α b seq t₀ θ₀).PosDef) :
    ((t₀ : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t₀,
      Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp).PosDef := by
  have hspan : Submodule.span ℝ (α '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) = ⊤ :=
    (m2plCumInfo_posDef_iff_span α b seq t₀ θ₀).mp hpd
  rw [show ((t₀ : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t₀,
      Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp) =
      empiricalInfoMatrix (fun a ↦ (α a).ofLp) seq t₀ from rfl,
    empiricalInfoMatrix_eq_infoMatrix (fun a ↦ (α a).ofLp) seq ht₀,
    infoMatrix_posDef_iff_span_eq_top, DiscreteDesign.empirical_support]
  let e := WithLp.linearEquiv 2 ℝ (Fin d_I ⊕ Fin d_N → ℝ)
  rw [Finset.coe_image]
  have him : ((fun a ↦ (α a).ofLp) '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) =
      e.toLinearMap '' (α '' (seq '' (Finset.Icc 1 t₀ : Set ℕ))) := by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl
  rw [him, ← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearEquiv.range e

/-- **Proposition 1 (Probabilistic R1 eigen-growth from `IsWeightedAOptFrom`)**:
under `0 < d_I`, `0 < δ ≤ 1`, compact `Θ`, `AssDimension α`, `θ_hat t ω ∈ Θ`, and
`∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω)`, `AssEigenGrowth` holds along both
any diverging test-length schedule `T → ∞` and the all-steps schedule `fun t ↦ t + 1`. -/
theorem m2pl_r1_weightedAOpt_assEigenGrowth {Ω : Type*} [MeasurableSpace Ω] {d_I d_N M : ℕ}
    [NeZero d_I] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {P : Measure Ω}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))} (hΘ : IsCompact Θ)
    (hdim : AssDimension α) {t₀ : ℕ} {j : ℕ → Ω → Fin M} {T : ℕ → ℕ}
    (hT_top : Tendsto T atTop atTop)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hθ_mem : ∀ t ω, θ_hat t ω ∈ Θ)
    (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω)) :
    AssEigenGrowth α b P j T θ_hat ∧
      AssEigenGrowth α b P j (fun t ↦ t + 1) θ_hat := by
  classical
  have hdI : 0 < d_I := NeZero.pos d_I
  by_cases hP : P = 0
  · subst hP
    exact ⟨⟨1, one_pos, 0, fun _ _ ↦ by simp⟩, ⟨1, one_pos, 0, fun _ _ ↦ by simp⟩⟩
  have _ : (ae P).NeBot := ae_neBot.mpr hP
  obtain ⟨ω₀, hω₀⟩ := hopt.exists
  have ht₀ : 1 ≤ t₀ := hω₀.1
  let empMat : (Fin t₀ → Fin M) → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := fun p ↦
    (t₀ : ℝ)⁻¹ • ∑ s : Fin t₀, Matrix.vecMulVec (α (p s)).ofLp (α (p s)).ofLp
  have hprefix_eq : ∀ seq : ℕ → Fin M,
      (t₀ : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t₀, Matrix.vecMulVec (α (seq s)).ofLp (α (seq s)).ofLp =
        empMat (fun k : Fin t₀ ↦ seq (k.1 + 1)) := fun seq ↦ by
    congr 1
    refine (Finset.sum_bij (fun (s : Fin t₀) _ ↦ (s : ℕ) + 1)
      (fun s _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) ?_ (fun _ _ ↦ rfl)).symm
    intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hk.1⟩
  let prefixes : Finset (Fin t₀ → Fin M) := Finset.univ.filter fun p ↦ (empMat p).PosDef
  have hω₀_mem : (fun k : Fin t₀ ↦ j (k.1 + 1) ω₀) ∈ prefixes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hprefix_eq (j · ω₀)]
    exact posDef_empMat_of_cumInfo_posDef α b ht₀ hω₀.2.1.choose_spec
  have hbound_ex : ∀ p : prefixes,
      ∃ c_p : ℝ, 0 < c_p ∧ ∀ (θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
        (seq : ℕ → Fin M), (∀ t, θ_seq t ∈ Θ) → IsWeightedAOptFrom α b δ t₀ seq θ_seq →
        (fun k : Fin t₀ ↦ seq (k.1 + 1)) = p.1 → ∀ t, t₀ ≤ t → ∀ θ ∈ Θ,
          c_p ≤ ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
            ⟨Fintype.card (Fin d_I ⊕ Fin d_N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    fun ⟨p, hp⟩ ↦ by
      have hp_pd : (empMat p).PosDef := (Finset.mem_filter.mp hp).2
      obtain ⟨m₁, c_G, hm₁_pos, hcG_pos, _, hbd⟩ :=
        m2pl_minEig_lower_bound_of_weightedAOpt hdI hδ0 hδ1 α b hΘ hdim ht₀ hp_pd
      refine ⟨m₁ * c_G, mul_pos hm₁_pos hcG_pos,
        fun θ_seq seq hθ_mem hseq_opt hp_eq t ht θ hθ ↦ ?_⟩
      exact (hbd θ_seq seq hθ_mem hseq_opt (by rw [hprefix_eq, hp_eq]) t ht).2 θ hθ
  choose c_p hc_p_pos hc_p_bd using hbound_ex
  have hattach_ne : prefixes.attach.Nonempty := ⟨⟨_, hω₀_mem⟩, Finset.mem_attach _ _⟩
  obtain ⟨p_min, _, hp_min_le⟩ := Finset.exists_min_image prefixes.attach c_p hattach_ne
  set c_min : ℝ := c_p p_min
  have hc_min_pos : 0 < c_min := hc_p_pos p_min
  have hc_all : ∀ ω, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω) →
      ∀ t, t₀ ≤ t →
        c_min ≤ ((m2plCumInfo_isHermitian α b (j · ω) t (θ_hat t ω)).smul
          (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
            ⟨Fintype.card (Fin d_I ⊕ Fin d_N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    fun ω hω_opt t ht ↦ by
      let q : Fin t₀ → Fin M := fun k ↦ j (k.1 + 1) ω
      have hq_mem : q ∈ prefixes := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hprefix_eq (j · ω)]
        exact posDef_empMat_of_cumInfo_posDef α b ht₀ hω_opt.2.1.choose_spec
      exact (hp_min_le ⟨q, hq_mem⟩ (Finset.mem_attach _ _)).trans
        (hc_p_bd ⟨q, hq_mem⟩ (θ_hat · ω) (j · ω) (fun s ↦ hθ_mem s ω) hω_opt rfl t ht
          (θ_hat t ω) (hθ_mem t ω))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hT_top.eventually_ge_atTop t₀)
  refine ⟨⟨c_min, hc_min_pos, r₀, fun r hr ↦ hopt.mono fun ω hω_opt ↦
      hc_all ω hω_opt (T r) (hr₀ r hr)⟩,
    ⟨c_min, hc_min_pos, t₀, fun t ht ↦ hopt.mono fun ω hω_opt ↦
      hc_all ω hω_opt (t + 1) (ht.trans (Nat.le_succ t))⟩⟩

private lemma tendsto_inv_smul_m2plCumInfo_of_tendsto_thetaStar {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {seq : ℕ → Fin M} {θ_seq : ℕ → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hθ_tend : Tendsto θ_seq atTop (𝓝 θ_star))
    (hinfo_tend : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star)
      atTop (𝓝 M_star)) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ_seq t)) atTop (𝓝 M_star) := by
  let C_α : ℝ := ∑ k : Fin M, ‖α k‖
  have hα_bdd : ∀ a : Fin M, ‖α a‖ ≤ C_α := fun a ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (α k)) (Finset.mem_univ a)
  have hdiff_zero : Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ_seq t) -
        (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    have hnorm_lim : Tendsto (fun t ↦ ‖θ_seq t - θ_star‖) atTop (𝓝 0) := by
      simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hθ_tend
    have hbound_lim : Tendsto (fun t ↦ (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_seq t - θ_star‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_lim.const_mul ((1 / 4 : ℝ) * C_α ^ 3)
    filter_upwards [(Metric.tendsto_nhds.mp hbound_lim) ε hε, eventually_ge_atTop 1]
      with t ht_bnd ht1
    simp only [Real.dist_eq, Matrix.zero_apply, sub_zero] at ht_bnd ⊢
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hle : |((t : ℝ)⁻¹ • m2plCumInfo α b seq t (θ_seq t) -
        (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ_star) a c| ≤
        (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_seq t - θ_star‖ := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m2plCumInfo_def,
        Matrix.sum_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      calc (t : ℝ)⁻¹ * |∑ s ∈ Finset.Icc 1 t,
            (m2plItemInfo α b (seq s) (θ_seq t) a c - m2plItemInfo α b (seq s) θ_star a c)|
          ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
              |(m2plItemInfo α b (seq s) (θ_seq t) - m2plItemInfo α b (seq s) θ_star) a c| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr ht_pos.le)
        _ ≤ (t : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 t, ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ_seq t - θ_star‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
              (inv_nonneg.mpr ht_pos.le)
            exact (abs_m2plItemInfo_sub_apply_le α b (seq s) (θ_seq t) θ_star a c).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd (seq s)) 3) (by positivity))
                (norm_nonneg _))
        _ = (1 / 4 : ℝ) * C_α ^ 3 * ‖θ_seq t - θ_star‖ := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel,
              ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    exact hle.trans_lt ((le_abs_self _).trans_lt ht_bnd)
  simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hinfo_tend

private lemma r1_weightedAOpt_core
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) :
    AssUniformBounds α b ∧
    AssEigenGrowth α b P j T θ_hat ∧
    ∃ M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ,
      M_star ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) ∧
      M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) | A.PosDef} M_star ∧
      weightedAOptCriterion δ M_star⁻¹ = m2plSimplexOptVal α b δ θ_star ∧
      AssInfoStabilization α b P j T θ_hat M_star ∧
      ∀ᵐ ω ∂P, ∀ π_star : Fin M → ℝ,
        (∀ a, 0 ≤ π_star a) → ∑ a, π_star a = 1 →
        (∑ a, π_star a • m2plItemInfo α b a θ_star).PosDef →
        (∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
          (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
          weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ ≤
            weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ ∧
          (weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ =
            weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ → π = π_star)) →
        Tendsto (fun r ↦ m2plEmpFreq (j · ω) (T r)) atTop (𝓝 π_star) := by
  have hdI : 0 < d_I := NeZero.pos d_I
  let _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  have hUnif : AssUniformBounds α b := assUniformBounds_of_finiteTypes id α b rfl rfl
  obtain ⟨hEigen_T, hEigen_all⟩ := m2pl_r1_weightedAOpt_assEigenGrowth hδ0 hδ1 α b
    hCompact.2.1 hdim hT_top (fun t ω ↦ (hθ_hat_mle t ω).1) hopt
  have hCons_succ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ θ_hat (t + 1) ω) atTop (𝓝 θ_star) :=
    m2plMLE_tendsto_ae_of_eigenGrowth hproc (tendsto_add_atTop_nat 1) (fun t ↦ Nat.succ_pos t)
      hCompact hEigen_all hUnif (fun t ω ↦ hθ_hat_mle (t + 1) ω)
  have hCons_all : ∀ᵐ ω ∂P, Tendsto (fun t ↦ θ_hat t ω) atTop (𝓝 θ_star) :=
    hCons_succ.mono fun ω hω ↦ (tendsto_add_atTop_iff_nat 1).mp hω
  have hsum_pd : (∑ a : Fin M, m2plItemInfo α b a θ_star).PosDef :=
    sum_m2plItemInfo_posDef_of_span α b (assDimension_iff.mp hdim) θ_star
  obtain ⟨M_star, ⟨hM_mem, hM_pd, hM_min, hM_val, _⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ_star hsum_pd
  have hae_det : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • m2plCumInfo α b (j · ω) t (θ_hat t ω)) atTop (𝓝 M_star) ∧
      ∀ π_star : Fin M → ℝ,
        (∀ a, 0 ≤ π_star a) → ∑ a, π_star a = 1 →
        (∑ a, π_star a • m2plItemInfo α b a θ_star).PosDef →
        (∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
          (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
          weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ ≤
            weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ ∧
          (weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ =
            weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ → π = π_star)) →
        Tendsto (fun t : ℕ ↦ m2plEmpFreq (j · ω) t) atTop (𝓝 π_star) := by
    filter_upwards [hopt, hCons_all] with ω hω_opt hω_cons
    obtain ⟨_, hB_tend, hfreq⟩ := tendsto_avgInfo_and_freq_of_weightedAOpt_of_tendsto
      hdI hδ0 hδ1 α b hCompact.2.1 hdim (interior_subset hCompact.2.2.2)
      (fun t ↦ (hθ_hat_mle t ω).1) hω_opt hω_cons ⟨hM_mem, hM_pd, hM_min⟩
    refine ⟨tendsto_inv_smul_m2plCumInfo_of_tendsto_thetaStar α b hω_cons hB_tend,
      fun π_star hπ0 hπ1 hπ_pd hπ_uniq ↦ ?_⟩
    have hf_eq : (fun t : ℕ ↦ (t : ℝ)⁻¹ •
          ∑ s ∈ Finset.Icc 1 t, Pi.single (j s ω) (1 : ℝ)) =
        fun t : ℕ ↦ m2plEmpFreq (j · ω) t := by
      ext t a
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply, m2plEmpFreq_def,
        eq_comm]
    rw [← hf_eq]
    exact hfreq π_star hπ0 hπ1 hπ_pd hπ_uniq
  have hStab : AssInfoStabilization α b P j T θ_hat M_star :=
    ⟨hM_pd, hae_det.mono fun ω hω ↦ hω.1.comp hT_top⟩
  exact ⟨hUnif, hEigen_T, M_star, hM_mem, hM_pd, hM_min, hM_val, hStab,
    hae_det.mono fun ω hω π_star h0 h1 hpd hu ↦ (hω.2 π_star h0 h1 hpd hu).comp hT_top⟩

/-- **Remark 4.4 (`\label{rem:r1-normality-verification}`)**: under R1 (`AssR1`), `AssCompact`,
`AssDimension`, and weighted A-optimal selection `IsWeightedAOptFrom`, all requirements of
Theorem 4.2 (`AssUniformBounds`, `AssEigenGrowth`, and `AssInfoStabilization` at the unique
optimal design matrix `M_star`) hold without requiring uniqueness of the simplex mixture
`π_star`. -/
theorem r1_weightedAOpt_verifies_normality_assumptions
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) :
    (∀ r, T r ≤ J_size r / M) ∧
    AssUniformBounds α b ∧
    AssEigenGrowth α b P j T θ_hat ∧
    ∃! M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ,
      M_star ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) ∧
      M_star.PosDef ∧
      IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
        {A ∈ convexHull ℝ (Set.range fun a ↦ m2plItemInfo α b a θ_star) | A.PosDef} M_star ∧
      weightedAOptCriterion δ M_star⁻¹ = m2plSimplexOptVal α b δ θ_star ∧
      AssInfoStabilization α b P j T θ_hat M_star := by
  let _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, NeZero.pos d_I⟩⟩
  obtain ⟨hUnif, hEigen, M_star, hMm, hMp, hMmin, hMval, hStab, _⟩ :=
    r1_weightedAOpt_core α b hδ0 hδ1 hproc hT_top hCompact hdim hopt hθ_hat_mle
  have hsum_pd := sum_m2plItemInfo_posDef_of_span α b (assDimension_iff.mp hdim) θ_star
  obtain ⟨_, _, huniq⟩ := existsUnique_optimalInfoMatrix_of_spanning
    (fun a : Fin M ↦ m2plItemInfo α b a θ_star) hsum_pd hδ0 hδ1
  refine ⟨fun r ↦ hR1.testLength_le_div r, hUnif, hEigen, M_star,
    ⟨hMm, hMp, hMmin, hMval, hStab⟩, fun B ⟨hBm, hBp, hBmin, _⟩ ↦
      (huniq B ⟨hBm, hBp, hBmin⟩).trans (huniq M_star ⟨hMm, hMp, hMmin⟩).symm⟩

/-- **Remark 4.4 + Theorem 4.2 under R1 weighted A-optimality**:
combines `r1_weightedAOpt_verifies_normality_assumptions` with `m2plMLE_normality_r1` to yield
consistency, asymptotic normality `N(0, M_star⁻¹)`, and asymptotic `WMSE_δ` for every weight
`δ' ∈ (0, 1]`. -/
theorem m2plMLE_normality_r1_of_weightedAOpt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) :
    ∃ M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ,
      M_star.PosDef ∧
      weightedAOptCriterion δ M_star⁻¹ = m2plSimplexOptVal α b δ θ_star ∧
      (∀ r, T r ≤ J_size r / M) ∧
      (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) ∧
      TendstoInDistribution
        (fun r ω ↦ Real.sqrt (T r : ℝ) • (θ_hat (T r) ω - θ_star))
        atTop (id : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
        (fun _ ↦ P) (multivariateGaussian 0 M_star⁻¹) ∧
      (∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 →
        Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ' (fun ω ↦ θ_hat (T r) ω) θ_star)
          atTop (𝓝 (weightedAOptCriterion δ' M_star⁻¹))) := by
  obtain ⟨_, _, hEigen_T, M_star, ⟨_, hMp, _, hMval, hStab⟩, _⟩ :=
    r1_weightedAOpt_verifies_normality_assumptions α b hδ0 hδ1 hR1 hproc hT_top hCompact hdim hopt
      hθ_hat_mle
  obtain ⟨hfeas, hcons, hnorm, hwmse⟩ := m2plMLE_normality_r1 id α b rfl rfl hR1 hproc hT_top
    hT_pos hCompact hEigen_T hStab hθ_hat_meas (fun r ω ↦ hθ_hat_mle (T r) ω)
  exact ⟨M_star, hMp, hMval, hfeas, hcons, hnorm, hwmse⟩

/-- **Theorem 4.1, Part 1 (`\label{thm:optimality}`(1), `\eqref{eq:freqlimit}`)**:
under Assumptions 1 (`AssR1`), 3 (`AssCompact`), and 4 (`AssDimension`), any weighted A-optimal
selection process `IsWeightedAOptFrom` paired with the M2PL MLE admits an injective
operational no-reuse realization into `Fin (J_size r / M) × Fin M` at every stage `r`, and when
the simplex design objective admits a unique minimizer `π_star`, the empirical type frequencies
`m2plEmpFreq (j · ω) (T r)` converge to `π_star` almost surely. -/
theorem m2pl_weightedAOpt_empFreq_tendsto_ae
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω))
    {π_star : Fin M → ℝ} (hπ0 : ∀ a, 0 ≤ π_star a) (hπ1 : ∑ a, π_star a = 1)
    (hπ_pd : (∑ a, π_star a • m2plItemInfo α b a θ_star).PosDef)
    (hπ_uniq : ∀ π : Fin M → ℝ, (∀ a, 0 ≤ π a) → ∑ a, π a = 1 →
      (∑ a, π a • m2plItemInfo α b a θ_star).PosDef →
      weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ ≤
        weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ ∧
      (weightedAOptCriterion δ (∑ a, π_star a • m2plItemInfo α b a θ_star)⁻¹ =
        weightedAOptCriterion δ (∑ a, π a • m2plItemInfo α b a θ_star)⁻¹ → π = π_star)) :
    (∀ r ω, ∃ op : ℕ → Fin (J_size r / M) × Fin M,
      Set.InjOn op (Finset.Icc 1 (T r)) ∧ ∀ s ∈ Finset.Icc 1 (T r), (op s).2 = j s ω) ∧
    (∀ᵐ ω ∂P, Tendsto (fun r ↦ m2plEmpFreq (j · ω) (T r)) atTop (𝓝 π_star)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hfreq⟩ :=
    r1_weightedAOpt_core α b hδ0 hδ1 hproc hT_top hCompact hdim hopt hθ_hat_mle
  exact ⟨fun r ω ↦ exists_injective_operationalItems_of_r1 hR1 r (j · ω),
    hfreq.mono fun ω hω ↦ hω π_star hπ0 hπ1 hπ_pd hπ_uniq⟩

/-- **Theorem 4.1, Part 3 (`\label{thm:optimality}`(3), `\eqref{eq:upperbound}`)**:
under Assumptions 1 (`AssR1`), 3 (`AssCompact`), and 4 (`AssDimension`), the weighted A-optimal
item-selection rule `IsWeightedAOptFrom` paired with the M2PL MLE satisfies
`T r ≤ J_size r / M` and achieves the minimum asymptotic weighted MSE
`lim_{r → ∞} T r * WMSE_δ(θ_hat (T r)) = m2plSimplexOptVal α b δ θ_star` (with no uniqueness
assumption on `π_star`). -/
theorem m2pl_weightedAOpt_wmse_tendsto_min
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) :
    (∀ r, T r ≤ J_size r / M) ∧
    Tendsto (fun r ↦ (T r : ℝ) * m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star)
      atTop (𝓝 (m2plSimplexOptVal α b δ θ_star)) := by
  obtain ⟨M_star, _, hMval, hfeas, _, _, hwmse⟩ :=
    m2plMLE_normality_r1_of_weightedAOpt α b hδ0 hδ1 hR1 hproc hT_top hT_pos hCompact hdim hopt
      hθ_hat_meas hθ_hat_mle
  refine ⟨hfeas, ?_⟩
  simpa only [hMval] using hwmse δ hδ0 hδ1

private lemma limsup_div_le_one_of_tendsto_of_liminf_ge {V_opt : ℝ} (hV : 0 < V_opt)
    {T : ℕ → ℕ} (hT_pos : ∀ r, 1 ≤ T r) {a b : ℕ → ℝ}
    (ha_nn : ∀ r, 0 ≤ a r) (hb_nn : ∀ r, 0 ≤ b r)
    (ha_lim : Tendsto (fun r ↦ (T r : ℝ) * a r) atTop (𝓝 V_opt))
    (hb_liminf : IsCoboundedUnder (· ≥ ·) atTop (fun r ↦ (T r : ℝ) * b r) →
      V_opt ≤ liminf (fun r ↦ (T r : ℝ) * b r) atTop) :
    limsup (fun r ↦ a r / b r) atTop ≤ 1 := by
  have hcob_ratio : IsCoboundedUnder (· ≤ ·) atTop (fun r ↦ a r / b r) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun r ↦
      div_nonneg (ha_nn r) (hb_nn r))⟩
  refine le_iff_forall_pos_le_add.mpr fun ε hε ↦ ?_
  let η : ℝ := ε * V_opt / (2 * (2 + ε))
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < V_opt := by
    have h1 : ε < 2 * (2 + ε) := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (2 + ε))]; nlinarith
  have hratio_le : (V_opt + η) / (V_opt - η) ≤ 1 + ε := by
    rw [div_le_iff₀ (sub_pos.mpr hη_lt)]
    have hid : η = ε * V_opt / (2 * (2 + ε)) := rfl
    have hmul : (V_opt + η) - (1 + ε) * (V_opt - η) = -(ε * V_opt) / 2 := by
      rw [hid]; field_simp [(by positivity : (0 : ℝ) < 2 * (2 + ε)).ne']; ring
    have hneg : -(ε * V_opt) / 2 ≤ 0 := by linarith [mul_pos hε hV]
    linarith
  have hev_a : ∀ᶠ r in atTop, (T r : ℝ) * a r ≤ V_opt + η :=
    ha_lim.eventually (ge_mem_nhds (lt_add_of_pos_right V_opt hη_pos))
  have hev_b : ∀ᶠ r in atTop, V_opt - η ≤ (T r : ℝ) * b r := by
    by_cases hcob : IsCoboundedUnder (· ≥ ·) atTop (fun r ↦ (T r : ℝ) * b r)
    · have hlt : V_opt - η < liminf (fun r ↦ (T r : ℝ) * b r) atTop :=
        (sub_lt_self V_opt hη_pos).trans_le (hb_liminf hcob)
      have hbd : IsBoundedUnder (· ≥ ·) atTop (fun r ↦ (T r : ℝ) * b r) :=
        ⟨0, eventually_map.mpr (Eventually.of_forall fun r ↦
          mul_nonneg (Nat.cast_nonneg _) (hb_nn r))⟩
      exact (eventually_lt_of_lt_liminf hlt hbd).mono fun _ h ↦ h.le
    · rw [IsCoboundedUnder, IsCobounded] at hcob
      push Not at hcob
      obtain ⟨c, hc_ev, hlt⟩ := hcob (V_opt - η)
      exact (eventually_map.mp hc_ev).mono fun r hr ↦ (le_of_lt hlt).trans hr
  refine Filter.limsup_le_of_le hcob_ratio ?_
  filter_upwards [hev_a, hev_b] with r hra hrb
  have hT_p : (0 : ℝ) < (T r : ℝ) := Nat.cast_pos.mpr (hT_pos r)
  have hVb_pos : 0 < V_opt - η := sub_pos.mpr hη_lt
  have hdiv_eq : a r / b r = ((T r : ℝ) * a r) / ((T r : ℝ) * b r) := by
    field_simp [hT_p.ne']
  rw [hdiv_eq]
  exact (div_le_div₀ (add_nonneg hV.le hη_pos.le) hra hVb_pos hrb).trans hratio_le

private lemma continuous_m2plAdaptiveWMSE {d_I d_N M : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → Fin M) (T : ℕ) (δ : ℝ)
    (θ_tilde : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    Continuous (fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_tilde θ) := by
  have heq : (fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_tilde θ) =
      fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
        ⟪θ_tilde y - θ, (weightSqDiag d_I d_N δ).toEuclideanLin (θ_tilde y - θ)⟫_ℝ := by
    ext θ
    have _ := isProbabilityMeasure_m2plAdaptiveLaw α b rule T θ
    rw [m2plWMSE_eq_integral_inner_weightSqDiag, integral_m2plAdaptiveLaw]
    simp [smul_eq_mul]
  rw [heq]
  refine continuous_finsetSum _ fun y _ ↦ ?_
  have hprob_cont : Continuous (fun θ ↦ m2plAdaptiveProb α b rule T θ y) := by
    have hprod : ∀ s : Finset (Fin T), Continuous (fun θ ↦
        ∏ k ∈ s, m2plDensity α b (adaptiveItem rule k y) θ (y k)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (continuous_m2plDensity α b _ (y a)).mul ih
    exact hprod Finset.univ
  exact hprob_cont.mul ((continuous_const.sub continuous_id).inner
    ((weightSqDiag d_I d_N δ).toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id)))

/-- **Asymptotic efficiency ratio (`limsup WMSE_δ(ML) / WMSE_δ(alt) ≤ 1`)**:
under Assumptions 1, 3, and 4, the weighted A-optimal M2PL MLE achieves asymptotic optimality
ratio `≤ 1` both:
1. pointwise at `θ_star` against every first-order locally unbiased adaptive rule and estimator
   `(rule_alt, θ_tilde)`, and
2. unconditionally (with zero unbiasedness assumptions) against every adaptive rule and estimator
   `(rule_alt, θ_tilde)` with respect to local worst-case risk over `Θ ∩ closedBall θ_star η`.
-/
theorem m2pl_weightedAOpt_limsup_wmse_div_le_one
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → Fin M} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hdim : AssDimension α)
    {t₀ : ℕ} (hopt : ∀ᵐ ω ∂P, IsWeightedAOptFrom α b δ t₀ (j · ω) (θ_hat · ω))
    (hθ_hat_meas : ∀ r, Measurable (θ_hat (T r)))
    (hθ_hat_mle : ∀ t ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) t (θ_hat t ω)) :
    (∀ (rule_alt : (r : ℕ) → (k : ℕ) → (Fin k → Bool) → Fin M)
      (θ_tilde : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)),
      Tendsto (fun r ↦ fderiv ℝ
        (fun θ ↦ ∫ y, θ_tilde r y ∂(m2plAdaptiveLaw α b (rule_alt r) (T r) θ)) θ_star)
        atTop (𝓝 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))) →
      limsup (fun r ↦ m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star /
        m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ_star) δ (θ_tilde r) θ_star)
        atTop ≤ 1) ∧
    (∀ (rule_alt : (r : ℕ) → (k : ℕ) → (Fin k → Bool) → Fin M)
      (θ_tilde : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
      {η : ℝ}, 0 < η →
      limsup (fun r ↦ m2plWMSE P δ (fun ω ↦ θ_hat (T r) ω) θ_star /
        sSup ((fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η)))
        atTop ≤ 1) := by
  have hdI : 0 < d_I := NeZero.pos d_I
  let _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  have hsum_pd := sum_m2plItemInfo_posDef_of_span α b (assDimension_iff.mp hdim) θ_star
  have hV_pos : 0 < m2plSimplexOptVal α b δ θ_star :=
    m2plSimplexOptVal_pos α b hδ0 hδ1 θ_star hsum_pd
  have hml_lim := (m2pl_weightedAOpt_wmse_tendsto_min α b hδ0 hδ1 hR1 hproc hT_top hT_pos
    hCompact hdim hopt hθ_hat_meas hθ_hat_mle).2
  constructor
  · intro rule_alt θ_tilde hderiv
    exact limsup_div_le_one_of_tendsto_of_liminf_ge hV_pos hT_pos
      (fun r ↦ m2plWMSE_nonneg P hδ0.le _ _)
      (fun r ↦ by
        have _ := isProbabilityMeasure_m2plAdaptiveLaw α b (rule_alt r) (T r) θ_star
        exact m2plWMSE_nonneg _ hδ0.le _ _)
      hml_lim
      (fun hcob ↦ liminf_wmse_ge_of_firstOrderUnbiased hdI α b (assDimension_iff.mp hdim) hδ0 hδ1
        θ_star hT_top rule_alt θ_tilde hderiv hcob)
  · intro rule_alt θ_tilde η hη
    have hbdd : ∀ r, BddAbove ((fun θ ↦
        m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η)) := fun r ↦
      ((isCompact_closedBall θ_star η).image
        (continuous_m2plAdaptiveWMSE α b (rule_alt r) (T r) δ (θ_tilde r))).bddAbove.mono
          (Set.image_mono Set.inter_subset_right)
    have hsSup_eq : ∀ r, (T r : ℝ) * sSup ((fun θ ↦
        m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η)) =
        sSup ((fun θ ↦ (T r : ℝ) *
          m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
            (Θ ∩ Metric.closedBall θ_star η)) := fun r ↦ by
      have hne : ((fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ
          (θ_tilde r) θ) '' (Θ ∩ Metric.closedBall θ_star η)).Nonempty :=
        ⟨_, ⟨θ_star, ⟨interior_subset hCompact.2.2.2,
          Metric.mem_closedBall_self hη.le⟩, rfl⟩⟩
      have hT_nn : (0 : ℝ) ≤ (T r : ℝ) := Nat.cast_nonneg _
      have him : (fun x ↦ (T r : ℝ) * x) '' ((fun θ ↦
            m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
              (Θ ∩ Metric.closedBall θ_star η)) =
          (fun θ ↦ (T r : ℝ) *
            m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
              (Θ ∩ Metric.closedBall θ_star η) := by
        ext z; simp [Set.mem_image]
      rw [← him]
      exact (Monotone.map_csSup_of_continuousAt (f := fun x ↦ (T r : ℝ) * x)
        (continuous_const_mul _).continuousAt (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hT_nn)
        hne (hbdd r))
    have hsSup_nn : ∀ r, 0 ≤ sSup ((fun θ ↦
        m2plWMSE (m2plAdaptiveLaw α b (rule_alt r) (T r) θ) δ (θ_tilde r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η)) := fun r ↦ by
      have _ := isProbabilityMeasure_m2plAdaptiveLaw α b (rule_alt r) (T r) θ_star
      exact (m2plWMSE_nonneg _ hδ0.le _ _).trans (le_csSup (hbdd r) ⟨θ_star,
        ⟨interior_subset hCompact.2.2.2, Metric.mem_closedBall_self hη.le⟩, rfl⟩)
    refine limsup_div_le_one_of_tendsto_of_liminf_ge hV_pos hT_pos
      (fun r ↦ m2plWMSE_nonneg P hδ0.le _ _) hsSup_nn hml_lim fun hcob ↦ ?_
    simp_rw [hsSup_eq] at hcob ⊢
    exact repaired_thm_optimality_lowerBound_vanTrees hdI α b hCompact.2.2.2
      (assDimension_iff.mp hdim) hδ0 hδ1 hT_top rule_alt θ_tilde hη hcob

end R1OptimalSelection

end Papers.arxiv_2608_00201
