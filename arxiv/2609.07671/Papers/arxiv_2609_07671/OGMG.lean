module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.SimplexProblem

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences
import Papers.arxiv_2609_07671.DualPeps
import Papers.arxiv_2609_07671.MMatrixFactor
import Papers.arxiv_2609_07671.MMatrixInverseBound
import Papers.arxiv_2609_07671.PrimalPep
import Papers.arxiv_2609_07671.StrongDuality

/-!
# Uniqueness and Minimax Optimality of OGM-G

Formalizes reversed `TC` (`lem:ogmg-TC`), `W`-elimination (`lem:ogmg-eliminate-W`), reversed
simplex projection (`lem:ogmg-TC-projection`), limiting factor uniqueness
(`prop:ogmg-limiting-factors`, `app:limiting-factors`), H-dual completion
(`subsec:discovering-ogmg`), and minimax optimality/uniqueness (`thm:subopttograd`) for
`arXiv:2609.07671` under standard Lean axioms.

## Main declarations

* `IsOGMGAdmissibleFactors`, `IsOGMGTCFeasible`, `ogmg_tc_reformulation`, `ogmg_eliminate_W`,
  `ogmg_eliminate_W_unique`, `ogmgFactorCStar`, `ogmgFactorTStar`, `ogmg_tc_projection`,
  `ogmg_tc_projection_eq`, `tendsto_ogmgFactors_of_tendsto_rate`, `ogmg_hDual_completion`,
  `ogmgMatrix_tc_feasible`, `worstCaseSuboptToGrad_ogmgMatrix`, `minimaxSuboptToGrad_eq_ogmRate`,
  `worstCaseSuboptToGrad_eq_minimax_iff_eq_ogmgMatrix`, `minimaxSuboptToGrad_isTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set Filter Asymptotics

private abbrev SqMat (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ

/-! ### 1. Reversed `TC` reformulation -/

section TCReformulation

/-- Admissibility constraints on `(T, C)` in `eq:ogmg-TC-problem`. -/
def IsOGMGAdmissibleFactors {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧ T 0 0 = 1 ∧
  C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
  C.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 ∧ HasNonposOffDiag (T * C) ∧
  (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j)
theorem isOGMGAdmissibleFactors_def {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsOGMGAdmissibleFactors T C ↔
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧ T 0 0 = 1 ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
      C.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 ∧ HasNonposOffDiag (T * C) ∧
      (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j) := by rfl

/-- Joint feasibility of `(W, T, C, r)` in `eq:ogmg-TC-problem`. -/
def IsOGMGTCFeasible {N : ℕ} (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  W.IsUnitLowerTriangular ∧ IsOGMGAdmissibleFactors T C ∧
  (symMatrix (T * C * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
    (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))).PosSemidef ∧ 0 < r
theorem isOGMGTCFeasible_def {N : ℕ} (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsOGMGTCFeasible W T C r ↔ W.IsUnitLowerTriangular ∧ IsOGMGAdmissibleFactors T C ∧
      (symMatrix (T * C * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))).PosSemidef ∧
      0 < r := Iff.rfl

private lemma mulVec_stdBasis_zero_of_isUpperTriangular {N : ℕ} {T : SqMat N}
    (hTu : T.IsUpperTriangular) (hT00 : T 0 0 = 1) : T.mulVec (stdBasis 0) = stdBasis 0 := by
  ext i; rw [mulVec, dotProduct_stdBasis_right]; by_cases hi : i = 0
  · subst hi; simp [hT00]
  · rw [hTu (Fin.pos_iff_ne_zero.mpr hi), stdBasis_apply_ne hi]
private lemma IsOGMGAdmissibleFactors.mul_mulVec_onesVec {N : ℕ} {T C : SqMat N}
    (h : IsOGMGAdmissibleFactors T C) : (T * C).mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
  rcases h with ⟨hTu, _, _, hT00, _, _, hCRow, _, _⟩
  rw [← mulVec_mulVec, hCRow]; exact mulVec_stdBasis_zero_of_isUpperTriangular hTu hT00
private lemma IsOGMGAdmissibleFactors.isRowColSumNonneg_mul {N : ℕ} {T C : SqMat N}
    (h : IsOGMGAdmissibleFactors T C) : IsRowColSumNonneg (T * C) := by
  have hRow := h.mul_mulVec_onesVec; rcases h with ⟨_, _, _, _, _, _, _, _, hCol⟩
  rw [isRowColSumNonneg_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := congrFun hRow i; rw [mulVec_onesVec] at hi; rw [hi, stdBasis_apply]
    by_cases h0 : i = 0 <;> simp [h0]
  · have hj := hCol j; rwa [← transpose_mul, transpose_mulVec_onesVec] at hj
private lemma IsOGMGAdmissibleFactors.transpose_mulVec_onesVec_nonneg {N : ℕ} {T C : SqMat N}
    (h : IsOGMGAdmissibleFactors T C) (j : Fin (N + 1)) :
    0 ≤ (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j := by
  rcases h with ⟨_, _, _, _, hCu, hCn, _, _, hCol⟩
  have hCinv := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
  have hid : (C⁻¹)ᵀ * (Cᵀ * Tᵀ) = Tᵀ := by
    rw [← Matrix.mul_assoc, ← transpose_mul, hCu.mul_inv, transpose_one, Matrix.one_mul]
  rw [show (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j =
      (((C⁻¹)ᵀ).mulVec ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1))))) j by rw [mulVec_mulVec, hid],
    mulVec, dotProduct]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCinv k j) (hCol k)
private lemma IsOGMGAdmissibleFactors.col_eq_zero {N : ℕ} {T C : SqMat N}
    (h : IsOGMGAdmissibleFactors T C) {k : Fin (N + 1)} (hk : T k k = 0) (i : Fin (N + 1)) :
    T i k = 0 := col_eq_zero_of_diag_eq_zero h.1 h.2.2.1 (h.transpose_mulVec_onesVec_nonneg k) hk i
private lemma grad_dual_lmi_eq_smul_tc_lmi {N : ℕ} (W T C : SqMat N) {r : ℝ} (hr : r ≠ 0) :
    -symMatrix ((-r • (Cᵀ * Tᵀ))ᵀ * W) - (r / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) =
      r • (symMatrix (T * C * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
  rw [show (-r • (Cᵀ * Tᵀ))ᵀ = (-r) • (T * C) by
    rw [transpose_smul, transpose_mul, transpose_transpose, transpose_transpose]]
  ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_mul_assoc,
    symMatrix_apply, smul_eq_mul]; field_simp [hr]; ring

/-- Any positive compact dual PEP solution `(Λ, r)` for unit lower triangular `W` factors via
`-r⁻¹ • Λᵀ = T * C` into `IsOGMGTCFeasible W T C r` (`lem:ogmg-TC`). -/
theorem IsGradDualPEPFeasible.exists_ogmgTCFeasible {N : ℕ}
    {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsGradDualPEPFeasible W Λ r) (hW : W.IsUnitLowerTriangular) (hr : 0 < r) :
    ∃ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, -r⁻¹ • Λᵀ = T * C ∧ IsOGMGTCFeasible W T C r := by
  rw [isGradDualPEPFeasible_def] at h; rcases h with ⟨hOffΛ, hRowΛ, hColΛ, hPSDΛ⟩
  let A : SqMat N := -r⁻¹ • Λᵀ
  have hOffA : HasNonposOffDiag A := hasNonposOffDiag_iff.mpr fun i j hij ↦ by
    simp only [A, Matrix.smul_apply, transpose_apply, smul_eq_mul]
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) (hOffΛ j i (Ne.symm hij))]
  have hRowA : A.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
    dsimp only [A]; rw [smul_mulVec, hColΛ, smul_smul]; ext i
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr.ne']
  have hSumA : IsRowColSumNonneg A := by
    rw [isRowColSumNonneg_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hRowA i; rw [mulVec_onesVec] at hi; rw [hi, stdBasis_apply]
      by_cases h0 : i = 0 <;> simp [h0]
    · rw [← transpose_mulVec_onesVec, show Aᵀ = -r⁻¹ • Λ by
        dsimp only [A]; rw [transpose_smul, transpose_transpose], smul_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (hRowΛ j)]
  obtain ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, _, _, hCRow, hT00⟩ :=
    exists_upper_unitLower_factorization_of_rowSum_eq_e0 hOffA hSumA hRowA
  have hΛ : Λ = -r • (Cᵀ * Tᵀ) := by
    have hΛT : Λᵀ = (-r) • (T * C) := by
      rw [← hEq]; ext i j; simp only [A, Matrix.smul_apply, smul_eq_mul]; field_simp [hr.ne']
    simpa only [transpose_transpose, transpose_smul, transpose_mul] using congrArg transpose hΛT
  have hColTC : ∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    rw [show Cᵀ * Tᵀ = Aᵀ by rw [hEq, transpose_mul], transpose_mulVec_onesVec]
    exact (isRowColSumNonneg_iff.mp hSumA).2 j
  rw [hΛ, grad_dual_lmi_eq_smul_tc_lmi W T C hr.ne'] at hPSDΛ
  have hPSD := hPSDΛ.smul (inv_nonneg.mpr hr.le)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hPSD
  exact ⟨T, C, hEq, hW, ⟨hTu, hTd, hTn, hT00, hCu, hCn, hCRow, hEq ▸ hOffA, hColTC⟩, hPSD, hr⟩

/-- Any feasible `(W, T, C, r)` in `IsOGMGTCFeasible` yields `IsGradDualPEPFeasible`
(`lem:ogmg-TC`). -/
theorem IsOGMGTCFeasible.isGradDualPEPFeasible {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMGTCFeasible W T C r) :
    IsGradDualPEPFeasible W (-r • (Cᵀ * Tᵀ)) r := by
  rcases h with ⟨_, hAdm, hPSD, hr⟩; have hTC_row := hAdm.mul_mulVec_onesVec
  rcases hAdm with ⟨_, _, _, _, _, _, _, hOffTC, hColTC⟩
  rw [isGradDualPEPFeasible_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hji := (hasNonposOffDiag_iff.mp hOffTC) j i (Ne.symm hij)
    rw [Matrix.smul_apply, smul_eq_mul, show (Cᵀ * Tᵀ) i j = (T * C) j i by
      rw [← transpose_mul, transpose_apply]]; nlinarith [hr.le]
  · rw [smul_mulVec]; simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hr.le, hColTC i]
  · rw [show (-r • (Cᵀ * Tᵀ))ᵀ = (-r) • (T * C) by
      rw [transpose_smul, transpose_mul, transpose_transpose, transpose_transpose], smul_mulVec,
      hTC_row]
  · rw [grad_dual_lmi_eq_smul_tc_lmi W T C hr.ne']; exact hPSD.smul hr.le

/-- Reversed `TC` reformulation of the minimax suboptimality-to-gradient rate (`lem:ogmg-TC`). -/
theorem ogmg_tc_reformulation {N d : ℕ} (hd : N + 2 ≤ d) : minimaxSuboptToGrad N d =
    sInf {r : ℝ | ∃ W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, IsOGMGTCFeasible W T C r} := by
  rw [minimaxSuboptToGrad_eq_sInf_dual hd]; congr 1; ext r; constructor
  · rintro ⟨hr, W, hW, Λ, hFeas⟩
    obtain ⟨T, C, _, hTC⟩ := hFeas.exists_ogmgTCFeasible (mem_fixedStepMethods_iff.mp hW) hr
    exact ⟨W, T, C, hTC⟩
  · rintro ⟨W, T, C, hTC⟩; exact ⟨hTC.2.2.2, W, mem_fixedStepMethods_iff.mpr hTC.1,
      -r • (Cᵀ * Tᵀ), hTC.isGradDualPEPFeasible⟩

end TCReformulation

/-! ### 2. Eliminating `W` -/

section EliminateW

private noncomputable def forwardSolveUpperTranspose {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  if k < i then 0 else if k = i then (T i i)⁻¹ else if T k k = 0 then 0
  else -(T k k)⁻¹ * ∑ j ∈ (Finset.Iio k).attach, T j.1 k * forwardSolveUpperTranspose T i j.1
termination_by k.1
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp j.2)
private lemma forwardSolveUpperTranspose_of_lt {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    {i k : Fin n} (hki : k < i) : forwardSolveUpperTranspose T i k = 0 := by
  rw [forwardSolveUpperTranspose]; simp [hki]
private lemma forwardSolveUpperTranspose_self {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    forwardSolveUpperTranspose T i i = (T i i)⁻¹ := by rw [forwardSolveUpperTranspose]; simp
private lemma transpose_mulVec_forwardSolveUpperTranspose {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hCol0 : ∀ k, T k k = 0 → ∀ m, T m k = 0)
    {i : Fin n} (hTi : 0 < T i i) : Tᵀ.mulVec (forwardSolveUpperTranspose T i) = stdBasis i := by
  ext k; have hflt : Finset.univ.filter (· < k) = Finset.Iio k := by ext j; simp
  have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j < k),
      Tᵀ k j * forwardSolveUpperTranspose T i j = T k k * forwardSolveUpperTranspose T i k := by
    rw [Finset.sum_eq_single k]; · simp [transpose_apply]
    · intro j hj hjk; rw [transpose_apply, hTu (lt_of_le_of_ne
        (not_lt.mp (Finset.mem_filter.mp hj).2) (Ne.symm hjk)), zero_mul]
    · intro hk; exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩)).elim
  have hrow : (Tᵀ.mulVec (forwardSolveUpperTranspose T i)) k =
      (∑ j ∈ Finset.Iio k, T j k * forwardSolveUpperTranspose T i j) +
        T k k * forwardSolveUpperTranspose T i k := by
    rw [mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := (· < k)), hflt, hge]; simp [transpose_apply]
  rw [hrow]; rcases lt_trichotomy k i with hki | rfl | hik
  · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [forwardSolveUpperTranspose_of_lt T ((Finset.mem_Iio.mp hj).trans hki), mul_zero],
      forwardSolveUpperTranspose_of_lt T hki, mul_zero, add_zero, stdBasis_apply_ne hki.ne]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [forwardSolveUpperTranspose_of_lt T (Finset.mem_Iio.mp hj), mul_zero],
      zero_add, forwardSolveUpperTranspose_self, mul_inv_cancel₀ hTi.ne', stdBasis_apply_same]
  · rw [stdBasis_apply_ne hik.ne']; by_cases hkk : T k k = 0
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [hCol0 k hkk j, zero_mul], hkk, zero_mul, add_zero]
    · rw [show forwardSolveUpperTranspose T i k = -(T k k)⁻¹ *
          ∑ j ∈ Finset.Iio k, T j k * forwardSolveUpperTranspose T i j by
        rw [forwardSolveUpperTranspose]; simp only [not_lt_of_gt hik, hik.ne', hkk, ↓reduceIte]
        rw [Finset.sum_attach (Finset.Iio k) (fun j ↦ T j k * forwardSolveUpperTranspose T i j)]]
      field_simp [hkk]; ring

private lemma mem_range_mulVecLin_of_ker_transpose_orth {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} (horth : ∀ y : Fin n → ℝ, Tᵀ.mulVec y = 0 → dotProduct y v = 0) :
    v ∈ LinearMap.range T.mulVecLin := by
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker Tᵀ.mulVecLin
  let Korth : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | ∀ z ∈ K, dotProduct z w = 0}, zero_mem' := fun z _ ↦ dotProduct_zero z
      add_mem' := fun ha hb z hz ↦ by rw [dotProduct_add, ha z hz, hb z hz, add_zero]
      smul_mem' := fun c _ ha z hz ↦ by rw [dotProduct_smul, ha z hz, smul_zero] }
  have hdisj : K ⊓ Korth = ⊥ := eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot ℝ).mpr <|
    funext fun k ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_self_nonneg (z m)).mp (hz.2 z hz.1) k (Finset.mem_univ k))
  have hdim_sum : Module.finrank ℝ K + Module.finrank ℝ Korth ≤ Module.finrank ℝ (Fin n → ℝ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K Korth
    rw [hdisj, finrank_bot, add_zero] at h1; rw [← h1]; exact Submodule.finrank_le (K ⊔ Korth)
  have hle : LinearMap.range T.mulVecLin ≤ Korth := by
    rintro _ ⟨x, rfl⟩ z hz; rw [LinearMap.mem_ker, mulVecLin_apply] at hz
    rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, hz, zero_dotProduct]
  have hrk : Module.finrank ℝ (LinearMap.range T.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Tᵀ.mulVecLin) := by
    simpa only [Matrix.rank] using (Matrix.rank_transpose T).symm
  have hrnT : Module.finrank ℝ (LinearMap.range Tᵀ.mulVecLin) + Module.finrank ℝ K =
      Module.finrank ℝ (Fin n → ℝ) := LinearMap.finrank_range_add_finrank_ker Tᵀ.mulVecLin
  rw [Submodule.eq_of_le_of_finrank_le hle (by omega)]; exact fun z hz ↦ horth z hz
private lemma dotProduct_vecMulVec_self {n : Type*} [Fintype n] (u x : n → ℝ) :
    dotProduct x ((vecMulVec u u).mulVec x) = (dotProduct x u) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mul_symMatrix_mul_transpose {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    A * symMatrix B * Aᵀ = symMatrix (A * B * Aᵀ) := by
  ext i j; simp only [symMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
private lemma mul_vecMulVec_mul_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) :
    A * vecMulVec u u * Aᵀ = vecMulVec (A.mulVec u) (A.mulVec u) := by
  ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma eq_zero_of_posSemidef_diag_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hdiag : ∀ i, Q i i = 0) : Q = 0 := by
  ext j i; rw [Matrix.zero_apply]
  have hquad : star (stdBasis i) ⬝ᵥ (Q.mulVec (stdBasis i)) = 0 := by
    rw [star_trivial, dotProduct_stdBasis_left, mulVec, dotProduct_stdBasis_right, hdiag i]
  simpa only [mulVec, dotProduct_stdBasis_right, Pi.zero_apply] using
    congrFun (hQ.dotProduct_mulVec_zero_iff.mp hquad) j
private noncomputable def ogmgCompletionMatrix {N : ℕ}
    (T : SqMat N) (b : Fin (N + 1) → ℝ) (r : ℝ) : SqMat N := Matrix.of fun i j ↦
  if i = j then (if T i i = 0 then 0 else (T i i)⁻¹) else if j < i then (b i * b j) / r else 0
private lemma symMatrix_ogmgCompletionMatrix {N : ℕ} (T : SqMat N) (b : Fin (N + 1) → ℝ) (r : ℝ) :
    symMatrix (ogmgCompletionMatrix T b r) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / (2 * r)) • vecMulVec b b =
      diagonal fun i ↦ (if T i i = 0 then 0 else (T i i)⁻¹) -
        (if i = 0 then (1 / 2 : ℝ) else 0) - b i ^ 2 / (2 * r) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply, vecMulVec_apply,
      diagonal_apply_eq, smul_eq_mul, ogmgCompletionMatrix, Matrix.of_apply, ↓reduceIte]
    by_cases hi0 : i = 0 <;> [subst hi0; skip] <;> simp [stdBasis_apply_ne, *] <;> ring
  · rw [diagonal_apply_ne _ hij]; have he0 : vecMulVec (stdBasis 0) (stdBasis 0) i j = 0 := by
      by_cases hi0 : i = 0; · subst hi0; simp [vecMulVec_apply, stdBasis_apply_ne (Ne.symm hij)]
      · simp [vecMulVec_apply, stdBasis_apply_ne hi0]
    rcases lt_or_gt_of_ne hij with h | h <;>
      · simp only [Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply, he0, vecMulVec_apply,
          smul_eq_mul, ogmgCompletionMatrix, Matrix.of_apply, hij, Ne.symm hij, h,
          not_lt_of_gt h, ↓reduceIte]; ring
private lemma ogmg_eliminate_W_forward {N : ℕ} {W T C : SqMat N} {r : ℝ}
    (hFeas : IsOGMGTCFeasible W T C r) :
    ∃ b : Fin (N + 1) → ℝ, (∀ i, 0 ≤ b i) ∧ T.mulVec b = stdBasis (Fin.last N) ∧
      (∀ i, T i i = 0 → b i = 0) ∧ b 0 ^ 2 ≤ r ∧
      ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 ≤ r := by
  rcases hFeas with ⟨hW, hAdm, hPSD, hr⟩
  have hCol0 : ∀ k, T k k = 0 → ∀ m, T m k = 0 := fun k hk m ↦ hAdm.col_eq_zero hk m
  rcases hAdm with ⟨hTu, hTd, hTn, hT00, hCu, _, _, _, _⟩
  let M := symMatrix (T * C * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
    (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
  have hquadM : ∀ z : Fin (N + 1) → ℝ, 0 ≤ dotProduct (Tᵀ.mulVec z) ((C * W).mulVec z) -
        (1 / 2 : ℝ) * z 0 ^ 2 - (1 / (2 * r)) * z (Fin.last N) ^ 2 := fun z ↦ by
    have hz := hPSD.dotProduct_mulVec_nonneg z; rw [star_trivial] at hz
    have hexp : dotProduct z (M.mulVec z) = dotProduct (Tᵀ.mulVec z) ((C * W).mulVec z) -
        (1 / 2 : ℝ) * z 0 ^ 2 - (1 / (2 * r)) * z (Fin.last N) ^ 2 := by
      dsimp only [M]; rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
        dotProduct_symMatrix_mulVec, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
        dotProduct_vecMulVec_self, dotProduct_vecMulVec_self, dotProduct_stdBasis_right,
        dotProduct_stdBasis_right, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose]; simp only [smul_eq_mul]
    linarith
  have hmem : stdBasis (Fin.last N) ∈ LinearMap.range T.mulVecLin :=
    mem_range_mulVecLin_of_ker_transpose_orth T fun y hy ↦ by
      rw [dotProduct_stdBasis_right]; have hyq := hquadM y; rw [hy, zero_dotProduct] at hyq
      have hle : (1 / (2 * r)) * y (Fin.last N) ^ 2 ≤ 0 := by
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * y 0 ^ 2 by positivity]
      exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity))
        (sq_nonneg _))
  obtain ⟨b, hb_eq, hb_zero, hb_nn, _⟩ := exists_unique_mulVec_eq_of_mem_range hTu hTd hTn hCol0
    hmem fun i ↦ by rw [stdBasis_apply]; by_cases h : i = Fin.last N <;> simp [h]
  have hprobe : ∀ i : Fin (N + 1), 0 < T i i → 0 ≤ (T i i)⁻¹ -
      (1 / 2 : ℝ) * (forwardSolveUpperTranspose T i 0) ^ 2 - (1 / (2 * r)) * b i ^ 2 :=
      fun i hTi ↦ by
    have hTx := transpose_mulVec_forwardSolveUpperTranspose hTu hCol0 hTi
    have hCWu : (C * W).IsUnitLowerTriangular := hCu.mul hW
    have hCWx : ((C * W).mulVec (forwardSolveUpperTranspose T i)) i = (T i i)⁻¹ := by
      rw [mulVec, dotProduct, Finset.sum_eq_single i]
      · rw [hCWu.apply_diag i, one_mul, forwardSolveUpperTranspose_self]
      · intro j _ hji; rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [forwardSolveUpperTranspose_of_lt T hlt, mul_zero]
        · rw [hCWu.apply_of_lt hgt, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hxN : forwardSolveUpperTranspose T i (Fin.last N) = b i := by
      rw [← dotProduct_stdBasis_right (forwardSolveUpperTranspose T i) (Fin.last N),
        ← hb_eq, dotProduct_mulVec, ← mulVec_transpose, hTx, dotProduct_stdBasis_left]
    have hq := hquadM (forwardSolveUpperTranspose T i)
    rwa [hTx, dotProduct_stdBasis_left, hCWx, hxN] at hq
  refine ⟨b, hb_nn, hb_eq, hb_zero, ?_, fun i hi ↦ ?_⟩
  · have h0 := hprobe 0 (by linarith [hT00])
    rw [forwardSolveUpperTranspose_self, hT00, inv_one] at h0
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : (1 / (2 * r)) * b 0 ^ 2 ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 2 * r)
    field_simp [hr.ne'] at hm; linarith
  · by_cases hTi0 : T i i = 0; · rw [hTi0]; simp [hr.le]
    · have hTi : 0 < T i i := lt_of_le_of_ne (hTd i) (Ne.symm hTi0); have hp := hprobe i hTi
      rw [forwardSolveUpperTranspose_of_lt T (Fin.pos_iff_ne_zero.mpr hi)] at hp
      have hm := mul_le_mul_of_nonneg_left (by linarith : (1 / (2 * r)) * b i ^ 2 ≤ (T i i)⁻¹)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * r) hTi.le)
      field_simp [hr.ne', hTi.ne'] at hm; linarith
private lemma ogmg_eliminate_W_backward_explicit {N : ℕ} {T C : SqMat N} {r : ℝ}
    (hAdm : IsOGMGAdmissibleFactors T C) (hr : 0 < r) {b : Fin (N + 1) → ℝ}
    (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_zero : ∀ i, T i i = 0 → b i = 0)
    (hb0 : b 0 ^ 2 ≤ r) (hbi : ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 ≤ r) :
    IsOGMGTCFeasible (C⁻¹ * Matrix.of fun i j ↦ if T i i = 0 then (if i = j then 1 else 0)
      else (ogmgCompletionMatrix T b r * Tᵀ) i j) T C r := by
  have hCol0 : ∀ k, T k k = 0 → ∀ m, T m k = 0 := fun k hk m ↦ hAdm.col_eq_zero hk m
  have hTu := hAdm.1; have hTd := hAdm.2.1; have hT00 := hAdm.2.2.2.1; have hCu := hAdm.2.2.2.2.1
  let L := ogmgCompletionMatrix T b r; let dS : Fin (N + 1) → ℝ := fun i ↦
    (if T i i = 0 then 0 else (T i i)⁻¹) - (if i = 0 then (1 / 2 : ℝ) else 0) - b i ^ 2 / (2 * r)
  have hdS_nn : ∀ i, 0 ≤ dS i := fun i ↦ by
    dsimp only [dS]; by_cases hi0 : i = 0
    · subst hi0; simp only [hT00, one_ne_zero, ↓reduceIte, inv_one]; field_simp [hr.ne']; linarith
    · simp only [hi0, ↓reduceIte, sub_zero]; by_cases hTi0 : T i i = 0
      · simp [hTi0, hb_zero i hTi0]
      · simp only [hTi0, ↓reduceIte]; have hTi : 0 < T i i := lt_of_le_of_ne (hTd i) (Ne.symm hTi0)
        have hbi' := hbi i hi0; field_simp [hr.ne', hTi.ne']; linarith
  let X : SqMat N := Matrix.of fun i j ↦
    if T i i = 0 then (if i = j then 1 else 0) else (L * Tᵀ) i j
  have hX_unit : X.IsUnitLowerTriangular := by
    rw [Matrix.isUnitLowerTriangular_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hlt : i < j := hij; simp only [X, Matrix.of_apply, hlt.ne, ↓reduceIte]
      split_ifs with hTi0; · rfl
      · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i < k; · simp [L, ogmgCompletionMatrix, hik.ne, not_lt_of_gt hik]
        · rw [transpose_apply, hTu (lt_of_le_of_lt (not_lt.mp hik) hlt), mul_zero]
    · simp only [X, Matrix.of_apply, ↓reduceIte]; split_ifs with hTi0; · rfl
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [L, ogmgCompletionMatrix, Matrix.of_apply, ↓reduceIte, hTi0, transpose_apply]
          exact inv_mul_cancel₀ hTi0
        · intro k _ hki; rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [transpose_apply, hTu hlt, mul_zero]
          · simp [L, ogmgCompletionMatrix, hgt.ne, not_lt_of_gt hgt]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hTCW : T * C * (C⁻¹ * X) = T * L * Tᵀ := by
    have hTX : T * X = T * L * Tᵀ := by
      ext m j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [X, Matrix.of_apply]; by_cases hTi0 : T i i = 0 <;> simp [hTi0, hCol0 i]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCu.mul_inv, Matrix.one_mul, hTX]
  have hCong : symMatrix (T * C * (C⁻¹ * X)) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) =
      T * diagonal dS * Tᵀ := by
    rw [← symMatrix_ogmgCompletionMatrix T b r]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [mul_symMatrix_mul_transpose, hTCW, mul_vecMulVec_mul_transpose,
      mulVec_stdBasis_zero_of_isUpperTriangular hTu hT00, mul_vecMulVec_mul_transpose, hb_eq]
  have hPSD : (T * diagonal dS * Tᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hdS_nn).mul_mul_conjTranspose_same T
  exact ⟨hCu.inv.mul hX_unit, hAdm, hCong ▸ hPSD, hr⟩

/-- Eliminating `W` in the reversed `TC` reformulation (`lem:ogmg-eliminate-W`,
`eq:ogmg-backward-solution`, `eq:ogmg-diagonal-conditions`). -/
theorem ogmg_eliminate_W {N : ℕ} {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hAdm : IsOGMGAdmissibleFactors T C) (hr : 0 < r) : (∃ W, IsOGMGTCFeasible W T C r) ↔
      ∃ b : Fin (N + 1) → ℝ,
        (∀ i, 0 ≤ b i) ∧ T.mulVec b = stdBasis (Fin.last N) ∧ (∀ i, T i i = 0 → b i = 0) ∧
        b 0 ^ 2 ≤ r ∧ ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 ≤ r :=
  ⟨fun ⟨_, hFeas⟩ ↦ ogmg_eliminate_W_forward hFeas, fun ⟨_, _, hb_eq, hb_zero, hb0, hbi⟩ ↦
    ⟨_, ogmg_eliminate_W_backward_explicit hAdm hr hb_eq hb_zero hb0 hbi⟩⟩

/-- Tight-slack uniqueness when eliminating `W` (`lem:ogmg-eliminate-W`). -/
theorem ogmg_eliminate_W_unique {N : ℕ}
    {W₁ W₂ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} {b : Fin (N + 1) → ℝ}
    (h₁ : IsOGMGTCFeasible W₁ T C r) (h₂ : IsOGMGTCFeasible W₂ T C r)
    (hb_eq : T.mulVec b = stdBasis (Fin.last N))
    (hb0 : b 0 ^ 2 = r) (hbi : ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 = r) :
    W₁ = W₂ := by
  have hr : 0 < r := h₁.2.2.2; have hAdm := h₁.2.1
  have hTu := hAdm.1; have hTd := hAdm.2.1; have hT00 := hAdm.2.2.2.1; have hCu := hAdm.2.2.2.2.1
  have hTpos : ∀ i, 0 < T i i := fun i ↦ by
    by_cases hi0 : i = 0; · subst hi0; linarith
    · exact lt_of_le_of_ne (hTd i)
        (Ne.symm fun h0 ↦ by have heq := hbi i hi0; rw [h0] at heq; linarith)
  have hTdet : IsUnit T.det := isUnit_det_of_isUpperTriangular_pos_diag hTu hTpos
  have hTinv_u : T⁻¹.IsUpperTriangular := isUpperTriangular_inv_of_pos_diag hTu hTpos
  have hTinve0 : T⁻¹.mulVec (stdBasis 0) = stdBasis 0 := by
    rw [← mulVec_stdBasis_zero_of_isUpperTriangular hTu hT00, mulVec_mulVec,
      nonsing_inv_mul T hTdet, one_mulVec, mulVec_stdBasis_zero_of_isUpperTriangular hTu hT00]
  have hTinveN : T⁻¹.mulVec (stdBasis (Fin.last N)) = b := by
    rw [← hb_eq, mulVec_mulVec, nonsing_inv_mul T hTdet, one_mulVec]
  have hY_props : ∀ {W : SqMat N}, IsOGMGTCFeasible W T C r →
      (C * W * (T⁻¹)ᵀ).IsLowerTriangular ∧ (∀ i, (C * W * (T⁻¹)ᵀ) i i = (T i i)⁻¹) ∧
      symMatrix (C * W * (T⁻¹)ᵀ) =
        (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) + (1 / (2 * r)) • vecMulVec b b := by
    intro W hF; let Y := C * W * (T⁻¹)ᵀ; have hCWu : (C * W).IsUnitLowerTriangular := hCu.mul hF.1
    have hTinvT_low : (T⁻¹)ᵀ.IsLowerTriangular := fun a c hac ↦ by
      rw [transpose_apply]; exact hTinv_u hac
    have hY_diag : ∀ i, Y i i = (T i i)⁻¹ := fun i ↦ by
      dsimp only [Y]; rw [mul_apply_diag_of_isLowerTriangular hCWu.1 hTinvT_low i,
        hCWu.apply_diag i, one_mul, transpose_apply,
        inv_apply_diag_of_isUpperTriangular_pos_diag hTu hTpos i]
    let M := symMatrix (T * C * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
      (1 / (2 * r)) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
    have hQ_psd : (T⁻¹ * M * (T⁻¹)ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hF.2.2.1.mul_mul_conjTranspose_same T⁻¹
    have hQ_eq : T⁻¹ * M * (T⁻¹)ᵀ = symMatrix Y -
        (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) - (1 / (2 * r)) • vecMulVec b b := by
      have hTY : T⁻¹ * (T * C * W) * (T⁻¹)ᵀ = Y := by
        simp only [Y, Matrix.mul_assoc]; rw [← Matrix.mul_assoc T⁻¹, nonsing_inv_mul T hTdet,
          Matrix.one_mul]
      dsimp only [M]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [mul_symMatrix_mul_transpose, hTY, mul_vecMulVec_mul_transpose, hTinve0,
        mul_vecMulVec_mul_transpose, hTinveN]
    have hQ_diag : ∀ i, (T⁻¹ * M * (T⁻¹)ᵀ) i i = 0 := fun i ↦ by
      rw [hQ_eq]; simp only [Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply, hY_diag i,
        vecMulVec_apply, smul_eq_mul]; by_cases hi0 : i = 0
      · subst hi0; rw [hT00, inv_one, stdBasis_apply_same, mul_one, mul_one, ← sq, hb0]
        field_simp [hr.ne']; ring
      · rw [stdBasis_apply_ne hi0, mul_zero, mul_zero, sub_zero, ← sq]
        have heq := hbi i hi0; have hTi_ne := (hTpos i).ne'; field_simp [hr.ne', hTi_ne]; linarith
    have hQ0 := eq_zero_of_posSemidef_diag_zero hQ_psd hQ_diag
    rw [hQ_eq, sub_eq_zero, sub_eq_iff_eq_add] at hQ0
    exact ⟨hCWu.1.mul hTinvT_low, hY_diag, hQ0.trans (add_comm _ _)⟩
  obtain ⟨hY1_l, hY1_d, hY1_s⟩ := hY_props h₁; obtain ⟨hY2_l, hY2_d, hY2_s⟩ := hY_props h₂
  have hY_eq : C * W₁ * (T⁻¹)ᵀ = C * W₂ * (T⁻¹)ᵀ := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hY1_l hij, hY2_l hij]
    · rw [hY1_d i, hY2_d i]
    · have hs := congrFun (congrFun (hY1_s.trans hY2_s.symm) i) j
      rw [symMatrix_apply, symMatrix_apply, hY1_l hji, hY2_l hji] at hs; linarith
  have hrecover : ∀ W : SqMat N, C⁻¹ * (C * W * (T⁻¹)ᵀ) * Tᵀ = W := fun W ↦ by
    have hTT : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv T hTdet, transpose_one]
    simp only [Matrix.mul_assoc, hTT, Matrix.mul_one]
    rw [← Matrix.mul_assoc C⁻¹, hCu.inv_mul, Matrix.one_mul]
  rw [← hrecover W₁, hY_eq, hrecover W₂]

end EliminateW

/-! ### 3. Optimal factors and reversed projection onto the simplex problem -/

section TCProjection

private lemma Iic_last_fin (N : ℕ) : Finset.Iic (Fin.last N) = Finset.univ := by
  ext k; simp [Fin.le_last]
private lemma upperBidiagDiff_mul_apply {N : ℕ} (A : SqMat N) (i j : Fin (N + 1)) :
    (upperBidiagDiff N * A) i j =
      if hi : i.1 < N then A i j - A ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ j else A (Fin.last N) j := by
  rw [Matrix.mul_apply]; split_ifs with hi
  · let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin (N + 1))))]
    · rw [Finset.sum_pair hne]; simp [hne, i1]; ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [Ne.symm hk.1, show i.1 + 1 ≠ k.1 from fun h ↦ hk.2 (Fin.ext h.symm)]
  · have hiEq : i = Fin.last N := by ext; simp; omega
    subst hiEq; rw [Finset.sum_eq_single (Fin.last N)]; · simp
    · intro k _ hk; simp [Ne.symm hk, show N + 1 ≠ k.1 by have := k.2; omega]
    · intro h; exact (h (Finset.mem_univ _)).elim
private lemma mul_upperBidiagDiff_apply {N : ℕ} (A : SqMat N) (i j : Fin (N + 1)) :
    (A * upperBidiagDiff N) i j =
      if hj : 0 < j.1 then A i j - A i ⟨j.1 - 1, by omega⟩ else A i 0 := by
  have hJ : A * upperBidiagDiff N = (revMatrix N * upperBidiagDiff N * revMatrix N * Aᵀ)ᵀ := by
    rw [show A * upperBidiagDiff N = ((upperBidiagDiff N)ᵀ * Aᵀ)ᵀ by
        rw [transpose_mul, transpose_transpose, transpose_transpose],
      ← Matrix.one_mul ((upperBidiagDiff N)ᵀ), ← revMatrix_mul_self N,
      Matrix.mul_assoc (revMatrix N), revMatrix_mul_upperBidiagDiff_transpose]
    simp only [Matrix.mul_assoc]
  rw [hJ, transpose_apply, Matrix.mul_assoc, Matrix.mul_assoc, revMatrix_mul_apply,
    upperBidiagDiff_mul_apply]
  have hJA : ∀ k : Fin (N + 1), (revMatrix N * Aᵀ) k i = A i k.rev := fun k ↦ by
    rw [revMatrix_mul_apply, transpose_apply]
  split_ifs with hrev hj hj
  · rw [hJA, hJA, Fin.rev_rev]; congr 2; ext; simp [Fin.val_rev]; have := j.2; omega
  · exfalso; simp only [Fin.val_rev] at hrev; omega
  · exfalso; simp only [Fin.val_rev] at hrev; have := j.2; omega
  · have hj0 : j = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hj)
    subst hj0; rw [hJA, Fin.rev_last]

/-- Optimal unit-lower-triangular factor `C_G^⋆ = Pᵀ` (`eq:ogmg-C-star-r`). -/
def ogmgFactorCStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (upperBidiagDiff N)ᵀ
theorem ogmgFactorCStar_def (N : ℕ) : ogmgFactorCStar N = (upperBidiagDiff N)ᵀ := by rfl
@[simp] theorem ogmgFactorCStar_apply (N : ℕ) (i j : Fin (N + 1)) :
    ogmgFactorCStar N i j = if j = i then 1 else if j.1 + 1 = i.1 then -1 else 0 := by
  simp [ogmgFactorCStar_def]
/-- `ogmgFactorCStar N` is unit lower triangular. -/
theorem ogmgFactorCStar_isUnitLowerTriangular (N : ℕ) :
    (ogmgFactorCStar N).IsUnitLowerTriangular := upperBidiagDiff_transpose_isUnitLowerTriangular N

/-- Optimal upper-triangular factor `T_G^⋆` (`eq:ogmg-T-star-r`). -/
noncomputable def ogmgFactorTStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let d : Fin (N + 1) → ℝ := fun k ↦ if k = 0 then 1 else 1 / (2 * ogmRate N * ogmTheta N k.rev ^ 2)
  Matrix.of fun i j ↦ if i = j then d i
    else if hij : i < j then -(d ⟨i.1 + 1, Nat.lt_of_le_of_lt hij j.2⟩ - d i) else 0
theorem ogmgFactorTStar_def (N : ℕ) : ogmgFactorTStar N = let d : Fin (N + 1) → ℝ := fun k ↦
      if k = 0 then 1 else 1 / (2 * ogmRate N * ogmTheta N k.rev ^ 2)
    Matrix.of fun i j ↦ if i = j then d i
      else if hij : i < j then -(d ⟨i.1 + 1, Nat.lt_of_le_of_lt hij j.2⟩ - d i) else 0 := by rfl
@[simp] theorem ogmgFactorTStar_apply_zero_zero (N : ℕ) : ogmgFactorTStar N 0 0 = 1 := by
  simp [ogmgFactorTStar_def]
/-- Diagonal formula for `ogmgFactorTStar N` at nonzero indices (`eq:ogmg-T-star-r`). -/
theorem ogmgFactorTStar_apply_diag_of_ne_zero {N : ℕ} {i : Fin (N + 1)} (hi : i ≠ 0) :
    ogmgFactorTStar N i i = 1 / (2 * ogmRate N * ogmTheta N i.rev ^ 2) := by
  simp [ogmgFactorTStar_def, hi]
/-- Strict-upper entry formula for `ogmgFactorTStar N` when `i < j` (`eq:ogmg-T-star-r`). -/
theorem ogmgFactorTStar_apply_of_lt {N : ℕ} {i j : Fin (N + 1)} (hij : i < j) :
    ogmgFactorTStar N i j = -(ogmgFactorTStar N ⟨i.1 + 1, Nat.lt_of_le_of_lt hij j.2⟩
      ⟨i.1 + 1, Nat.lt_of_le_of_lt hij j.2⟩ - ogmgFactorTStar N i i) := by
  simp [ogmgFactorTStar_def, hij.ne, hij]
/-- `ogmgFactorTStar N` is upper triangular. -/
theorem ogmgFactorTStar_isUpperTriangular (N : ℕ) : (ogmgFactorTStar N).IsUpperTriangular := by
  intro i j hji; have hlt : j < i := hji; simp [ogmgFactorTStar_def, hlt.ne', not_lt_of_gt hlt]
/-- Every diagonal entry of `ogmgFactorTStar N` is strictly positive. -/
theorem ogmgFactorTStar_diag_pos (N : ℕ) (i : Fin (N + 1)) : 0 < ogmgFactorTStar N i i := by
  by_cases hi : i = 0; · subst hi; simp
  · rw [ogmgFactorTStar_apply_diag_of_ne_zero hi]; have := ogmRate_pos N
    have := ogmTheta_pos N i.rev; positivity
/-- Reciprocal diagonal identity `(T_G^⋆)_{i, i}⁻¹ = ∑_{k ≤ i.rev} δ_k^⋆` for all `i`. -/
theorem ogmgFactorTStar_diag_inv (N : ℕ) (i : Fin (N + 1)) :
    (ogmgFactorTStar N i i)⁻¹ = ∑ k ∈ Finset.Iic i.rev, ogmDeltaStar N k := by
  by_cases hi : i = 0
  · subst hi; rw [ogmgFactorTStar_apply_zero_zero, inv_one, Fin.rev_zero, Iic_last_fin]
    exact (sum_ogmDeltaStar N).symm
  · rw [ogmgFactorTStar_apply_diag_of_ne_zero hi, one_div, inv_inv,
      sum_Iic_ogmDeltaStar_of_lt (show i.rev < Fin.last N by
        rw [Fin.lt_def, Fin.val_rev, Fin.val_last]; have := Fin.pos_iff_ne_zero.mpr hi; omega)]
private lemma ogmgFactorTStar_eq_conj_diag (N : ℕ) : ogmgFactorTStar N =
    upperBidiagDiff N * Matrix.diagonal (fun i ↦ ogmgFactorTStar N i i) *
      (upperBidiagDiff N)⁻¹ := by
  ext i j; rw [Matrix.mul_assoc, upperBidiagDiff_mul_apply]
  have hDP : ∀ k : Fin (N + 1),
      (Matrix.diagonal (fun m ↦ ogmgFactorTStar N m m) * (upperBidiagDiff N)⁻¹) k j =
        if k ≤ j then ogmgFactorTStar N k k else 0 := fun k ↦ by
    rw [diagonal_mul, upperBidiagDiff_inv_apply]; split_ifs <;> ring
  split_ifs with hiN
  · rw [hDP, hDP]; rcases lt_trichotomy i j with hij | rfl | hji
    · have hi1_le : (⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ : Fin (N + 1)) ≤ j :=
        Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hij)
      rw [ogmgFactorTStar_apply_of_lt hij]; simp only [hij.le, hi1_le, ↓reduceIte]; ring
    · simp [show ¬ (⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ : Fin (N + 1)) ≤ i by
        rw [Fin.le_iff_val_le_val]; simp]
    · have hnot2 : ¬ (⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ : Fin (N + 1)) ≤ j := by
        rw [Fin.le_iff_val_le_val]; have := Fin.lt_def.mp hji; simp; omega
      rw [ogmgFactorTStar_isUpperTriangular N hji]; simp [not_le_of_gt hji, hnot2]
  · have hiEq : i = Fin.last N := by ext; simp; omega
    subst hiEq; rw [hDP]; by_cases hjEq : j = Fin.last N; · subst hjEq; simp
    · have hlt : j < Fin.last N := lt_of_le_of_ne (Fin.le_last j) hjEq
      rw [show ogmgFactorTStar N (Fin.last N) j = 0 from ogmgFactorTStar_isUpperTriangular N hlt]
      simp [not_le_of_gt hlt]

/-- Bidiagonal conjugation factorization of `ogmgFactorTStar N` (`subsec:discovering-ogmg`). -/
theorem ogmgFactorTStar_eq_conj_upperBidiagDiff (N : ℕ) :
    ogmgFactorTStar N = upperBidiagDiff N * Matrix.diagonal (fun i : Fin (N + 1) ↦
      if i = 0 then 1 else 1 / (2 * ogmRate N * ogmTheta N i.rev ^ 2)) * (upperBidiagDiff N)⁻¹ := by
  rw [ogmgFactorTStar_eq_conj_diag]; congr 2; ext i j; by_cases hij : i = j
  · subst hij; by_cases hi0 : i = 0 <;> [subst hi0; skip] <;>
      simp [ogmgFactorTStar_apply_diag_of_ne_zero, *]
  · simp [diagonal_apply_ne _ hij]
private lemma ogmg_green_bounds {N : ℕ} {T C : SqMat N} (hAdm : IsOGMGAdmissibleFactors T C)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N)) :
    (∀ j, 0 ≤ ((C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))) j) ∧
    ((C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))) 0 = 1 ∧ (∀ i, 0 < T i i →
      let q : Fin (N + 1) → ℝ := (C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))
      let D : Fin (N + 1) → ℝ := fun k ↦ ∑ j ∈ Finset.Ici k, b j * q j
      q i ≤ 1 ∧ q i ≤ T i i * D i ∧ q i ^ 2 ≤ T i i * D i) := by
  let q : Fin (N + 1) → ℝ := (C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))
  let D : Fin (N + 1) → ℝ := fun k ↦ ∑ j ∈ Finset.Ici k, b j * q j
  have hSumTC := hAdm.isRowColSumNonneg_mul
  rcases hAdm with ⟨hTu, _, _, _, hCu, hCn, hCRow, hOffTC, _⟩
  have hCinv_nn := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
  have hq_apply : ∀ j, q j = C⁻¹ (Fin.last N) j := fun j ↦ by
    dsimp only [q]; rw [mulVec, dotProduct_stdBasis_right, transpose_apply]
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ by rw [hq_apply]; exact hCinv_nn _ _
  have hq0 : q 0 = 1 := by
    rw [hq_apply]; have hCe0 : C⁻¹.mulVec (stdBasis 0) = onesVec (Fin (N + 1)) := by
      rw [← hCRow, mulVec_mulVec, hCu.inv_mul, one_mulVec]
    simpa only [mulVec, dotProduct_stdBasis_right, onesVec_apply] using congrFun hCe0 (Fin.last N)
  refine ⟨hq_nn, hq0, fun i hTi ↦ ?_⟩
  let κ := {k : Fin (N + 1) // i ≤ k}; let f : κ → Fin (N + 1) := Subtype.val
  let iκ : κ := ⟨i, le_rfl⟩; let lastκ : κ := ⟨Fin.last N, Fin.le_last i⟩
  have hsub_mul : ∀ {w : Fin (N + 1) → ℝ}, (∀ m < i, w m = 0) → ∀ x : κ,
      (((T * C).submatrix f f).mulVec (fun k : κ ↦ w k.1)) x = ((T * C).mulVec w) x.1 := by
    intro w hw x; dsimp only [f]; rw [mulVec, mulVec, dotProduct, dotProduct]
    simp only [submatrix_apply]; rw [← Finset.sum_subtype (Finset.Ici i) (fun _ ↦ Finset.mem_Ici)
      (fun m ↦ (T * C) x.1 m * w m)]
    exact Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by
      rw [hw m (not_le.mp (Finset.mem_Ici.not.mp hm)), mul_zero]
  let uFull : Fin (N + 1) → ℝ := (T i i)⁻¹ • C⁻¹.mulVec (stdBasis i)
  let bCut : Fin (N + 1) → ℝ := fun m ↦ if i ≤ m then b m else 0
  let vFull : Fin (N + 1) → ℝ := C⁻¹.mulVec bCut
  have hu : ((T * C).submatrix f f).mulVec (fun k : κ ↦ uFull k.1) = stdBasis iκ := by
    ext x; rw [hsub_mul (fun m hm ↦ by
      dsimp only [uFull]; rw [Pi.smul_apply, mulVec, dotProduct_stdBasis_right,
        hCu.inv.apply_of_lt hm, smul_zero]) x]
    dsimp only [uFull]; rw [mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hCu.mul_inv,
      Matrix.mul_one, Pi.smul_apply, mulVec, dotProduct_stdBasis_right, smul_eq_mul]
    by_cases hx : x = iκ; · subst hx; rw [stdBasis_apply_same]; exact inv_mul_cancel₀ hTi.ne'
    · rw [hTu (lt_of_le_of_ne x.2 fun h ↦ hx (Subtype.ext h.symm)), mul_zero, stdBasis_apply_ne hx]
  have hv : ((T * C).submatrix f f).mulVec (fun k : κ ↦ vFull k.1) = stdBasis lastκ := by
    ext x; rw [hsub_mul (fun m hm ↦ by
      dsimp only [vFull, bCut]; rw [mulVec, dotProduct]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i ≤ l; · rw [hCu.inv.apply_of_lt (lt_of_lt_of_le hm hil), zero_mul]
      · simp [hil]) x]
    dsimp only [vFull]; rw [mulVec_mulVec, Matrix.mul_assoc, hCu.mul_inv, Matrix.mul_one]
    have hsum : (T.mulVec bCut) x.1 = (T.mulVec b) x.1 := by
      rw [mulVec, mulVec, dotProduct, dotProduct]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases him : i ≤ m; · simp [bCut, him]
      · rw [hTu (lt_of_lt_of_le (not_le.mp him) x.2), zero_mul, zero_mul]
    rw [hsum, hb_eq]; by_cases hx : x = lastκ; · subst hx; simp [lastκ]
    · rw [stdBasis_apply_ne (fun h ↦ hx (Subtype.ext h)), stdBasis_apply_ne hx]
  have hbound := mulVec_submatrix_Ici_eq_single_bound hOffTC hSumTC i hu hv
  have hui : uFull i = (T i i)⁻¹ := by
    dsimp only [uFull]; rw [Pi.smul_apply, mulVec, dotProduct_stdBasis_right,
      hCu.inv.apply_diag i, smul_eq_mul, mul_one]
  have huN : uFull (Fin.last N) = (T i i)⁻¹ * q i := by
    dsimp only [uFull]; rw [Pi.smul_apply, mulVec, dotProduct_stdBasis_right, ← hq_apply]
    simp only [smul_eq_mul]
  have hvN : vFull (Fin.last N) = D i := by
    simp only [vFull, bCut, D, mulVec, dotProduct, ← hq_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
    · exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_Ici.mp hm, mul_comm]
    · intro m _ hm; simp [Finset.mem_Ici.not.mp hm]
  change 0 ≤ uFull (Fin.last N) ∧ uFull (Fin.last N) ≤ min (uFull i) (vFull (Fin.last N)) at hbound
  rw [hui, huN, hvN] at hbound; have hq1 : q i ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (hbound.2.trans (min_le_left _ _)) hTi.le
    rwa [← mul_assoc, mul_inv_cancel₀ hTi.ne', one_mul] at hm
  have hqD : q i ≤ T i i * D i := by
    have hm := mul_le_mul_of_nonneg_left (hbound.2.trans (min_le_right _ _)) hTi.le
    rwa [← mul_assoc, mul_inv_cancel₀ hTi.ne', one_mul] at hm
  exact ⟨hq1, hqD, (by nlinarith [hq_nn i, hq1] : q i ^ 2 ≤ q i).trans hqD⟩
private lemma sum_Iic_rev_eq_sum_Ici {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ∑ k ∈ Finset.Iic i.rev, f k.rev = ∑ j ∈ Finset.Ici i, f j :=
  Finset.sum_bij (fun k _ ↦ k.rev)
    (fun _ hk ↦ Finset.mem_Ici.mpr (by simpa using Fin.rev_le_rev.mpr (Finset.mem_Iic.mp hk)))
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨j.rev, Finset.mem_Iic.mpr
      (Fin.rev_le_rev.mpr (Finset.mem_Ici.mp hj)), Fin.rev_rev j⟩) (fun _ _ ↦ rfl)

/-- Reversed projection onto the Simplex Problem (`lem:ogmg-TC-projection`,
`eq:ogmg-green-quantities`, `eq:ogmg-delta-from-TC`, `eq:ogmg-projected-chain`). -/
theorem ogmg_tc_projection {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hFeas : IsOGMGTCFeasible W T C r) {b : Fin (N + 1) → ℝ}
    (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_zero : ∀ i, T i i = 0 → b i = 0) :
    let q : Fin (N + 1) → ℝ := (C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))
    let D : Fin (N + 1) → ℝ := fun i ↦ ∑ j ∈ Finset.Ici i, b j * q j
    let δ : Fin (N + 1) → ℝ := fun k ↦ b k.rev * q k.rev / D 0
    1 ≤ D 0 ∧ δ ∈ stdSimplexSet N ∧ simplexObj δ ≤ r ∧ ogmRate N ≤ r := by
  intro q D δ; obtain ⟨b', hb'_nn, hb'_eq, hb'_zero, hb'0, hb'i⟩ := ogmg_eliminate_W_forward hFeas
  have hbeq := mulVec_eq_unique_of_diag_zero hFeas.2.1.1 (hb_eq.trans hb'_eq.symm) hb_zero hb'_zero
  subst hbeq; obtain ⟨hq_nn, hq0, hgreen⟩ := ogmg_green_bounds hFeas.2.1 hb_eq
  change ∀ j, 0 ≤ q j at hq_nn; change q 0 = 1 at hq0
  have hr : 0 < r := hFeas.2.2.2; have hTd := hFeas.2.1.2.1; have hT00 := hFeas.2.1.2.2.2.1
  have hD0_ge : 1 ≤ D 0 := by
    have h0 := (hgreen 0 (by linarith [hT00])).2.1
    change q 0 ≤ T 0 0 * D 0 at h0; rwa [hq0, hT00, one_mul] at h0
  have hD0_pos : 0 < D 0 := lt_of_lt_of_le zero_lt_one hD0_ge
  have hsum_Iic : ∀ i : Fin (N + 1), ∑ l ∈ Finset.Iic i.rev, δ l = D i / D 0 := fun i ↦ by
    change (∑ l ∈ Finset.Iic i.rev, b l.rev * q l.rev / D 0) = D i / D 0
    rw [← Finset.sum_div, sum_Iic_rev_eq_sum_Ici (fun j ↦ b j * q j) i]
  have hδ_mem : δ ∈ stdSimplexSet N := by
    rw [mem_stdSimplexSet_iff]
    refine ⟨fun k ↦ div_nonneg (mul_nonneg (hb'_nn k.rev) (hq_nn k.rev)) hD0_pos.le, ?_⟩
    have h0 := hsum_Iic 0; rwa [Fin.rev_zero, Iic_last_fin, div_self hD0_pos.ne'] at h0
  have hobj_le : simplexObj δ ≤ r := by
    rw [simplexObj_le_iff]; intro k; by_cases hk : k < Fin.last N
    · rw [simplexTerm_of_lt δ hk]; let i := k.rev; have hik : i.rev = k := Fin.rev_rev k
      have hi_ne0 : i ≠ 0 := fun h0 ↦ hk.ne (by rw [← hik, h0, Fin.rev_zero])
      rw [← hik, hsum_Iic i]; by_cases hTi0 : T i i = 0; · simp [δ, i, hb_zero i hTi0, hr.le]
      · have hTi : 0 < T i i := lt_of_le_of_ne (hTd i) (Ne.symm hTi0)
        have hDi_nn : 0 ≤ D i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb'_nn j) (hq_nn j)
        rcases eq_or_lt_of_le hDi_nn with hDi0 | hDi_pos
        · rw [← hDi0, zero_div, mul_zero, div_zero]; exact hr.le
        · have hq2 : q i ^ 2 ≤ T i i * D i := (hgreen i hTi).2.2
          have hrew : (b i * q i / D 0) ^ 2 / (2 * (D i / D 0)) =
              (b i ^ 2 * q i ^ 2) / (2 * D i * D 0) := by field_simp [hD0_pos.ne', hDi_pos.ne']
          rw [show δ i.rev = b i * q i / D 0 by simp [δ, i], hrew, div_le_iff₀ (by positivity)]
          have hstep1 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (b i))
          have hstep2 : (T i i * b i ^ 2) * D i ≤ (2 * r) * D i :=
            mul_le_mul_of_nonneg_right (by linarith [hb'i i hi_ne0]) hDi_pos.le
          nlinarith [mul_le_mul_of_nonneg_left hD0_ge (by positivity : (0 : ℝ) ≤ 2 * r * D i)]
    · rw [le_antisymm (Fin.le_last k) (not_lt.mp hk), simplexTerm_last, show δ (Fin.last N) =
        b 0 / D 0 by change b (Fin.last N).rev * q (Fin.last N).rev / D 0 = b 0 / D 0; simp [hq0],
        div_pow]; exact (div_le_self (sq_nonneg _) (by nlinarith)).trans hb'0
  exact ⟨hD0_ge, hδ_mem, hobj_le, (ogmRate_le_simplexObj hδ_mem).trans hobj_le⟩

/-- Lower bound `ogmRate N ≤ r` for any feasible `(W, T, C, r)` in `IsOGMGTCFeasible`
(`lem:ogmg-TC-projection`). -/
theorem IsOGMGTCFeasible.ogmRate_le {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMGTCFeasible W T C r) :
    ogmRate N ≤ r := by
  obtain ⟨_, _, hb_eq, hb_zero, _, _⟩ := ogmg_eliminate_W_forward h
  exact (ogmg_tc_projection h hb_eq hb_zero).2.2.2
private lemma eq_ogmgFactorCStar_of_row_col_sums {N : ℕ} {C : SqMat N}
    (hCu : C.IsUnitLowerTriangular) (hCn : ∀ i j, j < i → C i j ≤ 0)
    (hRow : C.mulVec (onesVec (Fin (N + 1))) = stdBasis 0)
    (hCol : Cᵀ.mulVec (onesVec (Fin (N + 1))) = stdBasis (Fin.last N)) :
    C = ogmgFactorCStar N := by
  let PinvT : SqMat N := ((upperBidiagDiff N)⁻¹)ᵀ
  have hPinvT_u : PinvT.IsUnitLowerTriangular := by
    rw [Matrix.isUnitLowerTriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [PinvT, upperBidiagDiff_inv_apply]⟩
    have hlt : i < j := hij; simp [PinvT, upperBidiagDiff_inv_apply, not_le_of_gt hlt]
  let M : SqMat N := C * PinvT; have hMu : M.IsUnitLowerTriangular := hCu.mul hPinvT_u
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hMu.apply_of_lt hij]
    · rw [hMu.apply_diag i]; exact zero_le_one
    · have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hji).ne'
      have hrow_i : ∑ k : Fin (N + 1), C i k = 0 := by
        have hr := congrFun hRow i; rwa [mulVec_onesVec, stdBasis_apply_ne hi0] at hr
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· < j))] at hrow_i
      have hM_eq : M i j = ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ ¬ k < j), C i k := by
        simp only [M, PinvT, Matrix.mul_apply, transpose_apply, upperBidiagDiff_inv_apply]
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hjk : j ≤ k <;> simp [hjk, not_lt.mpr, not_le.mp]
      linarith [Finset.sum_nonpos (s := Finset.univ.filter (· < j)) fun k hk ↦
        hCn i k (lt_trans (Finset.mem_filter.mp hk).2 hji)]
  have hM_col : ∀ j : Fin (N + 1), ∑ i : Fin (N + 1), M i j = 1 := fun j ↦ by
    rw [← transpose_mulVec_onesVec, show Mᵀ = (upperBidiagDiff N)⁻¹ * Cᵀ by
        simp [M, PinvT, transpose_mul], ← mulVec_mulVec, hCol, mulVec, dotProduct_stdBasis_right,
      upperBidiagDiff_inv_apply]; simp [Fin.le_last j]
  have hM_one : M = 1 := by
    ext i j; by_cases hij : i = j; · subst hij; rw [hMu.apply_diag i, one_apply_eq]
    · rw [one_apply_ne hij]; have hc := hM_col j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hMu.apply_diag j] at hc
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hM_nn k j).mp (by linarith) i
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have hPP : PinvT * ogmgFactorCStar N = 1 := by
    rw [ogmgFactorCStar_def]; dsimp only [PinvT]; rw [← transpose_mul,
      mul_nonsing_inv _ (upperBidiagDiff_isUpperUnitriangular N).isUnit_det, transpose_one]
  rw [← Matrix.mul_one C, ← hPP, ← Matrix.mul_assoc]; change M * ogmgFactorCStar N = _
  rw [hM_one, Matrix.one_mul]
private lemma eq_ogmgFactorTStar_of_diag_and_bidiag {N : ℕ} {T : SqMat N}
    (hAdm : IsOGMGAdmissibleFactors T (ogmgFactorCStar N))
    (hdiag : ∀ i, T i i = ogmgFactorTStar N i i) {b : Fin (N + 1) → ℝ}
    (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_val : ∀ i, b i = ogmDeltaStar N i.rev)
    (hTD : ∀ i : Fin (N + 1), T i i * (∑ j ∈ Finset.Ici i, b j) = 1) : T = ogmgFactorTStar N := by
  obtain ⟨hTu, _, _, hT00, _, _, _, hOffTC, hColTC⟩ := hAdm
  let P := upperBidiagDiff N; have hPdet := (upperBidiagDiff_isUpperUnitriangular N).isUnit_det
  let s : Fin (N + 1) → ℝ := Tᵀ.mulVec (onesVec (Fin (N + 1))); have hs0 : s 0 = 1 := by
    dsimp only [s]; rw [transpose_mulVec_onesVec, Finset.sum_eq_single 0]; · exact hT00
    · intro k _ hk; exact hTu (Fin.pos_iff_ne_zero.mpr hk)
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hs_le_one : ∀ j : Fin (N + 1), s j ≤ 1 := fun j ↦ by
    have hPs_nn : ∀ k : Fin (N + 1), 0 ≤ (P.mulVec s) k := fun k ↦ by
      have hk := hColTC k; rwa [show (ogmgFactorCStar N)ᵀ = P by
        rw [ogmgFactorCStar_def, transpose_transpose], ← mulVec_mulVec] at hk
    have hPinv_s : ∀ m, s m = (P⁻¹.mulVec (P.mulVec s)) m := fun m ↦ by
      rw [mulVec_mulVec, nonsing_inv_mul P hPdet, one_mulVec]
    rw [← hs0, hPinv_s 0, hPinv_s j, mulVec, mulVec, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [P, upperBidiagDiff_inv_apply, Fin.zero_le k, ↓reduceIte, one_mul]
    split_ifs <;> linarith [hPs_nn k]
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by rw [hb_val]; exact ogmDeltaStar_pos N j.rev
  have hs_eq_one : ∀ j : Fin (N + 1), ∑ k : Fin (N + 1), T k j = 1 := fun j ↦ by
    have hb_sum : ∑ j : Fin (N + 1), b j = 1 := by
      simp_rw [hb_val]; have hrev := sum_Iic_rev_eq_sum_Ici (ogmDeltaStar N) 0
      rwa [Fin.rev_zero, Iic_last_fin, show Finset.Ici (0 : Fin (N + 1)) = Finset.univ by
        ext l; simp, sum_ogmDeltaStar] at hrev
    have hsb : dotProduct s b = 1 := by
      dsimp only [s]; rw [mulVec_transpose, ← dotProduct_mulVec, hb_eq, dotProduct_stdBasis_right]
      simp only [onesVec_apply]
    have hzero : ∑ m : Fin (N + 1), b m * (1 - s m) = 0 := by
      rw [show ∑ m : Fin (N + 1), b m * (1 - s m) = (∑ m, b m) - dotProduct s b by
        simp only [dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib, mul_comm (s _)],
        hb_sum, hsb, sub_self]
    rw [← transpose_mulVec_onesVec]; change s j = 1
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (hb_pos m).le (sub_nonneg.mpr (hs_le_one m))).mp hzero j (Finset.mem_univ j)
    linarith [(mul_eq_zero.mp hj0).resolve_left (hb_pos j).ne']
  let R : SqMat N := P⁻¹ * T * P; let b' : Fin (N + 1) → ℝ := P⁻¹.mulVec b
  have hb'_apply : ∀ i, b' i = ∑ m ∈ Finset.Ici i, b m := fun i ↦ by
    dsimp only [b', P]; simp only [mulVec, dotProduct, upperBidiagDiff_inv_apply, ite_mul,
      one_mul, zero_mul, ← Finset.sum_filter]; congr 1; ext m; simp
  have hb'_pos : ∀ i, 0 < b' i := fun i ↦ by
    rw [hb'_apply]; exact Finset.sum_pos (fun m _ ↦ hb_pos m) ⟨i, Finset.mem_Ici.mpr le_rfl⟩
  have hPinv_u : P⁻¹.IsUpperTriangular := fun i j hji ↦ by
    have hlt : j < i := hji; simp [P, upperBidiagDiff_inv_apply, not_le_of_gt hlt]
  have hRu : R.IsUpperTriangular :=
    (hPinv_u.mul hTu).mul (upperBidiagDiff_isUpperUnitriangular N).isUpperTriangular
  have hR_diag : ∀ i, R i i = T i i := fun i ↦ by
    dsimp only [R]; rw [mul_apply_diag_of_isUpperTriangular (hPinv_u.mul hTu)
      (upperBidiagDiff_isUpperUnitriangular N).isUpperTriangular i,
      mul_apply_diag_of_isUpperTriangular hPinv_u hTu i,
      (upperBidiagDiff_isUpperUnitriangular N).apply_diag i]; simp [P, upperBidiagDiff_inv_apply]
  have hRb' : R.mulVec b' = onesVec (Fin (N + 1)) := by
    rw [show R.mulVec b' = P⁻¹.mulVec (T.mulVec b) by
        simp only [R, b', mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv P hPdet, Matrix.mul_one],
      hb_eq]; ext i; simp [P, mulVec, dotProduct_stdBasis_right, upperBidiagDiff_inv_apply,
      Fin.le_last i]
  have hPinvT_apply : ∀ i m : Fin (N + 1), (P⁻¹ * T) i m = 1 - ∑ r ∈ Finset.Iio i, T r m := by
    intro i m; have h1 := hs_eq_one m
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· < i)),
      show Finset.univ.filter (· < i) = Finset.Iio i by ext r; simp] at h1
    have hge : (P⁻¹ * T) i m = ∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ ¬ r < i), T r m := by
      simp only [P, Matrix.mul_apply, upperBidiagDiff_inv_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ ↦ by
        by_cases hir : i ≤ r <;> simp [hir, not_lt.mpr, not_le.mp]
    rw [← hge] at h1; linarith
  have hR_nonpos : ∀ i j : Fin (N + 1), i < j → R i j ≤ 0 := fun i j hij ↦ by
    have hj_pos : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le i.1) (Fin.lt_def.mp hij)
    dsimp only [R]; rw [mul_upperBidiagDiff_apply _ i j]; simp only [hj_pos, ↓reduceDIte]
    let j0 : Fin (N + 1) := ⟨j.1 - 1, by omega⟩; rw [hPinvT_apply i j, hPinvT_apply i j0,
      show (1 - ∑ r ∈ Finset.Iio i, T r j) - (1 - ∑ r ∈ Finset.Iio i, T r j0) =
        ∑ r ∈ Finset.Iio i, (T r j0 - T r j) by rw [Finset.sum_sub_distrib]; ring]
    refine Finset.sum_nonpos fun r hr ↦ ?_; have hr_ne : r ≠ j0 := fun h ↦ by
      have := congrArg Fin.val h; have := Fin.lt_def.mp hij
      have := Fin.lt_def.mp (Finset.mem_Iio.mp hr); dsimp [j0] at *; omega
    have hoff : (T * ogmgFactorCStar N) r j0 ≤ 0 := (hasNonposOffDiag_iff.mp hOffTC) r j0 hr_ne
    have hj0N : j0.1 < N := by dsimp [j0]; have := j.2; omega
    rw [show (T * ogmgFactorCStar N) r j0 = (P * Tᵀ) j0 r by
        rw [show T * ogmgFactorCStar N = (P * Tᵀ)ᵀ by
          rw [ogmgFactorCStar_def, transpose_mul, transpose_transpose], transpose_apply],
      upperBidiagDiff_mul_apply] at hoff; simp only [hj0N, ↓reduceDIte] at hoff
    rw [show (⟨j0.1 + 1, Nat.succ_lt_succ hj0N⟩ : Fin (N + 1)) = j by ext; dsimp [j0]; omega,
      transpose_apply, transpose_apply] at hoff; exact hoff
  have hR_eq : R = Matrix.diagonal (fun i ↦ ogmgFactorTStar N i i) := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagonal_apply_ne _ hij.ne]; have hrow_i := congrFun hRb' i
      rw [onesVec_apply, mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        hR_diag i, hb'_apply i, hTD i, show ∑ k ∈ Finset.univ.erase i, R i k * b' k =
          ∑ k ∈ Finset.Ioi i, R i k * b' k from (Finset.sum_subset
            (fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hk).ne', Finset.mem_univ k⟩)
            fun k hk hnot ↦ by rw [hRu (lt_of_le_of_ne (not_lt.mp (Finset.mem_Ioi.not.mp hnot))
              (Finset.mem_erase.mp hk).1), zero_mul]).symm] at hrow_i
      have hj0 := (Finset.sum_eq_zero_iff_of_nonpos fun k hk ↦
        mul_nonpos_of_nonpos_of_nonneg (hR_nonpos i k (Finset.mem_Ioi.mp hk))
          (hb'_pos k).le).mp (by linarith) j (Finset.mem_Ioi.mpr hij)
      exact (mul_eq_zero.mp hj0).resolve_right (hb'_pos j).ne'
    · rw [diagonal_apply_eq, hR_diag, hdiag]
    · rw [diagonal_apply_ne _ hji.ne', hRu hji]
  have hT_conj : T = P * R * P⁻¹ := by
    dsimp only [R]; simp only [Matrix.mul_assoc, mul_nonsing_inv P hPdet, Matrix.mul_one]
    rw [← Matrix.mul_assoc P, mul_nonsing_inv P hPdet, Matrix.one_mul]
  rw [hT_conj, hR_eq, ← ogmgFactorTStar_eq_conj_diag]

/-- Equality case of the reversed simplex projection (`lem:ogmg-TC-projection`). -/
theorem ogmg_tc_projection_eq {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFeas : IsOGMGTCFeasible W T C (ogmRate N)) {b : Fin (N + 1) → ℝ}
    (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_zero : ∀ i, T i i = 0 → b i = 0) :
    T = ogmgFactorTStar N ∧ C = ogmgFactorCStar N ∧ (∀ i, b i = ogmDeltaStar N i.rev) ∧
    b 0 ^ 2 = ogmRate N ∧ ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 = ogmRate N := by
  obtain ⟨b', hb'_nn, hb'_eq, hb'_zero, hb'0, hb'i⟩ := ogmg_eliminate_W_forward hFeas
  have hbeq := mulVec_eq_unique_of_diag_zero hFeas.2.1.1 (hb_eq.trans hb'_eq.symm) hb_zero hb'_zero
  subst hbeq; let q : Fin (N + 1) → ℝ := (C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N))
  let D : Fin (N + 1) → ℝ := fun i ↦ ∑ j ∈ Finset.Ici i, b j * q j
  let δ : Fin (N + 1) → ℝ := fun k ↦ b k.rev * q k.rev / D 0
  obtain ⟨hD0_ge, hδ_mem, hobj_le, _⟩ := ogmg_tc_projection hFeas hb_eq hb_zero
  change 1 ≤ D 0 at hD0_ge; obtain ⟨hq_nn, hq0, hgreen⟩ := ogmg_green_bounds hFeas.2.1 hb_eq
  change ∀ j, 0 ≤ q j at hq_nn; change q 0 = 1 at hq0
  have hδ_eq : δ = ogmDeltaStar N := (simplexObj_le_ogmRate_iff hδ_mem).mp hobj_le
  have hD0_pos : 0 < D 0 := lt_of_lt_of_le zero_lt_one hD0_ge
  have hbq_pos : ∀ i, 0 < b i * q i := fun i ↦ by
    have hp := ogmDeltaStar_pos N i.rev; rw [← congrFun hδ_eq i.rev] at hp
    exact (div_pos_iff_of_pos_right hD0_pos).mp (by simpa only [δ, Fin.rev_rev] using hp)
  have hb_pos : ∀ i, 0 < b i := fun i ↦
    lt_of_le_of_ne (hb'_nn i) fun h ↦ by have hp := hbq_pos i; rw [← h, zero_mul] at hp; linarith
  have hq_pos : ∀ i, 0 < q i := fun i ↦
    lt_of_le_of_ne (hq_nn i) fun h ↦ by have hp := hbq_pos i; rw [← h, mul_zero] at hp; linarith
  have hTpos : ∀ i, 0 < T i i := fun i ↦
    lt_of_le_of_ne (hFeas.2.1.2.1 i) fun h ↦ (hb_pos i).ne' (hb_zero i h.symm)
  have hδL : δ (Fin.last N) = b 0 / D 0 := by
    change b (Fin.last N).rev * q (Fin.last N).rev / D 0 = b 0 / D 0
    rw [Fin.rev_last, hq0, mul_one]
  have hlast : δ (Fin.last N) ^ 2 = ogmRate N := by
    rw [← simplexTerm_last, hδ_eq, simplexTerm_ogmDeltaStar]
  have hD0_eq1 : D 0 = 1 := by
    have hlast' := hlast; rw [hδL, div_pow] at hlast'
    have hb0_eq := (div_eq_iff (pow_ne_zero 2 hD0_pos.ne')).mp hlast'
    have hD02 : D 0 ^ 2 ≤ 1 := le_of_mul_le_mul_left (by linarith) (ogmRate_pos N)
    nlinarith [hD0_ge, hD02]
  have hb0_tight : b 0 ^ 2 = ogmRate N := by rwa [hδL, hD0_eq1, div_one] at hlast
  have hsum_Iic : ∀ i : Fin (N + 1), ∑ l ∈ Finset.Iic i.rev, δ l = D i := fun i ↦ by
    change (∑ l ∈ Finset.Iic i.rev, b l.rev * q l.rev / D 0) = D i
    rw [← Finset.sum_div, hD0_eq1, div_one, sum_Iic_rev_eq_sum_Ici (fun j ↦ b j * q j) i]
  have hi_tight : ∀ i : Fin (N + 1), i ≠ 0 →
      (T i i / 2) * b i ^ 2 = ogmRate N ∧ q i = 1 ∧ T i i * D i = 1 := fun i hi0 ↦ by
    have hk_lt : i.rev < Fin.last N := by
      rw [Fin.lt_def, Fin.val_rev, Fin.val_last]; have := Fin.pos_iff_ne_zero.mpr hi0; omega
    have hDi_pos : 0 < D i := by
      rw [← hsum_Iic i, hδ_eq, sum_Iic_ogmDeltaStar_of_lt hk_lt]
      have := ogmRate_pos N; have := ogmTheta_pos N i.rev; positivity
    have hterm : simplexTerm δ i.rev = ogmRate N := by rw [hδ_eq, simplexTerm_ogmDeltaStar]
    have hδi : δ i.rev = b i * q i := by
      change b i.rev.rev * q i.rev.rev / D 0 = b i * q i; rw [Fin.rev_rev, hD0_eq1, div_one]
    rw [simplexTerm_of_lt δ hk_lt, hsum_Iic i, hδi] at hterm
    have heq1 : b i ^ 2 * q i ^ 2 = 2 * ogmRate N * D i := by
      linarith [(div_eq_iff (by positivity : (2 * D i : ℝ) ≠ 0)).mp hterm,
        show (b i * q i) ^ 2 = b i ^ 2 * q i ^ 2 by ring]
    obtain ⟨hq1, hqD, hq2D⟩ := hgreen i (hTpos i)
    change q i ≤ 1 at hq1; change q i ≤ T i i * D i at hqD; change q i ^ 2 ≤ T i i * D i at hq2D
    have hchain1 := mul_le_mul_of_nonneg_left hq2D (sq_nonneg (b i))
    have hchain2 : b i ^ 2 * (T i i * D i) ≤ 2 * ogmRate N * D i := by
      linarith [mul_le_mul_of_nonneg_right (by linarith [hb'i i hi0] : T i i * b i ^ 2 ≤
        2 * ogmRate N) hDi_pos.le]
    have hq2_eq : q i ^ 2 = T i i * D i :=
      mul_left_cancel₀ (sq_pos_of_pos (hb_pos i)).ne' (by linarith)
    have htight : (T i i / 2) * b i ^ 2 = ogmRate N := by
      linarith [mul_right_cancel₀ hDi_pos.ne'
        (by linarith : (T i i * b i ^ 2) * D i = (2 * ogmRate N) * D i)]
    have hqi1 : q i = 1 := by
      have h0 : q i * (1 - q i) = 0 :=
        le_antisymm (by nlinarith [hqD, hq2_eq]) (mul_nonneg (hq_pos i).le (by linarith))
      linarith [(mul_eq_zero.mp h0).resolve_left (hq_pos i).ne']
    exact ⟨htight, hqi1, by nlinarith [hq2_eq, hqi1]⟩
  have hq_all1 : ∀ i, q i = 1 := fun i ↦ if hi0 : i = 0 then hi0 ▸ hq0 else (hi_tight i hi0).2.1
  have hb_val : ∀ i, b i = ogmDeltaStar N i.rev := fun i ↦ by
    have hδi : δ i.rev = ogmDeltaStar N i.rev := congrFun hδ_eq i.rev
    change b i.rev.rev * q i.rev.rev / D 0 = ogmDeltaStar N i.rev at hδi
    rwa [Fin.rev_rev, hq_all1 i, mul_one, hD0_eq1, div_one] at hδi
  obtain ⟨_, _, _, hT00, hCu, hCn, hCRow, _, _⟩ := hFeas.2.1
  have hCCol : Cᵀ.mulVec (onesVec (Fin (N + 1))) = stdBasis (Fin.last N) := by
    have hCCinv : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← transpose_mul, hCu.inv_mul, transpose_one]
    rw [show onesVec (Fin (N + 1)) = q by ext i; simp [hq_all1 i]]
    dsimp only [q]; rw [mulVec_mulVec, hCCinv, one_mulVec]
  have hC_eq : C = ogmgFactorCStar N := eq_ogmgFactorCStar_of_row_col_sums hCu hCn hCRow hCCol
  have hT_diag : ∀ i, T i i = ogmgFactorTStar N i i := fun i ↦ by
    by_cases hi0 : i = 0; · subst hi0; rw [hT00, ogmgFactorTStar_apply_zero_zero]
    · have hTD1 := (hi_tight i hi0).2.2
      rw [← hsum_Iic i, hδ_eq, ← ogmgFactorTStar_diag_inv] at hTD1; exact eq_of_mul_inv_eq_one hTD1
  have hTD_b : ∀ i : Fin (N + 1), T i i * (∑ j ∈ Finset.Ici i, b j) = 1 := fun i ↦ by
    rw [← show D i = ∑ j ∈ Finset.Ici i, b j from
      Finset.sum_congr rfl fun j _ ↦ by rw [hq_all1 j, mul_one]]
    by_cases hi0 : i = 0; · subst hi0; rw [hT00, hD0_eq1, one_mul]
    · exact (hi_tight i hi0).2.2
  exact ⟨eq_ogmgFactorTStar_of_diag_and_bidiag (hC_eq ▸ hFeas.2.1) hT_diag hb_eq hb_val hTD_b,
    hC_eq, hb_val, hb0_tight, fun i hi0 ↦ (hi_tight i hi0).1⟩

end TCProjection

/-! ### 4. Uniqueness of limiting optimal factors -/

section LimitingFactors

private lemma tendsto_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
private lemma isOGMGTCFeasible_of_tendsto {N : ℕ} {W : SqMat N} {Tseq Cseq : ℕ → SqMat N}
    {rseq : ℕ → ℝ} {Tlim Clim : SqMat N} {rlim : ℝ}
    (hFeas : ∀ k, IsOGMGTCFeasible W (Tseq k) (Cseq k) (rseq k))
    (hTe : ∀ i j, Tendsto (fun k ↦ Tseq k i j) atTop (nhds (Tlim i j)))
    (hCe : ∀ i j, Tendsto (fun k ↦ Cseq k i j) atTop (nhds (Clim i j)))
    (hr : Tendsto rseq atTop (nhds rlim)) (hr_pos : 0 < rlim) :
    IsOGMGTCFeasible W Tlim Clim rlim := by
  have hAdmk := fun k ↦ (hFeas k).2.1
  have hTCe : ∀ i j, Tendsto (fun k ↦ (Tseq k * Cseq k) i j) atTop (nhds ((Tlim * Clim) i j)) :=
      fun i j ↦ by
    simp only [Matrix.mul_apply]; exact tendsto_sum_local _ fun m _ ↦ (hTe i m).mul (hCe m j)
  have hTCWe : ∀ i j, Tendsto (fun k ↦ (Tseq k * Cseq k * W) i j) atTop
      (nhds ((Tlim * Clim * W) i j)) := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_sum_local _ fun m _ ↦ (hTCe i m).mul tendsto_const_nhds
  have hCu : Clim.IsUnitLowerTriangular := by
    rw [Matrix.isUnitLowerTriangular_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exact tendsto_nhds_unique (hCe i j)
        (tendsto_const_nhds.congr fun k ↦ ((hAdmk k).2.2.2.2.1.apply_of_lt hij).symm)
    · exact tendsto_nhds_unique (hCe i i)
        (tendsto_const_nhds.congr fun k ↦ ((hAdmk k).2.2.2.2.1.apply_diag i).symm)
  have hCRow : Clim.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
    ext i; rw [mulVec_onesVec]; exact tendsto_nhds_unique (tendsto_sum_local _ fun j _ ↦ hCe i j)
      (tendsto_const_nhds.congr fun k ↦ (show ∑ j, Cseq k i j = stdBasis 0 i by
        simpa only [mulVec_onesVec] using congrFun (hAdmk k).2.2.2.2.2.2.1 i).symm)
  have hCol : ∀ j, 0 ≤ ((Climᵀ * Tlimᵀ).mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    have hrew : ∀ T' C' : SqMat N, ((C'ᵀ * T'ᵀ).mulVec (onesVec (Fin (N + 1)))) j =
        ∑ i, (T' * C') i j := fun T' C' ↦ by rw [← transpose_mul, mulVec_onesVec]; simp
    rw [hrew]; exact ge_of_tendsto' (tendsto_sum_local _ fun i _ ↦ hTCe i j) fun k ↦ by
      rw [← hrew]; exact (hAdmk k).2.2.2.2.2.2.2.2 j
  have hAdm : IsOGMGAdmissibleFactors Tlim Clim :=
    ⟨fun i j hij ↦ tendsto_nhds_unique (hTe i j)
        (tendsto_const_nhds.congr fun k ↦ ((hAdmk k).1 hij).symm),
     fun i ↦ ge_of_tendsto' (hTe i i) fun k ↦ (hAdmk k).2.1 i,
     fun i j hij ↦ le_of_tendsto' (hTe i j) fun k ↦ (hAdmk k).2.2.1 i j hij,
     tendsto_nhds_unique (hTe 0 0) (tendsto_const_nhds.congr fun k ↦ ((hAdmk k).2.2.2.1).symm),
     hCu, fun i j hij ↦ le_of_tendsto' (hCe i j) fun k ↦ (hAdmk k).2.2.2.2.2.1 i j hij, hCRow,
     hasNonposOffDiag_iff.mpr fun i j hij ↦ le_of_tendsto' (hTCe i j) fun k ↦
       (hasNonposOffDiag_iff.mp (hAdmk k).2.2.2.2.2.2.2.1) i j hij, hCol⟩
  let Mfn (T' C' : SqMat N) (r' : ℝ) : SqMat N :=
    symMatrix (T' * C' * W) - (1 / 2 : ℝ) • vecMulVec (stdBasis 0) (stdBasis 0) -
      (1 / (2 * r')) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
  have hMe : ∀ i j, Tendsto (fun k ↦ Mfn (Tseq k) (Cseq k) (rseq k) i j)
      atTop (nhds (Mfn Tlim Clim rlim i j)) := fun i j ↦ by
    simp only [Mfn, Matrix.sub_apply, Matrix.smul_apply, symMatrix_apply, smul_eq_mul]
    have hrinv : Tendsto (fun k ↦ 1 / (2 * rseq k)) atTop (nhds (1 / (2 * rlim))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hr) (by positivity)
    exact ((((hTCWe i j).add (hTCWe j i)).div_const 2).sub_const _).sub (hrinv.mul_const _)
  have hHerm : (Mfn Tlim Clim rlim).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial]
    exact tendsto_nhds_unique (hMe j i) ((hMe i j).congr fun k ↦ by
      have hHk : (Mfn (Tseq k) (Cseq k) (rseq k))ᴴ = Mfn (Tseq k) (Cseq k) (rseq k) :=
        (hFeas k).2.2.1.1
      simpa only [conjTranspose_apply, star_trivial] using (congrFun (congrFun hHk i) j).symm)
  have hPSD : (Mfn Tlim Clim rlim).PosSemidef := ⟨hHerm, fun x ↦
    ge_of_tendsto' (tendsto_sum_local x.support fun i _ ↦ tendsto_sum_local x.support fun j _ ↦
      (tendsto_const_nhds.mul (hMe i j)).mul tendsto_const_nhds) fun k ↦ (hFeas k).2.2.1.2 x⟩
  exact ⟨(hFeas 0).1, hAdm, hPSD, hr_pos⟩

/-- Uniqueness of limiting optimal factors (`prop:ogmg-limiting-factors`,
`app:limiting-factors`). -/
theorem tendsto_ogmgFactors_of_tendsto_rate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {Tseq Cseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {rseq : ℕ → ℝ}
    (hFeas : ∀ k, IsOGMGTCFeasible W (Tseq k) (Cseq k) (rseq k))
    (hr : Tendsto rseq atTop (nhds (ogmRate N))) :
    Tendsto Tseq atTop (nhds (ogmgFactorTStar N)) ∧
      Tendsto Cseq atTop (nhds (ogmgFactorCStar N)) := by
  let bseq : ℕ → Fin (N + 1) → ℝ := fun k ↦ Classical.choose (ogmg_eliminate_W_forward (hFeas k))
  have hb_spec := fun k ↦ Classical.choose_spec (ogmg_eliminate_W_forward (hFeas k))
  let qseq : ℕ → Fin (N + 1) → ℝ := fun k ↦ (((Cseq k)⁻¹)ᵀ).mulVec (stdBasis (Fin.last N))
  let Dseq : ℕ → Fin (N + 1) → ℝ := fun k i ↦ ∑ j ∈ Finset.Ici i, bseq k j * qseq k j
  let δseq : ℕ → Fin (N + 1) → ℝ := fun k l ↦ bseq k l.rev * qseq k l.rev / Dseq k 0
  have hproj := fun k ↦ ogmg_tc_projection (hFeas k) (hb_spec k).2.1 (hb_spec k).2.2.1
  have hδ_lim : Tendsto δseq atTop (nhds (ogmDeltaStar N)) :=
    tendsto_ogmDeltaStar_of_simplexObj_le_tendsto (fun k ↦ (hproj k).2.1)
      (fun k ↦ (hproj k).2.2.1) hr
  have hδL_lim : Tendsto (fun k ↦ δseq k (Fin.last N)) atTop (nhds (Real.sqrt (ogmRate N))) := by
    simpa only [ogmDeltaStar_last] using tendsto_pi_nhds.mp hδ_lim (Fin.last N)
  have hD0_lim : Tendsto (fun k ↦ Dseq k 0) atTop (nhds 1) := by
    have hpos : Real.sqrt (ogmRate N) ≠ 0 := (Real.sqrt_pos.mpr (ogmRate_pos N)).ne'
    have hsr : Tendsto (fun k ↦ Real.sqrt (rseq k)) atTop (nhds (Real.sqrt (ogmRate N))) := by
      simpa only [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hr
    have hup_lim : Tendsto (fun k ↦ Real.sqrt (rseq k) / δseq k (Fin.last N)) atTop (nhds 1) := by
      rw [← div_self hpos]; exact hsr.div hδL_lim hpos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun k ↦ (hproj k).1) ?_
    filter_upwards [hδL_lim.eventually (lt_mem_nhds (Real.sqrt_pos.mpr (ogmRate_pos N)))] with k hk
    have hq0 : qseq k 0 = 1 := (ogmg_green_bounds (hFeas k).2.1 (hb_spec k).2.1).2.1
    have hD0_pos : 0 < Dseq k 0 := lt_of_lt_of_le zero_lt_one (hproj k).1
    have hδL_eq : δseq k (Fin.last N) = bseq k 0 / Dseq k 0 := by
      change bseq k (Fin.last N).rev * qseq k (Fin.last N).rev / Dseq k 0 = _; simp [hq0]
    rw [le_div_iff₀ hk, hδL_eq, mul_div_cancel₀ _ hD0_pos.ne']
    exact Real.le_sqrt_of_sq_le (hb_spec k).2.2.2.1
  have hbq_ev : ∀ᶠ k in atTop, rseq k ≤ ogmRate N + 1 ∧
      ∀ i : Fin (N + 1), ogmDeltaStar N i.rev / 2 ≤ bseq k i * qseq k i := by
    refine (hr.eventually (ge_mem_nhds (by linarith))).and (eventually_all.mpr fun i ↦ ?_)
    have hbq_lim : Tendsto (fun k ↦ bseq k i * qseq k i) atTop (nhds (ogmDeltaStar N i.rev)) := by
      simpa only [one_mul] using (hD0_lim.mul (tendsto_pi_nhds.mp hδ_lim i.rev)).congr fun k ↦ by
        have hD0_ne : Dseq k 0 ≠ 0 := (lt_of_lt_of_le zero_lt_one (hproj k).1).ne'
        dsimp only [δseq]; rw [Fin.rev_rev, mul_div_cancel₀ _ hD0_ne]
    exact hbq_lim.eventually (le_mem_nhds (by linarith [ogmDeltaStar_pos N i.rev]))
  let B : ℝ := 1 + ∑ i : Fin (N + 1), 8 * (ogmRate N + 1) / ogmDeltaStar N i.rev ^ 2
  have hB_ge1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by
    have := ogmRate_pos N; have := ogmDeltaStar_pos N i.rev; positivity)
  let BoxFn : Set (Fin (N + 1) → Fin (N + 1) → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  let pairSeq : ℕ → (Fin (N + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → Fin (N + 1) → ℝ) :=
    fun k ↦ (fun i j ↦ Tseq k i j, fun i j ↦ Cseq k i j)
  have hBox_ev : ∀ᶠ k in atTop, pairSeq k ∈ BoxFn ×ˢ BoxFn := by
    filter_upwards [hbq_ev] with k ⟨hr_le, hbq_le⟩; have hAdm := (hFeas k).2.1
    have hTdiag_le : ∀ i : Fin (N + 1), Tseq k i i ≤ B := fun i ↦ by
      by_cases hi0 : i = 0; · subst hi0; rw [hAdm.2.2.2.1]; exact hB_ge1
      · have hpos_half : 0 < ogmDeltaStar N i.rev / 2 := half_pos (ogmDeltaStar_pos N i.rev)
        have hbi_ne : bseq k i ≠ 0 := fun h0 ↦ by
          have := hbq_le i; rw [h0, zero_mul] at this; linarith
        have hTi_pos : 0 < Tseq k i i := lt_of_le_of_ne (hAdm.2.1 i)
          (Ne.symm fun h0 ↦ hbi_ne ((hb_spec k).2.2.1 i h0))
        have hqi1 : qseq k i ≤ 1 := ((ogmg_green_bounds hAdm (hb_spec k).2.1).2.2 i hTi_pos).1
        have hsq_ge : (ogmDeltaStar N i.rev / 2) ^ 2 ≤ bseq k i ^ 2 :=
          pow_le_pow_left₀ hpos_half.le (by nlinarith [(hb_spec k).1 i, hbq_le i, hqi1]) 2
        have hTi_bound : Tseq k i i ≤ 8 * (ogmRate N + 1) / ogmDeltaStar N i.rev ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (ogmDeltaStar_pos N i.rev))]
          nlinarith [hTi_pos.le, hsq_ge, (hb_spec k).2.2.2.2 i hi0, hr_le]
        have hle_sum := Finset.single_le_sum (f := fun m : Fin (N + 1) ↦
            8 * (ogmRate N + 1) / ogmDeltaStar N m.rev ^ 2) (fun m _ ↦ by
              have := ogmRate_pos N; have := ogmDeltaStar_pos N m.rev; positivity)
          (Finset.mem_univ i); linarith
    have hT_off_np : ∀ m j, m ≠ j → Tseq k m j ≤ 0 := fun m j hmj ↦
      (lt_or_gt_of_ne hmj).elim (hAdm.2.2.1 m j) fun hgt ↦ (hAdm.1 hgt).le
    have hC_off_np : ∀ i m, m ≠ i → Cseq k i m ≤ 0 := fun i m hmi ↦
      (lt_or_gt_of_ne hmi).elim (hAdm.2.2.2.2.2.1 i m) fun hgt ↦ (hAdm.2.2.2.2.1.apply_of_lt hgt).le
    refine ⟨fun i _ j _ ↦ ?_, fun i _ j _ ↦ ?_⟩
    · dsimp only [pairSeq]; by_cases hij : i = j
      · subst hij; exact ⟨by linarith [hAdm.2.1 i], hTdiag_le i⟩
      · refine ⟨?_, (hT_off_np i j hij).trans (by linarith)⟩
        have hcol := hAdm.transpose_mulVec_onesVec_nonneg j
        rw [transpose_mulVec_onesVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)] at hcol
        linarith [hTdiag_le j, Finset.sum_nonpos (s := (Finset.univ.erase j).erase i) fun m hm ↦
          hT_off_np m j (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1]
    · dsimp only [pairSeq]; rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hAdm.2.2.2.2.1.apply_of_lt hij]; exact ⟨by linarith, by linarith⟩
      · rw [hAdm.2.2.2.2.1.apply_diag i]; exact ⟨by linarith, hB_ge1⟩
      · refine ⟨?_, (hC_off_np i j hji.ne).trans (by linarith)⟩
        have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hji).ne'
        have hrow0 : ∑ m : Fin (N + 1), Cseq k i m = 0 := by
          have hrw := congrFun hAdm.2.2.2.2.2.2.1 i
          rwa [mulVec_onesVec, stdBasis_apply_ne hi0] at hrw
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hAdm.2.2.2.2.1.apply_diag i,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji.ne, Finset.mem_univ j⟩)] at hrow0
        linarith [Finset.sum_nonpos (s := (Finset.univ.erase i).erase j) fun m hm ↦
          hC_off_np i m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1]
  have hComp : IsCompact (BoxFn ×ˢ BoxFn) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hPairLim : Tendsto pairSeq atTop
      (nhds (fun i j ↦ ogmgFactorTStar N i j, fun i j ↦ ogmgFactorCStar N i j)) := by
    rw [Filter.tendsto_def]; intro U hU; by_contra hnot
    obtain ⟨φ, hφ, hφU⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hφ.tendsto_atTop.eventually hBox_ev)
    obtain ⟨Plim, _, ψ, hψ, hconv⟩ :=
      hComp.tendsto_subseq fun m ↦ hM₀ (m + M₀) (Nat.le_add_left M₀ m)
    let η : ℕ → ℕ := fun m ↦ φ (ψ m + M₀)
    have hη : StrictMono η := hφ.comp fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) M₀
    have hconv1 : Tendsto (fun m i j ↦ Tseq (η m) i j) atTop (nhds Plim.1) := by
      simpa only [Function.comp_def, pairSeq] using (continuous_fst.tendsto Plim).comp hconv
    have hconv2 : Tendsto (fun m i j ↦ Cseq (η m) i j) atTop (nhds Plim.2) := by
      simpa only [Function.comp_def, pairSeq] using (continuous_snd.tendsto Plim).comp hconv
    have hLimFeas := isOGMGTCFeasible_of_tendsto (Tlim := Matrix.of Plim.1)
      (Clim := Matrix.of Plim.2) (fun m ↦ hFeas (η m))
      (fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv1 i) j)
      (fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv2 i) j)
      (hr.comp hη.tendsto_atTop) (ogmRate_pos N)
    obtain ⟨bLim, _, hbLim_eq, hbLim_zero, _, _⟩ := ogmg_eliminate_W_forward hLimFeas
    obtain ⟨hT_eq, hC_eq, _, _, _⟩ := ogmg_tc_projection_eq hLimFeas hbLim_eq hbLim_zero
    rw [show Plim = (fun i j ↦ ogmgFactorTStar N i j, fun i j ↦ ogmgFactorCStar N i j) from
      Prod.ext (funext fun i ↦ funext fun j ↦ congrFun (congrFun hT_eq i) j)
        (funext fun i ↦ funext fun j ↦ congrFun (congrFun hC_eq i) j)] at hconv
    obtain ⟨m, hm⟩ := (hconv.eventually hU).exists; exact hφU (ψ m + M₀) hm
  exact ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hPairLim) i) j,
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hPairLim) i) j⟩

end LimitingFactors

/-! ### 5. Rediscovery of OGM-G via H-duality and minimax optimality -/

section DiscoveryAndMainTheorem

private lemma upperBidiagDiff_inv_transpose_mulVec_stdBasis_zero (N : ℕ) :
    ((upperBidiagDiff N)⁻¹)ᵀ.mulVec (stdBasis 0) = onesVec (Fin (N + 1)) := by
  ext i; simp [mulVec, dotProduct_stdBasis_right, upperBidiagDiff_inv_apply]
private lemma ogmgFactorCStar_mulVec_onesVec (N : ℕ) :
    (ogmgFactorCStar N).mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
  rw [← upperBidiagDiff_inv_transpose_mulVec_stdBasis_zero, mulVec_mulVec, ogmgFactorCStar_def,
    ← transpose_mul, nonsing_inv_mul _ (upperBidiagDiff_isUpperUnitriangular N).isUnit_det,
    transpose_one, one_mulVec]
private lemma upperBidiagDiff_inv_mulVec_stdBasis_last (N : ℕ) :
    (upperBidiagDiff N)⁻¹.mulVec (stdBasis (Fin.last N)) = onesVec (Fin (N + 1)) := by
  ext i; simp [mulVec, dotProduct_stdBasis_right, upperBidiagDiff_inv_apply, Fin.le_last i]
private lemma upperBidiagDiff_mulVec_onesVec (N : ℕ) :
    (upperBidiagDiff N).mulVec (onesVec (Fin (N + 1))) = stdBasis (Fin.last N) := by
  rw [← upperBidiagDiff_inv_mulVec_stdBasis_last, mulVec_mulVec,
    mul_nonsing_inv _ (upperBidiagDiff_isUpperUnitriangular N).isUnit_det, one_mulVec]

/-- `(ogmgFactorTStar N, ogmgFactorCStar N)` satisfies `IsOGMGAdmissibleFactors`
(`subsec:discovering-ogmg`). -/
theorem ogmgFactorsStar_admissible (N : ℕ) :
    IsOGMGAdmissibleFactors (ogmgFactorTStar N) (ogmgFactorCStar N) := by
  have hdiag_mono : ∀ {i j : Fin (N + 1)}, i ≤ j →
      ogmgFactorTStar N i i ≤ ogmgFactorTStar N j j := fun hij ↦ by
    rw [← inv_le_inv₀ (ogmgFactorTStar_diag_pos N _) (ogmgFactorTStar_diag_pos N _),
      ogmgFactorTStar_diag_inv, ogmgFactorTStar_diag_inv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr
      (Fin.rev_le_rev.mpr hij)) fun k _ _ ↦ (ogmDeltaStar_pos N k).le
  have hTn : ∀ i j, i < j → ogmgFactorTStar N i j ≤ 0 := fun i j hij ↦ by
    rw [ogmgFactorTStar_apply_of_lt hij]
    linarith [hdiag_mono (Fin.le_iff_val_le_val.mpr (Nat.le_succ _) :
      i ≤ ⟨i.1 + 1, Nat.lt_of_le_of_lt hij j.2⟩)]
  have hCn : ∀ i j, j < i → ogmgFactorCStar N i j ≤ 0 := fun i j hji ↦ by
    simp only [ogmgFactorCStar_apply, hji.ne, ↓reduceIte]; split_ifs <;> norm_num
  have hOffTC : HasNonposOffDiag (ogmgFactorTStar N * ogmgFactorCStar N) := by
    rw [hasNonposOffDiag_iff]; intro i j hij
    have hTP : (ogmgFactorTStar N * ogmgFactorCStar N) i j =
        (upperBidiagDiff N * (ogmgFactorTStar N)ᵀ) j i := by
      rw [show ogmgFactorTStar N * ogmgFactorCStar N = (upperBidiagDiff N * (ogmgFactorTStar N)ᵀ)ᵀ
        by rw [ogmgFactorCStar_def, transpose_mul, transpose_transpose], transpose_apply]
    rw [hTP, upperBidiagDiff_mul_apply]; split_ifs with hjN
    · simp only [transpose_apply]; let j1 : Fin (N + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hjN⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hlt1 : i < j1 := lt_trans hlt (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
        rw [ogmgFactorTStar_apply_of_lt hlt, ogmgFactorTStar_apply_of_lt hlt1]; linarith
      · rw [ogmgFactorTStar_isUpperTriangular N hgt]
        rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hgt) : j1 ≤ i) with
          rfl | hj1_lt
        · linarith [ogmgFactorTStar_diag_pos N j1]
        · rw [ogmgFactorTStar_isUpperTriangular N hj1_lt]; norm_num
    · have hjEq : j = Fin.last N := by ext; simp; omega
      subst hjEq; rw [transpose_apply]
      exact hTn i (Fin.last N) (lt_of_le_of_ne (Fin.le_last i) hij)
  have hTCol : (ogmgFactorTStar N)ᵀ.mulVec (onesVec (Fin (N + 1))) = onesVec (Fin (N + 1)) := by
    have htr : (ogmgFactorTStar N)ᵀ = ((upperBidiagDiff N)⁻¹)ᵀ *
        Matrix.diagonal (fun i ↦ ogmgFactorTStar N i i) * ogmgFactorCStar N := by
      conv_lhs => rw [ogmgFactorTStar_eq_conj_diag]
      rw [ogmgFactorCStar_def]; simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    have hde0 : (Matrix.diagonal (fun i ↦ ogmgFactorTStar N i i)).mulVec (stdBasis 0) =
        stdBasis 0 := by
      ext k; rw [mulVec, dotProduct_stdBasis_right]
      by_cases hk : k = 0 <;> [subst hk; skip] <;> simp [diagonal_apply_ne, stdBasis_apply_ne, *]
    rw [htr, ← mulVec_mulVec, ogmgFactorCStar_mulVec_onesVec, ← mulVec_mulVec, hde0,
      upperBidiagDiff_inv_transpose_mulVec_stdBasis_zero]
  have hColTC : ∀ j, 0 ≤ (((ogmgFactorCStar N)ᵀ * (ogmgFactorTStar N)ᵀ).mulVec
      (onesVec (Fin (N + 1)))) j := fun j ↦ by
    rw [← mulVec_mulVec, hTCol, ogmgFactorCStar_def, transpose_transpose,
      upperBidiagDiff_mulVec_onesVec, stdBasis_apply]; by_cases hj : j = Fin.last N <;> simp [hj]
  exact ⟨ogmgFactorTStar_isUpperTriangular N, fun i ↦ (ogmgFactorTStar_diag_pos N i).le, hTn,
    ogmgFactorTStar_apply_zero_zero N, ogmgFactorCStar_isUnitLowerTriangular N, hCn,
    ogmgFactorCStar_mulVec_onesVec N, hOffTC, hColTC⟩
private noncomputable def ogmgDStar (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.Iic i.rev, ogmDeltaStar N k
private lemma ogmgFactorTStar_inv_eq_conj (N : ℕ) : (ogmgFactorTStar N)⁻¹ =
    upperBidiagDiff N * Matrix.diagonal (ogmgDStar N) * (upperBidiagDiff N)⁻¹ := by
  let P := upperBidiagDiff N; have hPdet := (upperBidiagDiff_isUpperUnitriangular N).isUnit_det
  refine Matrix.inv_eq_right_inv ?_; rw [ogmgFactorTStar_eq_conj_diag]
  have hDD :
      Matrix.diagonal (fun i ↦ ogmgFactorTStar N i i) * Matrix.diagonal (ogmgDStar N) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, one_apply_eq, ogmgDStar, ← ogmgFactorTStar_diag_inv,
        mul_inv_cancel₀ (ogmgFactorTStar_diag_pos N i).ne']
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  change (P * _ * P⁻¹) * (P * _ * P⁻¹) = 1
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P⁻¹, nonsing_inv_mul P hPdet, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ P⁻¹, hDD, Matrix.one_mul, mul_nonsing_inv P hPdet]

/-- Explicit backward-solution identity `(T_G^⋆)⁻¹ *ᵥ e_N = J δ^⋆` (`subsec:discovering-ogmg`). -/
theorem ogmgFactorTStar_inv_mulVec_stdBasis_last (N : ℕ) :
    (ogmgFactorTStar N)⁻¹.mulVec (stdBasis (Fin.last N)) = fun i ↦ ogmDeltaStar N i.rev := by
  rw [ogmgFactorTStar_inv_eq_conj, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    upperBidiagDiff_inv_mulVec_stdBasis_last,
    show (Matrix.diagonal (ogmgDStar N)).mulVec (onesVec (Fin (N + 1))) = ogmgDStar N by
      ext k; simp [mulVec, dotProduct, diagonal_apply]]
  ext i; change (upperBidiagDiff N * Matrix.of (fun k (_ : Fin (N + 1)) ↦ ogmgDStar N k)) i 0 = _
  rw [upperBidiagDiff_mul_apply]; split_ifs with hiN
  · simp only [Matrix.of_apply, ogmgDStar]; let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
    have hnot : i.rev ∉ Finset.Iic i1.rev := by simp [Fin.le_iff_val_le_val, Fin.val_rev, i1]; omega
    have hins : Finset.Iic i.rev = insert i.rev (Finset.Iic i1.rev) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
        Fin.val_rev, i1]; omega
    rw [hins, Finset.sum_insert hnot]; ring
  · have hiEq : i = Fin.last N := by ext; simp; omega
    subst hiEq; simp only [Matrix.of_apply, ogmgDStar, Fin.rev_last]
    rw [← bot_eq_zero, Finset.Iic_bot, Finset.sum_singleton]
private lemma ogmgFactorTStar_mulVec_rev_ogmDeltaStar (N : ℕ) :
    (ogmgFactorTStar N).mulVec (fun i ↦ ogmDeltaStar N i.rev) = stdBasis (Fin.last N) := by
  rw [← ogmgFactorTStar_inv_mulVec_stdBasis_last, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_det_of_isUpperTriangular_pos_diag
      (ogmgFactorTStar_isUpperTriangular N) (ogmgFactorTStar_diag_pos N)), one_mulVec]

/-- Exact H-dual completion formula for `C_G^⋆ * W_{\mathtt{OGM-G}} * (T_G^⋆)⁻ᵀ`
(`subsec:discovering-ogmg`). -/
theorem ogmg_hDual_completion (N : ℕ) (i j : Fin (N + 1)) :
    (ogmgFactorCStar N * ogmgMatrix N * ((ogmgFactorTStar N)⁻¹)ᵀ) i j =
      if i = j then (ogmgFactorTStar N i i)⁻¹
      else if j < i then (ogmDeltaStar N i.rev * ogmDeltaStar N j.rev) / ogmRate N else 0 := by
  let P := upperBidiagDiff N; let J := revMatrix N
  have hPdet := (upperBidiagDiff_isUpperUnitriangular N).isUnit_det
  let dF : Fin (N + 1) → ℝ := fun n ↦ ∑ k ∈ Finset.Iic n, ogmDeltaStar N k
  have hCS : ogmgFactorCStar N * cumRevMatrix N = J := by
    rw [ogmgFactorCStar_def, cumRevMatrix_eq_upperBidiagDiff_inv_transpose_mul_revMatrix,
      ← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul P hPdet, transpose_one, Matrix.one_mul]
  have hJD : J * Matrix.diagonal (ogmgDStar N) = Matrix.diagonal dF * J := by
    ext a c; rw [revMatrix_mul_apply, mul_revMatrix_apply]; by_cases hac : a.rev = c
    · subst hac; simp [ogmgDStar, dF, Fin.rev_rev]
    · rw [diagonal_apply_ne _ hac, diagonal_apply_ne _ (fun h ↦ hac (by rw [h, Fin.rev_rev]))]
  have hST : (cumRevMatrix N)⁻¹ * ((ogmgFactorTStar N)⁻¹)ᵀ = Matrix.diagonal dF * P * J := by
    have hPP : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hPdet, transpose_one]
    rw [cumRevMatrix_inv_eq_revMatrix_mul_upperBidiagDiff_transpose, ogmgFactorTStar_inv_eq_conj]
    simp only [J, P, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ, hPP, Matrix.one_mul, ← Matrix.mul_assoc J, hJD, Matrix.mul_assoc,
      revMatrix_mul_upperBidiagDiff_transpose, ← Matrix.mul_assoc]
  have hY : ogmgFactorCStar N * ogmgMatrix N * ((ogmgFactorTStar N)⁻¹)ᵀ =
      J * (Pᵀ * (Matrix.diagonal dF * ogmMatrix N))ᵀ * J := by
    rw [ogmgMatrix_def, hDualMatrix_def]; simp only [Matrix.mul_assoc, hST]
    rw [← Matrix.mul_assoc (ogmgFactorCStar N), hCS]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [hY, mul_revMatrix_apply, revMatrix_mul_apply, transpose_apply]
  let A : SqMat N := Matrix.diagonal dF * ogmMatrix N
  have hPA : ∀ m l : Fin (N + 1), (Pᵀ * A) m l = if hm : 0 < m.1 then
      dF m * ogmMatrix N m l - dF ⟨m.1 - 1, by omega⟩ * ogmMatrix N ⟨m.1 - 1, by omega⟩ l
      else dF 0 * ogmMatrix N 0 l := fun m l ↦ by
    have ht : (Pᵀ * A) m l = (Aᵀ * P) l m := by
      rw [show Pᵀ * A = (Aᵀ * P)ᵀ by rw [transpose_mul, transpose_transpose], transpose_apply]
    rw [ht, mul_upperBidiagDiff_apply]; split_ifs <;> simp [A, diagonal_mul]
  rw [hPA j.rev i.rev]
  have hdF_lt : ∀ {k l : Fin (N + 1)}, k < Fin.last N → l ≤ k → dF k * ogmMatrix N k l =
      2 * ogmRate N * (ogmTheta N l ^ 2 +
        2 * ogmTheta N l * (ogmTheta N k ^ 2 - ogmTheta N l ^ 2)) := fun {k l} hk hlk ↦ by
    have hdFk : dF k = 2 * ogmRate N * ogmTheta N k ^ 2 := sum_Iic_ogmDeltaStar_of_lt hk
    rcases eq_or_lt_of_le hlk with rfl | hlt
    · rw [hdFk, ogmMatrix_apply_diag]; ring
    · rw [hdFk, ogmMatrix_apply_lt_lt hlt hk]; field_simp [(ogmTheta_pos N k).ne']
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hml : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    simp only [hij.ne, not_lt_of_gt hij, ↓reduceIte]; split_ifs with hm
    · have hm0 : (⟨j.rev.1 - 1, by omega⟩ : Fin (N + 1)) < i.rev :=
        lt_trans (Fin.lt_def.mpr (Nat.sub_lt hm zero_lt_one)) hml
      rw [ogmMatrix_apply_of_lt hml, ogmMatrix_apply_of_lt hm0]; ring
    · have hm0 : j.rev = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hm)
      rw [hm0] at hml; rw [ogmMatrix_apply_of_lt hml, mul_zero]
  · simp only [↓reduceIte, ogmgFactorTStar_diag_inv]; split_ifs with hm
    · have hm0 : (⟨i.rev.1 - 1, by omega⟩ : Fin (N + 1)) < i.rev :=
        Fin.lt_def.mpr (Nat.sub_lt hm zero_lt_one)
      rw [ogmMatrix_apply_diag, ogmMatrix_apply_of_lt hm0]; simp [dF]
    · have hm0 : i.rev = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hm)
      rw [hm0, ogmMatrix_apply_diag, mul_one]
  · have hlm : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
    have hm_pos : 0 < j.rev.1 := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlm)
    simp only [hji.ne', hji, hm_pos, ↓reduceIte, ↓reduceDIte]
    let m0 : Fin (N + 1) := ⟨j.rev.1 - 1, by omega⟩
    rw [show (⟨j.rev.1 - 1, by omega⟩ : Fin (N + 1)) = m0 from rfl]
    have hlm0 : i.rev ≤ m0 := by
      rw [Fin.le_iff_val_le_val]; have := Fin.lt_def.mp hlm; dsimp [m0]; omega
    have hm0_lt : m0 < Fin.last N := by rw [Fin.lt_def]; dsimp [m0]; have := j.rev.2; omega
    have hl_lt : i.rev < Fin.last N := lt_of_le_of_lt hlm0 hm0_lt
    rw [hdF_lt hm0_lt hlm0, ogmDeltaStar_of_lt hl_lt]
    by_cases hmN : j.rev < Fin.last N
    · rw [hdF_lt hmN hlm.le, ogmDeltaStar_of_lt hmN]
      have hq' : ogmTheta N j.rev ^ 2 = ogmTheta N j.rev + ogmTheta N m0 ^ 2 := by
        linarith [ogmTheta_quad_lt (i := j.rev) (by omega) (Fin.lt_def.mp hmN)]
      rw [hq']; field_simp [(ogmRate_pos N).ne']; ring
    · have hmEq : j.rev = Fin.last N := le_antisymm (Fin.le_last _) (not_lt.mp hmN)
      have hN1 : 1 ≤ N := by have := Fin.lt_def.mp hl_lt; simp at this; omega
      have hm0Eq : m0 = ⟨N - 1, by omega⟩ := by
        ext; dsimp [m0]; have := congrArg Fin.val hmEq; simp at this; omega
      have hdFL : dF (Fin.last N) = 1 := by simp [dF, Iic_last_fin, sum_ogmDeltaStar]
      have hq' : ogmTheta N (Fin.last N) ^ 2 =
          ogmTheta N (Fin.last N) + 2 * ogmTheta N ⟨N - 1, by omega⟩ ^ 2 := by
        linarith [ogmTheta_quad_last hN1]
      rw [hmEq, hm0Eq, hdFL, one_mul, ogmMatrix_apply_last_of_lt hl_lt, ogmDeltaStar_last,
        sqrt_ogmRate, ogmRate_def]; field_simp [(ogmTheta_pos N (Fin.last N)).ne']; rw [hq']; ring

/-- Feasibility of `ogmgMatrix N` with `(ogmgFactorTStar N, ogmgFactorCStar N)` at `ogmRate N`
(`subsec:discovering-ogmg`). -/
theorem ogmgMatrix_tc_feasible (N : ℕ) :
    IsOGMGTCFeasible (ogmgMatrix N) (ogmgFactorTStar N) (ogmgFactorCStar N) (ogmRate N) := by
  let T := ogmgFactorTStar N; let C := ogmgFactorCStar N; let r := ogmRate N
  let b : Fin (N + 1) → ℝ := fun i ↦ ogmDeltaStar N i.rev
  have hTpos := ogmgFactorTStar_diag_pos N
  have hTdet := isUnit_det_of_isUpperTriangular_pos_diag (ogmgFactorTStar_isUpperTriangular N) hTpos
  have hb0 : b 0 ^ 2 = r := by
    dsimp only [b, r]; rw [Fin.rev_zero, ogmDeltaStar_last, Real.sq_sqrt (ogmRate_pos N).le]
  have hbi : ∀ i : Fin (N + 1), i ≠ 0 → (T i i / 2) * b i ^ 2 = r := fun i hi0 ↦ by
    have hlt : i.rev < Fin.last N := by
      rw [Fin.lt_def, Fin.val_rev, Fin.val_last]; have := Fin.pos_iff_ne_zero.mpr hi0; omega
    dsimp only [T, b, r]; rw [ogmgFactorTStar_apply_diag_of_ne_zero hi0, ogmDeltaStar_of_lt hlt]
    have := (ogmTheta_pos N i.rev).ne'; have := (ogmRate_pos N).ne'; field_simp
  have hFeas := ogmg_eliminate_W_backward_explicit (ogmgFactorsStar_admissible N) (ogmRate_pos N)
    (ogmgFactorTStar_mulVec_rev_ogmDeltaStar N) (fun i h0 ↦ absurd h0 (hTpos i).ne') hb0.le
    fun i hi0 ↦ (hbi i hi0).le
  have hCW : C * ogmgMatrix N * (T⁻¹)ᵀ = ogmgCompletionMatrix T b r := by
    ext i j; rw [ogmg_hDual_completion N i j]
    simp only [ogmgCompletionMatrix, Matrix.of_apply, (hTpos i).ne', ↓reduceIte, T, b, r]
  have hX : (Matrix.of fun i j ↦ if T i i = 0 then (if i = j then 1 else 0)
      else (ogmgCompletionMatrix T b r * Tᵀ) i j) = ogmgCompletionMatrix T b r * Tᵀ := by
    ext i j; simp [T, (hTpos i).ne']
  have hW_eq : C⁻¹ * (ogmgCompletionMatrix T b r * Tᵀ) = ogmgMatrix N := by
    have hTT : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv T hTdet, transpose_one]
    rw [← hCW]; simp only [Matrix.mul_assoc, hTT, Matrix.mul_one]
    rw [← Matrix.mul_assoc, (ogmgFactorCStar_isUnitLowerTriangular N).inv_mul, Matrix.one_mul]
  rwa [hX, hW_eq] at hFeas

/-- Dual PEP upper bound `gradDualPEPVal (ogmgMatrix N) ≤ ogmRate N`. -/
theorem gradDualPEPVal_ogmgMatrix_le (N : ℕ) : gradDualPEPVal (ogmgMatrix N) ≤ ogmRate N := by
  rw [gradDualPEPVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h.nonneg⟩ ⟨_, (ogmgMatrix_tc_feasible N).isGradDualPEPFeasible⟩

/-- Dimension-free worst-case guarantee `worstCaseSuboptToGrad d (ogmgMatrix N) ≤ ogmRate N`. -/
theorem worstCaseSuboptToGrad_ogmgMatrix_le (d N : ℕ) :
    worstCaseSuboptToGrad d (ogmgMatrix N) ≤ ogmRate N :=
  (worstCaseSuboptToGrad_le_gradPrimalPEPVal d (ogmgMatrix N)).trans
    ((gradPrimalPEPVal_le_gradDualPEPVal (ogmgMatrix_isUnitLowerTriangular N)).trans
      (gradDualPEPVal_ogmgMatrix_le N))
private lemma ogmRate_le_gradDualPEPVal {N : ℕ} {W : SqMat N} (hW : W.IsUnitLowerTriangular) :
    ogmRate N ≤ gradDualPEPVal W := by
  obtain ⟨Λseq, rseq, hseq, hr⟩ := exists_pos_gradDualPEPFeasible_seq hW
  exact ge_of_tendsto' hr fun k ↦ by
    obtain ⟨_, _, _, hTC⟩ := (hseq k).2.exists_ogmgTCFeasible hW (hseq k).1; exact hTC.ogmRate_le

/-- Universal lower bound `ogmRate N ≤ worstCaseSuboptToGrad d W` for `N + 2 ≤ d`
(`thm:subopttograd`). -/
theorem ogmRate_le_worstCaseSuboptToGrad {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    ogmRate N ≤ worstCaseSuboptToGrad d W := by
  rw [worstCaseSuboptToGrad_eq_gradDualPEPVal hd (mem_fixedStepMethods_iff.mp hW)]
  exact ogmRate_le_gradDualPEPVal (mem_fixedStepMethods_iff.mp hW)

/-- Exact worst-case suboptimality-to-gradient rate of `ogmgMatrix N` when `N + 2 ≤ d`
(`thm:subopttograd`). -/
theorem worstCaseSuboptToGrad_ogmgMatrix {N d : ℕ} (hd : N + 2 ≤ d) :
    worstCaseSuboptToGrad d (ogmgMatrix N) = ogmRate N :=
  le_antisymm (worstCaseSuboptToGrad_ogmgMatrix_le d N)
    (ogmRate_le_worstCaseSuboptToGrad hd (ogmgMatrix_mem_fixedStepMethods N))

/-- Exact minimax optimal rate `minimaxSuboptToGrad N d = ogmRate N` for `N + 2 ≤ d`
(`thm:subopttograd`). -/
theorem minimaxSuboptToGrad_eq_ogmRate {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxSuboptToGrad N d = ogmRate N := by
  rw [minimaxSuboptToGrad_def]; refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩
      ⟨ogmgMatrix N, ogmgMatrix_mem_fixedStepMethods N, worstCaseSuboptToGrad_ogmgMatrix hd⟩
    rintro _ ⟨W, hW, rfl⟩; exact (ogmRate_pos N).le.trans (ogmRate_le_worstCaseSuboptToGrad hd hW)
  · refine le_csInf ((nonempty_fixedStepMethods N).image _) ?_
    rintro _ ⟨W, hW, rfl⟩; exact ogmRate_le_worstCaseSuboptToGrad hd hW

/-- Exact minimax optimality and uniqueness of `ogmgMatrix N` among fixed-step first-order methods
for `N + 2 ≤ d` (`thm:subopttograd`). -/
theorem worstCaseSuboptToGrad_eq_minimax_iff_eq_ogmgMatrix {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    worstCaseSuboptToGrad d W = minimaxSuboptToGrad N d ↔ W = ogmgMatrix N := by
  refine ⟨fun hOpt ↦ ?_, fun hEq ↦ by
    rw [hEq, worstCaseSuboptToGrad_ogmgMatrix hd, minimaxSuboptToGrad_eq_ogmRate hd]⟩
  have hWu := mem_fixedStepMethods_iff.mp hW
  rw [worstCaseSuboptToGrad_eq_gradDualPEPVal hd hWu, minimaxSuboptToGrad_eq_ogmRate hd] at hOpt
  obtain ⟨Λseq, rseq, hseq, hr⟩ := exists_pos_gradDualPEPFeasible_seq hWu; rw [hOpt] at hr
  have hex : ∀ k, ∃ P : SqMat N × SqMat N, IsOGMGTCFeasible W P.1 P.2 (rseq k) := fun k ↦ by
    obtain ⟨T, C, _, hTC⟩ := (hseq k).2.exists_ogmgTCFeasible hWu (hseq k).1; exact ⟨(T, C), hTC⟩
  let Tseq : ℕ → SqMat N := fun k ↦ (Classical.choose (hex k)).1
  let Cseq : ℕ → SqMat N := fun k ↦ (Classical.choose (hex k)).2
  have hTC_seq : ∀ k, IsOGMGTCFeasible W (Tseq k) (Cseq k) (rseq k) :=
    fun k ↦ Classical.choose_spec (hex k)
  obtain ⟨hT_lim, hC_lim⟩ := tendsto_ogmgFactors_of_tendsto_rate hTC_seq hr
  have hW_feas := isOGMGTCFeasible_of_tendsto hTC_seq
    (fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT_lim i) j)
    (fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC_lim i) j) hr (ogmRate_pos N)
  have hOGMG_feas := ogmgMatrix_tc_feasible N
  have hb_eq := ogmgFactorTStar_mulVec_rev_ogmDeltaStar N
  obtain ⟨_, _, _, hb0_tight, hbi_tight⟩ := ogmg_tc_projection_eq hOGMG_feas hb_eq
    fun i h0 ↦ absurd h0 (ogmgFactorTStar_diag_pos N i).ne'
  exact ogmg_eliminate_W_unique hW_feas hOGMG_feas hb_eq hb0_tight hbi_tight

/-- Asymptotic `Θ(1 / N ^ 2)` scaling of `minimaxSuboptToGrad N (d N)` when `N + 2 ≤ d N`
eventually (`thm:subopttograd`). -/
theorem minimaxSuboptToGrad_isTheta_of_eventually_ge {d : ℕ → ℕ}
    (hd : ∀ᶠ N in Filter.atTop, N + 2 ≤ d N) :
    (fun N : ℕ ↦ minimaxSuboptToGrad N (d N)) =Θ[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) :=
  (Filter.EventuallyEq.isTheta (hd.mono fun _ hN ↦ minimaxSuboptToGrad_eq_ogmRate hN)).trans
    ogmRate_isTheta

/-- Asymptotic `Θ(1 / N ^ 2)` scaling of `minimaxSuboptToGrad N (N + 2)` (`thm:subopttograd`). -/
theorem minimaxSuboptToGrad_isTheta :
    (fun N : ℕ ↦ minimaxSuboptToGrad N (N + 2)) =Θ[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) :=
  minimaxSuboptToGrad_isTheta_of_eventually_ge (Eventually.of_forall fun _ ↦ le_rfl)

end DiscoveryAndMainTheorem

end Papers.arxiv_2609_07671
