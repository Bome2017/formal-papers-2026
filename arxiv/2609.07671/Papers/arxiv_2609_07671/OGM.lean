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

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2609_07671.MMatrixFactor
public import Papers.arxiv_2609_07671.MMatrixInverseBound
public import Papers.arxiv_2609_07671.SimplexProblem
public import Papers.arxiv_2609_07671.StrongDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_07671.DualPeps
import Papers.arxiv_2609_07671.PrimalPep

/-!
# Minimax Optimality and Uniqueness of the Optimized Gradient Method (OGM)

Triangular factor reformulation of the distance-to-suboptimality dual Performance Estimation
Program, elimination of the step-size matrix `W`, projection onto the Simplex Problem, stability of
limiting optimal triangular factors, constructive recovery of `W_{\mathtt{OGM}}` from zero-slack
completion equations, and minimax optimality and uniqueness of the Optimized Gradient Method
(`arXiv:2609.07671`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.IsOGMAdmissibleFactors`, `Papers.arxiv_2609_07671.IsOGMTCFeasible`,
  `Papers.arxiv_2609_07671.IsDistDualPEPFeasible.exists_ogmTCFeasible`,
  `Papers.arxiv_2609_07671.IsOGMTCFeasible.isDistDualPEPFeasible`,
  `Papers.arxiv_2609_07671.ogm_tc_reformulation`: Lemma 3.2 (`eq:ogm-TC-problem`).
* `Papers.arxiv_2609_07671.ogm_eliminate_W`, `Papers.arxiv_2609_07671.ogm_tight_completion_eq`,
  `Papers.arxiv_2609_07671.ogm_eliminate_W_unique`,
  `Papers.arxiv_2609_07671.existsUnique_ogm_eliminate_W`: Lemma 3.3
  (`eq:ogm-diagonal-conditions`).
* `Papers.arxiv_2609_07671.ogmFactorCStar`, `Papers.arxiv_2609_07671.ogmFactorTStar`,
  `Papers.arxiv_2609_07671.isUnit_det_ogmFactorTStar`,
  `Papers.arxiv_2609_07671.ogm_tc_projection`,
  `Papers.arxiv_2609_07671.IsOGMTCFeasible.ogmRate_le`,
  `Papers.arxiv_2609_07671.ogm_tc_projection_eq`: Lemma 3.4 (`eq:ogm-T-star-r`).
* `Papers.arxiv_2609_07671.tendsto_ogmFactors_of_tendsto_rate`: Proposition 3.5.
* `Papers.arxiv_2609_07671.ogmFactorTStar_transpose_mul_ogmMatrix`,
  `Papers.arxiv_2609_07671.ogmMatrix_tc_feasible`,
  `Papers.arxiv_2609_07671.distDualPEPVal_ogmMatrix_le`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt_ogmMatrix_le`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt_ogmMatrix`,
  `Papers.arxiv_2609_07671.ogmRate_le_worstCaseDistToSubopt`,
  `Papers.arxiv_2609_07671.minimaxDistToSubopt_eq_ogmRate`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt_eq_minimax_iff_eq_ogmMatrix`,
  `Papers.arxiv_2609_07671.minimaxDistToSubopt_isTheta`,
  `Papers.arxiv_2609_07671.minimaxDistToSubopt_isTheta_of_eventually_ge`: Appendix E.1 and
  Theorem 1.1.

## Source correspondence

Formalizes results from `arXiv:2609.07671`:
* `contents/ogm.tex`: Section 3.
* `appendix/limiting_factors.tex`: Section D.1.
* `appendix/optimal_method_discovery.tex`: Section E.1.
* `contents/introduction.tex`: Theorem 1.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Asymptotics Filter Matrix Set Topology

/-! ### 1. Triangular `TC` reformulation -/

section TCReformulation

/-- Admissible upper-triangular and unit-lower-triangular factor pair `(T, C)` for the negated dual
multiplier `-Λ = T * C` in `eq:ogm-TC-problem`. -/
def IsOGMAdmissibleFactors {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
  C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧ HasNonposOffDiag (T * C) ∧
  (∀ i, stdBasis (Fin.last N) i ≤ ((T * C).mulVec (onesVec (Fin (N + 1)))) i) ∧
  (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j)

theorem isOGMAdmissibleFactors_def {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsOGMAdmissibleFactors T C ↔
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧ HasNonposOffDiag (T * C) ∧
      (∀ i, stdBasis (Fin.last N) i ≤ ((T * C).mulVec (onesVec (Fin (N + 1)))) i) ∧
      (∀ j, 0 ≤ ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) j) := by rfl

/-- Feasibility of `(W, T, C, r)` in the `TC` reformulation `eq:ogm-TC-problem`. -/
def IsOGMTCFeasible {N : ℕ} (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  W.IsUnitLowerTriangular ∧ IsOGMAdmissibleFactors T C ∧
  (scalarTopLeftBlock (r / 2)
    (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
    (symMatrix (Wᵀ * (T * C)) -
      (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ∧
  0 < r

theorem isOGMTCFeasible_def {N : ℕ} (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsOGMTCFeasible W T C r ↔
      W.IsUnitLowerTriangular ∧ IsOGMAdmissibleFactors T C ∧
      (scalarTopLeftBlock (r / 2)
        (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
        (symMatrix (Wᵀ * (T * C)) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ∧
      0 < r := by rfl

private lemma dual_block_eq_tc_block {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • ((-(T * C))ᵀ.mulVec (onesVec (Fin (N + 1)))))
      (-symMatrix ((-(T * C))ᵀ * W) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) =
    scalarTopLeftBlock (r / 2) (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (T * C)) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
  have hb : (1 / 2 : ℝ) • ((-(T * C))ᵀ.mulVec (onesVec (Fin (N + 1)))) =
      -(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) := by
    rw [transpose_neg, transpose_mul, neg_mulVec, smul_neg, neg_smul]
  have hD : -symMatrix ((-(T * C))ᵀ * W) = symMatrix (Wᵀ * (T * C)) := by
    have h1 : (-(T * C))ᵀ * W = -(Wᵀ * (T * C))ᵀ := by
      rw [transpose_neg, neg_mul, transpose_mul (Wᵀ), transpose_transpose]
    rw [h1]; ext i j; simp only [Matrix.neg_apply, symMatrix_apply, transpose_apply]; ring
  rw [hb, hD]

/-- Factoring `-Λ = T * C` maps any strictly positive dual-PEP feasible tuple `(Λ, r)` for a unit
lower triangular method `W` to a feasible tuple `(W, T, C, r)` in `eq:ogm-TC-problem`. -/
theorem IsDistDualPEPFeasible.exists_ogmTCFeasible {N : ℕ}
    {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hW : W.IsUnitLowerTriangular) (hr : 0 < r) (h : IsDistDualPEPFeasible W Λ r) :
    ∃ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, -Λ = T * C ∧ IsOGMTCFeasible W T C r := by
  rw [isDistDualPEPFeasible_def] at h; rcases h with ⟨hOffΛ, hColΛ, hRowΛ, hPsd⟩
  let A := -Λ
  have hOff : HasNonposOffDiag A := hasNonposOffDiag_iff.mpr fun i j hij ↦ by
    have := hOffΛ i j hij; simp [A]; linarith
  have hRow_ge : ∀ i, stdBasis (Fin.last N) i ≤ (A.mulVec (onesVec (Fin (N + 1)))) i := fun i ↦ by
    have := hRowΛ i; simp only [A, neg_mulVec, Pi.neg_apply]; linarith
  have hCol_ge : ∀ j, 0 ≤ (Aᵀ.mulVec (onesVec (Fin (N + 1)))) j := fun j ↦ by
    have := hColΛ j; simp only [A, transpose_neg, neg_mulVec, Pi.neg_apply]; linarith
  have hSum : IsRowColSumNonneg A := isRowColSumNonneg_iff.mpr ⟨fun i ↦ by
    rw [← mulVec_onesVec]
    exact (show 0 ≤ stdBasis (Fin.last N) i by rw [stdBasis_apply]; split_ifs <;> norm_num).trans
      (hRow_ge i), fun j ↦ by rw [← transpose_mulVec_onesVec]; exact hCol_ge j⟩
  obtain ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, _, _⟩ :=
    exists_upper_unitLower_factorization hOff hSum
  have hΛ : Λ = -(T * C) := by rw [← neg_neg Λ, ← hEq]
  refine ⟨T, C, hEq, hW, ⟨hTu, hTd, hTn, hCu, hCn, hEq ▸ hOff, hEq ▸ hRow_ge, fun j ↦ ?_⟩, ?_, hr⟩
  · rw [← transpose_mul, ← hEq]; exact hCol_ge j
  · rwa [hΛ, dual_block_eq_tc_block] at hPsd

/-- Setting `Λ = -(T * C)` maps any feasible `(W, T, C, r)` in `eq:ogm-TC-problem` to a feasible
tuple in the compact distance-to-suboptimality dual PEP. -/
theorem IsOGMTCFeasible.isDistDualPEPFeasible {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsOGMTCFeasible W T C r) : IsDistDualPEPFeasible W (-(T * C)) r := by
  rcases h with ⟨_, ⟨_, _, _, _, _, hOff, hRow, hCol⟩, hPsd, _⟩
  rw [isDistDualPEPFeasible_def]; refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · have := hasNonposOffDiag_iff.mp hOff i j hij; simp only [Matrix.neg_apply]; linarith
  · rw [transpose_neg, transpose_mul, neg_mulVec]
    have := hCol j; simp only [Pi.neg_apply]; linarith
  · rw [neg_mulVec]; have := hRow i; simp only [Pi.neg_apply]; linarith
  · rwa [dual_block_eq_tc_block]

/-- Triangular `TC` reformulation of the minimax distance-to-suboptimality design rate
(`lem:ogm-TC`, `eq:ogm-TC-problem`) for `N + 2 ≤ d`. -/
theorem ogm_tc_reformulation {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToSubopt N d =
      sInf {r : ℝ | ∃ W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, IsOGMTCFeasible W T C r} := by
  rw [minimaxDistToSubopt_eq_sInf_dual hd]; congr 1; ext r
  refine ⟨fun ⟨hr, W, hW, Λ, hfeas⟩ ↦ ?_, fun ⟨W, T, C, hTC⟩ ↦ ?_⟩
  · obtain ⟨T, C, _, hTC⟩ := hfeas.exists_ogmTCFeasible (mem_fixedStepMethods_iff.mp hW) hr
    exact ⟨W, T, C, hTC⟩
  · exact ⟨hTC.2.2.2, W, mem_fixedStepMethods_iff.mpr hTC.1, -(T * C), hTC.isDistDualPEPFeasible⟩

private lemma IsOGMAdmissibleFactors.inv_C_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsOGMAdmissibleFactors T C) :
    ∀ i j, 0 ≤ C⁻¹ i j :=
  inv_nonneg_of_isUnitLowerTriangular_nonpos h.2.2.2.1 h.2.2.2.2.1

private lemma IsOGMAdmissibleFactors.colSum_T_nonneg {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsOGMAdmissibleFactors T C)
    (i : Fin (N + 1)) : 0 ≤ (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i := by
  have hId : (C⁻¹)ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h.2.2.2.1.mul_inv, transpose_one]
  have hrew : Tᵀ.mulVec (onesVec (Fin (N + 1))) =
      (C⁻¹)ᵀ.mulVec ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))) := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hId, Matrix.one_mul]
  rw [hrew]; simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.inv_C_nonneg j i) (h.2.2.2.2.2.2.2 j)

private lemma IsOGMAdmissibleFactors.col_T_eq_zero {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsOGMAdmissibleFactors T C)
    {k : Fin (N + 1)} (hk : T k k = 0) (i : Fin (N + 1)) : T i k = 0 :=
  col_eq_zero_of_diag_eq_zero h.1 h.2.2.1 (h.colSum_T_nonneg k) hk i

end TCReformulation

/-! ### 2. Eliminating `W` via Schur complement and triangular PSD completion -/

section EliminateW

private lemma dotProduct_scalarTopLeftBlock_mulVec {m : Type*} [Fintype m]
    (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) (z : Unit ⊕ m → ℝ) :
    dotProduct z ((scalarTopLeftBlock s b D).mulVec z) =
      s * z (.inl ()) ^ 2 + 2 * z (.inl ()) * dotProduct b (fun i ↦ z (.inr i)) +
        dotProduct (fun i ↦ z (.inr i)) (D.mulVec (fun i ↦ z (.inr i))) := by
  have hinl : ((scalarTopLeftBlock s b D).mulVec z) (.inl ()) =
      s * z (.inl ()) + dotProduct b (fun i ↦ z (.inr i)) := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  have hinr : ∀ i : m, ((scalarTopLeftBlock s b D).mulVec z) (.inr i) =
      b i * z (.inl ()) + (D.mulVec (fun j ↦ z (.inr j))) i := fun i ↦ by
    simp [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    hinl, hinr]
  have hlin : (∑ i : m, z (.inr i) * (b i * z (.inl ()) + (D.mulVec (fun j ↦ z (.inr j))) i)) =
      z (.inl ()) * (∑ i : m, b i * z (.inr i)) +
        ∑ i : m, z (.inr i) * (D.mulVec (fun j ↦ z (.inr j))) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]; ring

private lemma dotProduct_vecMulVec_self_mulVec {m : Type*} [Fintype m] (b x : m → ℝ) :
    dotProduct x ((vecMulVec b b).mulVec x) = (dotProduct b x) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_scalarTopLeftBlock_iff {N : ℕ} {s : ℝ} (hs : 0 < s)
    (b : Fin (N + 1) → ℝ) {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hD : D.IsSymm) :
    (scalarTopLeftBlock s b D).PosSemidef ↔ (D - (1 / s) • vecMulVec b b).PosSemidef := by
  have hS_symm : (D - (1 / s) • vecMulVec b b).IsSymm := by
    ext i j; simp [hD.apply i j, vecMulVec_apply, mul_comm]
  have hquad : ∀ x : Fin (N + 1) → ℝ,
      dotProduct x ((D - (1 / s) • vecMulVec b b).mulVec x) =
        dotProduct x (D.mulVec x) - (1 / s) * (dotProduct b x) ^ 2 := fun x ↦ by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul]
  rw [posSemidef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨isHermitian_iff_isSymm.mpr hS_symm, fun x ↦ ?_⟩,
    fun ⟨_, hpos⟩ ↦ ⟨isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr hD), fun z ↦ ?_⟩⟩
  · have hz := hpos (Sum.elim (fun _ ↦ -(dotProduct b x) / s) x)
    simp only [star_trivial] at hz ⊢
    rw [dotProduct_scalarTopLeftBlock_mulVec] at hz
    change 0 ≤ s * (-(dotProduct b x) / s) ^ 2 +
      2 * (-(dotProduct b x) / s) * dotProduct b x + dotProduct x (D.mulVec x) at hz
    rw [hquad]
    have hid : s * (-(dotProduct b x) / s) ^ 2 + 2 * (-(dotProduct b x) / s) * dotProduct b x +
        dotProduct x (D.mulVec x) = dotProduct x (D.mulVec x) - (1 / s) * (dotProduct b x) ^ 2 := by
      field_simp [hs.ne']; ring
    linarith
  · simp only [star_trivial]; rw [dotProduct_scalarTopLeftBlock_mulVec]
    let x : Fin (N + 1) → ℝ := fun i ↦ z (.inr i)
    have hx := hpos x; simp only [star_trivial] at hx; rw [hquad] at hx
    have hid : s * z (.inl ()) ^ 2 + 2 * z (.inl ()) * dotProduct b x + dotProduct x (D.mulVec x) =
        s * (z (.inl ()) + dotProduct b x / s) ^ 2 +
          (dotProduct x (D.mulVec x) - (1 / s) * (dotProduct b x) ^ 2) := by
      field_simp [hs.ne']; ring
    change 0 ≤ s * z (.inl ()) ^ 2 + 2 * z (.inl ()) * dotProduct b x + dotProduct x (D.mulVec x)
    linarith [show 0 ≤ s * (z (.inl ()) + dotProduct b x / s) ^ 2 by positivity]

private lemma posSemidef_transpose_mul_mul {N : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hM : M.PosSemidef)
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : (Bᵀ * M * B).PosSemidef := by
  have hSymm : (Bᵀ * M * B).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isHermitian_iff_isSymm.mp hM.isHermitian).eq, Matrix.mul_assoc]
  rw [posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨isHermitian_iff_isSymm.mpr hSymm, fun x ↦ ?_⟩
  have h := hM.2 (B.mulVec x); simp only [star_trivial] at h ⊢
  have hq : dotProduct x ((Bᵀ * M * B).mulVec x) =
      dotProduct (B.mulVec x) (M.mulVec (B.mulVec x)) := by
    calc dotProduct x ((Bᵀ * M * B).mulVec x)
        = dotProduct x (Bᵀ.mulVec ((M * B).mulVec x)) := by rw [Matrix.mul_assoc, mulVec_mulVec]
      _ = dotProduct (B.mulVec x) (M.mulVec (B.mulVec x)) := by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]
  rwa [hq]

private lemma eq_zero_of_posSemidef_diag_zero {N : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 0) :
    M = 0 := by
  have hSymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  rw [posSemidef_iff_dotProduct_mulVec] at hM
  ext i j; simp only [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have hquad : ∀ t : ℝ, 0 ≤ 2 * t * M i j := fun t ↦ by
      have hx := hM.2 (t • stdBasis i + stdBasis j); simp only [star_trivial] at hx
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul] at hx
      simp only [dotProduct_stdBasis_left, smul_eq_mul, mulVec, dotProduct_stdBasis_right] at hx
      rw [hdiag i, hdiag j, hSymm.apply i j] at hx; linarith
    linarith [hquad 1, hquad (-1)]

private lemma transpose_mul_vecMulVec_mul {m : Type*} [Fintype m] (B : Matrix m m ℝ) (u : m → ℝ) :
    Bᵀ * vecMulVec u u * B = vecMulVec (Bᵀ.mulVec u) (Bᵀ.mulVec u) := by
  ext i j; simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, mulVec, dotProduct]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma transpose_mul_symMatrix_mul {m : Type*} [Fintype m] (B A : Matrix m m ℝ) :
    Bᵀ * symMatrix A * B = symMatrix (Bᵀ * A * B) := by
  rw [symMatrix_def, symMatrix_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

private noncomputable def ogmReducedSlack {N : ℕ}
    (W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let p := Tᵀ.mulVec (onesVec (Fin (N + 1)))
  let q : Fin (N + 1) → ℝ := fun i ↦ C⁻¹ (Fin.last N) i
  symMatrix (Tᵀ * W * C⁻¹) - (1 / 2 : ℝ) • vecMulVec q q - (1 / (2 * r)) • vecMulVec p p

private lemma tc_psd_iff_reducedSlack {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hC : C.IsUnitLowerTriangular) (hr : 0 < r) :
    (scalarTopLeftBlock (r / 2)
      (-(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (T * C)) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef ↔
    (ogmReducedSlack W T C r).PosSemidef := by
  let b := -(1 / 2 : ℝ) • ((Cᵀ * Tᵀ).mulVec (onesVec (Fin (N + 1))))
  let D := symMatrix (Wᵀ * (T * C)) -
    (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
  have hDsymm : D.IsSymm := by
    ext i j; simp only [D, Matrix.sub_apply, transpose_apply, symMatrix_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]; ring
  rw [posSemidef_scalarTopLeftBlock_iff (by positivity : 0 < r / 2) b hDsymm]
  let S₀ := D - (1 / (r / 2)) • vecMulVec b b
  have hq_vec : (C⁻¹)ᵀ.mulVec (stdBasis (Fin.last N)) = fun i ↦ C⁻¹ (Fin.last N) i := by
    ext i; rw [mulVec, dotProduct_stdBasis_right, transpose_apply]
  have hp_vec : (C⁻¹)ᵀ.mulVec b = -(1 / 2 : ℝ) • (Tᵀ.mulVec (onesVec (Fin (N + 1)))) := by
    dsimp [b]; rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, hC.mul_inv,
      transpose_one, Matrix.one_mul]
  have hvec_neg_half : ∀ u : Fin (N + 1) → ℝ,
      (1 / (r / 2)) • vecMulVec (-(1 / 2 : ℝ) • u) (-(1 / 2 : ℝ) • u) =
        (1 / (2 * r)) • vecMulVec u u := fun u ↦ by
    ext i j; simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  have hsym_conj : (C⁻¹)ᵀ * symMatrix (Wᵀ * (T * C)) * C⁻¹ = symMatrix (Tᵀ * W * C⁻¹) := by
    rw [transpose_mul_symMatrix_mul]
    have hmat : (C⁻¹)ᵀ * (Wᵀ * (T * C)) * C⁻¹ = (Tᵀ * W * C⁻¹)ᵀ := by
      calc (C⁻¹)ᵀ * (Wᵀ * (T * C)) * C⁻¹ = (C⁻¹)ᵀ * Wᵀ * T * (C * C⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (Tᵀ * W * C⁻¹)ᵀ := by
            rw [hC.mul_inv, Matrix.mul_one]
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hmat, symMatrix_transpose]
  have hconj : (C⁻¹)ᵀ * S₀ * C⁻¹ = ogmReducedSlack W T C r := by
    dsimp [S₀, D, ogmReducedSlack]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsym_conj, transpose_mul_vecMulVec_mul, transpose_mul_vecMulVec_mul,
      hq_vec, hp_vec, hvec_neg_half]
  have hinv_conj : Cᵀ * ogmReducedSlack W T C r * C = S₀ := by
    rw [← hconj]
    have h1 : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← transpose_mul, hC.inv_mul, transpose_one]
    calc Cᵀ * ((C⁻¹)ᵀ * S₀ * C⁻¹) * C = (Cᵀ * (C⁻¹)ᵀ) * S₀ * (C⁻¹ * C) := by
          simp only [Matrix.mul_assoc]
      _ = S₀ := by rw [h1, hC.inv_mul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨fun h ↦ hconj ▸ posSemidef_transpose_mul_mul h C⁻¹,
    fun h ↦ show S₀.PosSemidef from hinv_conj ▸ posSemidef_transpose_mul_mul h C⟩

private lemma lowerTriangular_completion {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hW : W.IsUnitLowerTriangular) (hTu : T.IsUpperTriangular) (hC : C.IsUnitLowerTriangular) :
    (Tᵀ * W * C⁻¹).IsLowerTriangular ∧ ∀ i, (Tᵀ * W * C⁻¹) i i = T i i := by
  have hWC : (W * C⁻¹).IsUnitLowerTriangular := hW.mul hC.inv
  have hTt : Tᵀ.IsLowerTriangular := fun i j hij ↦ hTu hij
  refine ⟨by rw [Matrix.mul_assoc]; exact hTt.mul hWC.isLowerTriangular, fun i ↦ ?_⟩
  rw [Matrix.mul_assoc, mul_apply_diag_of_isLowerTriangular hTt hWC.isLowerTriangular,
    transpose_apply, hWC.apply_diag i, mul_one]

private noncomputable def solveLowerCol {N : ℕ}
    (T L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) : Fin (N + 1) → ℝ
  | ⟨m, hm⟩ =>
    if m = j.1 then 1
    else if j.1 < m then
      if T ⟨m, hm⟩ ⟨m, hm⟩ = 0 then 0
      else (T ⟨m, hm⟩ ⟨m, hm⟩)⁻¹ *
        (L ⟨m, hm⟩ j - ∑ k : Fin m, T ⟨k.1, k.2.trans hm⟩ ⟨m, hm⟩ *
          solveLowerCol T L j ⟨k.1, k.2.trans hm⟩)
    else 0
termination_by m => m.1

private lemma solveLowerCol_eq {N : ℕ}
    (T L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j m : Fin (N + 1)) :
    solveLowerCol T L j m =
      if m = j then 1
      else if j < m then
        if T m m = 0 then 0
        else (T m m)⁻¹ * (L m j - ∑ k ∈ Finset.Iio m, T k m * solveLowerCol T L j k)
      else 0 := by
  rcases m with ⟨m, hm⟩; rw [solveLowerCol]; simp only [Fin.ext_iff, Fin.lt_def]
  by_cases hmj : m = j.1
  · simp [hmj]
  · by_cases hlt : j.1 < m
    · simp only [hmj, hlt, ↓reduceIte]
      by_cases hT : T ⟨m, hm⟩ ⟨m, hm⟩ = 0
      · simp [hT]
      · simp only [hT, ↓reduceIte]; congr 2
        refine Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨k.1, k.2.trans hm⟩ : Fin (N + 1)))
          (fun k _ ↦ by simp [Fin.lt_def, k.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
    · simp [hmj, hlt]

private lemma sum_fin_split_lt_eq_gt {N : ℕ} (f : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ k : Fin (N + 1), f k =
      (∑ k ∈ Finset.Iio m, f k) + f m + ∑ k ∈ Finset.Ioi m, f k := by
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert m (Finset.Iio m ∪ Finset.Ioi m) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi, true_iff]
    rcases lt_trichotomy k m with h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  have hdisj : Disjoint (Finset.Iio m) (Finset.Ioi m) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_union hdisj]; ring

/-- Elimination of `W` (`lem:ogm-eliminate-W`, `eq:ogm-diagonal-conditions`): for admissible
factors `(T, C)` and `0 < r`, there exists a unit lower triangular `W` satisfying
`IsOGMTCFeasible W T C r` if and only if every diagonal inequality holds. -/
theorem ogm_eliminate_W {N : ℕ} {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hTC : IsOGMAdmissibleFactors T C) (hr : 0 < r) :
    (∃ W, IsOGMTCFeasible W T C r) ↔
      ∀ i : Fin (N + 1),
        ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * r) ≤
          T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2 := by
  have hTu := hTC.1; have hC := hTC.2.2.2.1
  let p := Tᵀ.mulVec (onesVec (Fin (N + 1)))
  let q : Fin (N + 1) → ℝ := fun i ↦ C⁻¹ (Fin.last N) i
  constructor
  · rintro ⟨W, hW, _, hPsd, _⟩
    have hRed := (tc_psd_iff_reducedSlack hC hr).mp hPsd
    obtain ⟨_, hdiagY⟩ := lowerTriangular_completion hW hTu hC
    intro i
    have hnn : 0 ≤ ogmReducedSlack W T C r i i := hRed.diag_nonneg
    dsimp [ogmReducedSlack] at hnn; simp only [symMatrix_apply, hdiagY i, vecMulVec_apply] at hnn
    change p i ^ 2 / (2 * r) ≤ T i i - (1 / 2 : ℝ) * q i ^ 2
    linarith [show (1 / (2 * r)) * (p i * p i) = p i ^ 2 / (2 * r) by ring,
      show (1 / 2 : ℝ) * (q i * q i) = (1 / 2 : ℝ) * q i ^ 2 by ring]
  · intro hdiag
    let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i j ↦
      if i = j then T i i else if j < i then q i * q j + (1 / r) * (p i * p j) else 0
    let X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun m j ↦ solveLowerCol T L j m
    have hX_lt : ∀ m j : Fin (N + 1), m < j → X m j = 0 := fun m j hmj ↦ by
      change solveLowerCol T L j m = 0; rw [solveLowerCol_eq]; simp [hmj.ne, not_lt_of_gt hmj]
    have hX_diag : ∀ m : Fin (N + 1), X m m = 1 := fun m ↦ by
      change solveLowerCol T L m m = 1; rw [solveLowerCol_eq]; simp
    have hXu : X.IsUnitLowerTriangular := ⟨hX_lt, hX_diag⟩
    have hTX : Tᵀ * X = L := by
      ext m j
      have hgt : ∑ k ∈ Finset.Ioi m, Tᵀ m k * X k j = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [transpose_apply, hTu (Finset.mem_Ioi.mp hk), zero_mul]
      have hsplit : (Tᵀ * X) m j = T m m * X m j + ∑ k ∈ Finset.Iio m, T k m * X k j := by
        rw [Matrix.mul_apply, sum_fin_split_lt_eq_gt _ m, hgt, add_zero, transpose_apply, add_comm]
        rfl
      rw [hsplit]
      rcases lt_trichotomy m j with hmj | rfl | hjm
      · rw [hX_lt m j hmj, mul_zero, zero_add, Finset.sum_eq_zero fun k hk ↦ by
          rw [hX_lt k j ((Finset.mem_Iio.mp hk).trans hmj), mul_zero]]
        simp [L, hmj.ne, not_lt_of_gt hmj]
      · rw [hX_diag m, mul_one, Finset.sum_eq_zero fun k hk ↦ by
          rw [hX_lt k m (Finset.mem_Iio.mp hk), mul_zero], add_zero]
        simp [L]
      · by_cases hTm : T m m = 0
        · rw [hTm, zero_mul, Finset.sum_eq_zero fun k _ ↦ by
            rw [hTC.col_T_eq_zero hTm k, zero_mul], add_zero]
          have hdm := hdiag m
          change p m ^ 2 / (2 * r) ≤ T m m - (1 / 2 : ℝ) * q m ^ 2 at hdm; rw [hTm] at hdm
          have hpdiv0 : p m ^ 2 / (2 * r) = 0 := by
            linarith [show 0 ≤ p m ^ 2 / (2 * r) by positivity,
              show 0 ≤ (1 / 2 : ℝ) * q m ^ 2 by positivity]
          have hpm : p m = 0 :=
            sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hpdiv0).resolve_right (by positivity))
          have hqm : q m = 0 := sq_eq_zero_iff.mp (by nlinarith : q m ^ 2 = 0)
          simp [L, hjm.ne', hjm, hpm, hqm]
        · have hXmj : X m j = (T m m)⁻¹ * (L m j - ∑ k ∈ Finset.Iio m, T k m * X k j) := by
            change solveLowerCol T L j m = _; rw [solveLowerCol_eq]; simp [hjm.ne', hjm, hTm, X]
          rw [hXmj, mul_inv_cancel_left₀ hTm, sub_add_cancel]
    let W := X * C
    have hTWC : Tᵀ * W * C⁻¹ = L := by
      calc Tᵀ * (X * C) * C⁻¹ = (Tᵀ * X) * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
        _ = L := by rw [hTX, hC.mul_inv, Matrix.mul_one]
    have hSlackEq : ogmReducedSlack W T C r =
        diagonal (fun i ↦ T i i - (1 / 2 : ℝ) * q i ^ 2 - p i ^ 2 / (2 * r)) := by
      dsimp [ogmReducedSlack]; rw [hTWC]; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, symMatrix_apply, L, Matrix.of_apply, ↓reduceIte,
          Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, diagonal_apply_eq]; ring
      · rw [diagonal_apply_ne _ hij]
        simp only [Matrix.sub_apply, symMatrix_apply, L, Matrix.of_apply, hij, Ne.symm hij,
          ↓reduceIte, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp only [not_lt_of_gt hlt, hlt, ↓reduceIte]; ring
        · exact absurd rfl hij
        · simp only [not_lt_of_gt hgt, hgt, ↓reduceIte]; ring
    have hRedPsd : (ogmReducedSlack W T C r).PosSemidef := by
      rw [hSlackEq, posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_iff_isSymm.mpr (isSymm_diagonal _), fun x ↦ ?_⟩
      simp only [star_trivial, dotProduct, mulVec_diagonal]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hdi : 0 ≤ T i i - (1 / 2 : ℝ) * q i ^ 2 - p i ^ 2 / (2 * r) := by
        have := hdiag i; change p i ^ 2 / (2 * r) ≤ T i i - (1 / 2 : ℝ) * q i ^ 2 at this; linarith
      rw [show x i * ((T i i - (1 / 2 : ℝ) * q i ^ 2 - p i ^ 2 / (2 * r)) * x i) =
        (T i i - (1 / 2 : ℝ) * q i ^ 2 - p i ^ 2 / (2 * r)) * x i ^ 2 by ring]
      exact mul_nonneg hdi (sq_nonneg _)
    exact ⟨W, hXu.mul hC, hTC, (tc_psd_iff_reducedSlack hC hr).mpr hRedPsd, hr⟩

/-- Zero-slack triangular completion formula (`lem:ogm-eliminate-W`): when `(W, T, C, r)` is
feasible in `eq:ogm-TC-problem` and every diagonal inequality in `eq:ogm-diagonal-conditions` holds
with equality, `Tᵀ * W * C⁻¹` is uniquely determined entrywise. -/
theorem ogm_tight_completion_eq {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r)
    (heq : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * r) =
        T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2)
    (i j : Fin (N + 1)) :
    (Tᵀ * W * C⁻¹) i j =
      if i = j then T i i
      else if j < i then
        C⁻¹ (Fin.last N) i * C⁻¹ (Fin.last N) j +
          (1 / r) *
            ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i * (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j)
      else 0 := by
  rcases h with ⟨hW, hTC, hPsd, hr⟩
  obtain ⟨hlowY, hdiagY⟩ := lowerTriangular_completion hW hTC.1 hTC.2.2.2.1
  have hSlack0 : ogmReducedSlack W T C r = 0 :=
    eq_zero_of_posSemidef_diag_zero ((tc_psd_iff_reducedSlack hTC.2.2.2.1 hr).mp hPsd) fun k ↦ by
      have hk := heq k; dsimp [ogmReducedSlack]
      simp only [symMatrix_apply, hdiagY k, vecMulVec_apply]
      linarith [show (1 / (2 * r)) *
          ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) k * (Tᵀ.mulVec (onesVec (Fin (N + 1)))) k) =
          ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) k) ^ 2 / (2 * r) by ring,
        show (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) k * C⁻¹ (Fin.last N) k) =
          (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) k) ^ 2 by ring]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, not_lt_of_gt hij, hlowY hij]
  · simp [hdiagY i]
  · simp only [hji.ne', hji, ↓reduceIte]
    have h0 := congrFun (congrFun hSlack0 i) j
    dsimp [ogmReducedSlack] at h0
    simp only [symMatrix_apply, hlowY hji, add_zero, vecMulVec_apply] at h0
    linarith [show (1 / (2 * r)) *
        ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i * (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j) =
      (1 / 2 : ℝ) * ((1 / r) *
        ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i * (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j)) by ring]

/-- Uniqueness of `W` in `lem:ogm-eliminate-W` when `T` is nonsingular and every diagonal
inequality in `eq:ogm-diagonal-conditions` holds with equality. -/
theorem ogm_eliminate_W_unique {N : ℕ}
    {W₁ W₂ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (hT : IsUnit T.det)
    (heq : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * r) =
        T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2)
    (h₁ : IsOGMTCFeasible W₁ T C r) (h₂ : IsOGMTCFeasible W₂ T C r) : W₁ = W₂ := by
  have hC : C.IsUnitLowerTriangular := h₁.2.1.2.2.2.1
  have hY : Tᵀ * W₁ * C⁻¹ = Tᵀ * W₂ * C⁻¹ :=
    Matrix.ext fun i j ↦ by rw [ogm_tight_completion_eq h₁ heq, ogm_tight_completion_eq h₂ heq]
  have hTW : Tᵀ * W₁ = Tᵀ * W₂ := by
    calc Tᵀ * W₁ = (Tᵀ * W₁ * C⁻¹) * C := by rw [Matrix.mul_assoc, hC.inv_mul, Matrix.mul_one]
      _ = Tᵀ * W₂ := by rw [hY, Matrix.mul_assoc, hC.inv_mul, Matrix.mul_one]
  have hTt : IsUnit Tᵀ.det := by rwa [det_transpose]
  calc W₁ = (Tᵀ)⁻¹ * (Tᵀ * W₁) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hTt, Matrix.one_mul]
    _ = W₂ := by rw [hTW, ← Matrix.mul_assoc, nonsing_inv_mul _ hTt, Matrix.one_mul]

/-- Unique existence of `W` (`lem:ogm-eliminate-W`) when `(T, C)` is admissible, `0 < r`, `T` is
nonsingular, and every diagonal inequality holds with equality. -/
theorem existsUnique_ogm_eliminate_W {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hTC : IsOGMAdmissibleFactors T C) (hr : 0 < r) (hT : IsUnit T.det)
    (heq : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * r) =
        T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2) :
    ∃! W, IsOGMTCFeasible W T C r := by
  obtain ⟨W, hW⟩ := (ogm_eliminate_W hTC hr).mpr fun i ↦ (heq i).le
  exact ⟨W, hW, fun W' hW' ↦ ogm_eliminate_W_unique hT heq hW' hW⟩

end EliminateW

/-! ### 3. Optimal factors and projection onto the Simplex Problem -/

section ProjectionOntoSimplex

/-- Optimal unit lower-triangular factor `C_F^⋆ = 1` for OGM (`subsec:ogm-projection`). -/
def ogmFactorCStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 1

theorem ogmFactorCStar_def (N : ℕ) : ogmFactorCStar N = 1 := by rfl

@[simp]
theorem ogmFactorCStar_eq_one (N : ℕ) : ogmFactorCStar N = 1 := by rfl

/-- Optimal upper bidiagonal factor `T_F^⋆` for OGM (`eq:ogm-T-star-r`). -/
noncomputable def ogmFactorTStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    let d := if i < Fin.last N then 2 * ogmRate N * ogmTheta N i ^ 2 else 1
    if i = j then d else if i.1 + 1 = j.1 then -d else 0

theorem ogmFactorTStar_def (N : ℕ) :
    ogmFactorTStar N = Matrix.of fun i j ↦
      let d := if i < Fin.last N then 2 * ogmRate N * ogmTheta N i ^ 2 else 1
      if i = j then d else if i.1 + 1 = j.1 then -d else 0 := by rfl

/-- Diagonal entries of `ogmFactorTStar N` (`eq:ogm-T-star-r`). -/
theorem ogmFactorTStar_apply_diag (N : ℕ) (i : Fin (N + 1)) :
    ogmFactorTStar N i i =
      if i < Fin.last N then 2 * ogmRate N * ogmTheta N i ^ 2 else 1 := by
  simp [ogmFactorTStar_def]

private lemma ogmFactorTStar_apply (N : ℕ) (i j : Fin (N + 1)) :
    ogmFactorTStar N i j =
      if i = j then ogmFactorTStar N i i
      else if i.1 + 1 = j.1 then -ogmFactorTStar N i i else 0 := by
  rw [ogmFactorTStar_apply_diag, ogmFactorTStar_def]; simp only [Matrix.of_apply]

/-- Factorization `T_F^⋆ = diag((T_F^⋆)_{0, 0}, …, (T_F^⋆)_{N, N}) * P` into its diagonal times
`upperBidiagDiff N` (`subsec:discovering-ogmg`). -/
theorem ogmFactorTStar_eq_diagonal_mul_upperBidiagDiff (N : ℕ) :
    ogmFactorTStar N = diagonal (fun i ↦ ogmFactorTStar N i i) * upperBidiagDiff N := by
  ext i j; rw [diagonal_mul, upperBidiagDiff_apply, ogmFactorTStar_apply]; split_ifs <;> ring

private lemma ogmFactorTStar_isUpperTriangular (N : ℕ) :
    (ogmFactorTStar N).IsUpperTriangular := fun i j hij ↦ by
  have hlt : j < i := hij
  have hns : i.1 + 1 ≠ j.1 := by have := Fin.lt_def.mp hlt; omega
  rw [ogmFactorTStar_apply]; simp [hlt.ne', hns]

private lemma ogmFactorTStar_diag_pos (N : ℕ) (i : Fin (N + 1)) :
    0 < ogmFactorTStar N i i := by
  rw [ogmFactorTStar_apply_diag]
  split_ifs
  · have := ogmRate_pos N; have := ogmTheta_pos N i; positivity
  · exact zero_lt_one

/-- `ogmFactorTStar N` has unit determinant (`isUnit_det_ogmFactorTStar`). -/
theorem isUnit_det_ogmFactorTStar (N : ℕ) : IsUnit (ogmFactorTStar N).det :=
  isUnit_det_of_isUpperTriangular_pos_diag
    (ogmFactorTStar_isUpperTriangular N) (ogmFactorTStar_diag_pos N)

private lemma sum_Iic_ogmDeltaStar_eq_diag (N : ℕ) (i : Fin (N + 1)) :
    ∑ k ∈ Finset.Iic i, ogmDeltaStar N k = ogmFactorTStar N i i := by
  rw [ogmFactorTStar_apply_diag]
  by_cases hi : i < Fin.last N
  · simp [hi, sum_Iic_ogmDeltaStar_of_lt hi]
  · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi)]
    have hIic : Finset.Iic (Fin.last N) = Finset.univ := by ext k; simp [Fin.le_last]
    simp [hIic, sum_ogmDeltaStar]

private lemma ogmDeltaStar_sq_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ogmDeltaStar N i ^ 2 = 2 * ogmRate N * ogmFactorTStar N i i := by
  have ht := simplexTerm_ogmDeltaStar N i
  rw [simplexTerm_of_lt _ hi, sum_Iic_ogmDeltaStar_eq_diag] at ht
  have hd := ogmFactorTStar_diag_pos N i
  linarith [(div_eq_iff (by positivity : 2 * ogmFactorTStar N i i ≠ 0)).mp ht]

private lemma unitLower_nonpos_rowSum_le_one {N : ℕ}
    {C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hCu : C.IsUnitLowerTriangular) (hCn : ∀ i j, j < i → C i j ≤ 0) (i : Fin (N + 1)) :
    (C.mulVec (onesVec (Fin (N + 1)))) i ≤ 1 ∧
    ∀ j, j < i → -C i j ≤ 1 - (C.mulVec (onesVec (Fin (N + 1)))) i := by
  have hexp : (C.mulVec (onesVec (Fin (N + 1)))) i = 1 + ∑ j ∈ Finset.Iio i, C i j := by
    rw [mulVec_onesVec, sum_fin_split_lt_eq_gt _ i, hCu.apply_diag i,
      Finset.sum_eq_zero fun j hj ↦ hCu.apply_of_lt (Finset.mem_Ioi.mp hj), add_zero, add_comm]
  refine ⟨by linarith [Finset.sum_nonpos fun j hj ↦ hCn i j (Finset.mem_Iio.mp hj)], fun j hji ↦ ?_⟩
  have hsingle := Finset.single_le_sum
    (fun k hk ↦ neg_nonneg.mpr (hCn i k (Finset.mem_Iio.mp hk))) (Finset.mem_Iio.mpr hji)
  rw [Finset.sum_neg_distrib] at hsingle; linarith

private lemma exists_ogm_backward_vec {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r) :
    ∃ b : Fin (N + 1) → ℝ,
      T.mulVec b = stdBasis (Fin.last N) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ 1) ∧
      (∀ i, T i i = 0 → b i = 0) ∧ (∀ i j, j < i → 0 < b i → -C i j ≤ 1 - b i) := by
  have hTC := h.2.1
  let y := C.mulVec (onesVec (Fin (N + 1)))
  have hy_prop := unitLower_nonpos_rowSum_le_one hTC.2.2.2.1 hTC.2.2.2.2.1
  have he_nn : ∀ i : Fin (N + 1), 0 ≤ stdBasis (Fin.last N) i := fun i ↦ by
    rw [stdBasis_apply]; split_ifs <;> norm_num
  have hy_mul : ∀ i : Fin (N + 1), stdBasis (Fin.last N) i ≤ (T.mulVec y) i := fun i ↦ by
    dsimp [y]; rw [mulVec_mulVec]; exact hTC.2.2.2.2.2.2.1 i
  obtain ⟨b, hb_eq, hb_nn, hb_le_y, hb_zero⟩ := exists_mulVec_eq_of_le_mulVec hTC.1 hTC.2.1
    hTC.2.2.1 (fun k hk i ↦ hTC.col_T_eq_zero hk i) he_nn hy_mul
  refine ⟨b, hb_eq, hb_nn, fun i ↦ ?_, hb_zero, fun i j hji hbi ↦ ?_⟩
  · by_cases hi : T i i = 0
    · rw [hb_zero i hi]; exact zero_le_one
    · exact (hb_le_y i hi).trans (hy_prop i).1
  · linarith [hb_le_y i (fun h0 ↦ hbi.ne' (hb_zero i h0)), (hy_prop i).2 j hji]

private noncomputable def ogmDelta {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (b : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i * b i

private lemma ogm_delta_mem_stdSimplexSet {N : ℕ}
    {T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hTC : IsOGMAdmissibleFactors T C)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_nn : ∀ i, 0 ≤ b i) :
    ogmDelta T b ∈ stdSimplexSet N := by
  rw [mem_stdSimplexSet_iff]
  refine ⟨fun i ↦ mul_nonneg (hTC.colSum_T_nonneg i) (hb_nn i), ?_⟩
  change dotProduct (Tᵀ.mulVec (onesVec (Fin (N + 1)))) b = 1
  rw [mulVec_transpose, ← dotProduct_mulVec, hb_eq, dotProduct_stdBasis_right, onesVec_apply]

private lemma ogm_cut_identity {N : ℕ}
    {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hTu : T.IsUpperTriangular)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N))
    {i : Fin (N + 1)} (hi : i < Fin.last N) :
    (∑ j ∈ Finset.Iic i, ogmDelta T b j) =
      T i i * b i + ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Ioi i, (-T k j) * b j := by
  have hcol_trunc : ∀ j ∈ Finset.Iic i,
      (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j = ∑ k ∈ Finset.Iic i, T k j := fun j hj ↦ by
    rw [transpose_mulVec_onesVec, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
    exact fun k _ hk ↦ hTu ((Finset.mem_Iic.mp hj).trans_lt
      (not_le.mp fun h ↦ hk (Finset.mem_Iic.mpr h)))
  have hins : Finset.Iic i = insert i (Finset.Iio i) := by ext k; simp [le_iff_eq_or_lt]
  have hdiag_row : ∑ j ∈ Finset.Iic i, T i j * b j = T i i * b i := by
    rw [hins, Finset.sum_insert Finset.notMem_Iio_self,
      Finset.sum_eq_zero fun j hj ↦ by rw [hTu (Finset.mem_Iio.mp hj), zero_mul], add_zero]
  have hstep1 : (∑ j ∈ Finset.Iic i, ogmDelta T b j) =
      (∑ j ∈ Finset.Iic i, T i j * b j) + ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iic i, T k j * b j := by
    calc (∑ j ∈ Finset.Iic i, ogmDelta T b j)
        = ∑ k ∈ Finset.Iic i, ∑ j ∈ Finset.Iic i, T k j * b j := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun j hj ↦ by
            dsimp [ogmDelta]; rw [hcol_trunc j hj, Finset.sum_mul]
      _ = (∑ j ∈ Finset.Iic i, T i j * b j) +
            ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Iic i, T k j * b j := by
          conv_lhs => arg 1; rw [hins]
          exact Finset.sum_insert Finset.notMem_Iio_self
  rw [hstep1, hdiag_row]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrowk : ∑ j : Fin (N + 1), T k j * b j = 0 := by
    have h1 := congrFun hb_eq k
    rwa [mulVec, dotProduct, stdBasis_apply_ne ((Finset.mem_Iio.mp hk).trans hi).ne] at h1
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = Finset.Iic i ∪ Finset.Ioi i := by
    ext j; simp [le_or_gt j i]
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioi i) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioi.mp h2)
  rw [huniv, Finset.sum_union hdisj] at hrowk
  linarith [show ∑ j ∈ Finset.Ioi i, (-T k j) * b j = -∑ j ∈ Finset.Ioi i, T k j * b j by
    simp only [neg_mul, Finset.sum_neg_distrib]]

private lemma ogm_above_superdiag_bound {N : ℕ}
    {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hTu : T.IsUpperTriangular) (hTn : ∀ a c, a < c → T a c ≤ 0)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N)) (hb_nn : ∀ a, 0 ≤ b a)
    {k j : Fin (N + 1)} (hkj : k.1 + 1 < j.1) :
    let m : Fin (N + 1) := ⟨k.1 + 1, by have := j.2; omega⟩
    m < Fin.last N ∧ 0 ≤ (-T k j) * b j ∧
    (-T k j) * b j ≤ (∑ l ∈ Finset.Iic m, ogmDelta T b l) - T m m * b m := by
  intro m
  have hm_lt : m < Fin.last N := by simp [m, Fin.lt_def]; have := j.2; omega
  have hkm : k ∈ Finset.Iio m := by simp [m, Fin.lt_def]
  have hmj : j ∈ Finset.Ioi m := by simp [m, Fin.lt_def]; omega
  have hterm_nn : ∀ a ∈ Finset.Iio m, ∀ c ∈ Finset.Ioi m, 0 ≤ (-T a c) * b c := fun a ha c hc ↦
    mul_nonneg (neg_nonneg.mpr (hTn a c ((Finset.mem_Iio.mp ha).trans (Finset.mem_Ioi.mp hc))))
      (hb_nn c)
  have hcut := ogm_cut_identity hTu hb_eq hm_lt
  have h1 := Finset.single_le_sum (fun c hc ↦ hterm_nn k hkm c hc) hmj
  have h2 := Finset.single_le_sum (fun a ha ↦ Finset.sum_nonneg fun c hc ↦ hterm_nn a ha c hc) hkm
  exact ⟨hm_lt, hterm_nn k hkm j hmj, by linarith⟩

private lemma ogm_interior_chain {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N))
    (hb_nn : ∀ a, 0 ≤ b a) (hb_le1 : ∀ a, b a ≤ 1) {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ogmDelta T b i ^ 2 + r * (C⁻¹ (Fin.last N) i * b i) ^ 2 ≤ 2 * r * (T i i * b i) * b i ∧
    2 * r * (T i i * b i) * b i ≤ 2 * r * (T i i * b i) ∧
    2 * r * (T i i * b i) ≤ 2 * r * ∑ j ∈ Finset.Iic i, ogmDelta T b j := by
  have hTC := h.2.1; have hr := h.2.2.2
  have hdiag := (ogm_eliminate_W hTC hr).mp ⟨W, h⟩ i
  have hp_sq : ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + r * (C⁻¹ (Fin.last N) i) ^ 2 ≤
      2 * r * T i i := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * r)).mp hdiag,
      show (T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2) * (2 * r) =
        2 * r * T i i - r * (C⁻¹ (Fin.last N) i) ^ 2 by ring]
  have hstep1 : ogmDelta T b i ^ 2 + r * (C⁻¹ (Fin.last N) i * b i) ^ 2 ≤
      2 * r * (T i i * b i) * b i := by
    linarith [mul_le_mul_of_nonneg_right hp_sq (sq_nonneg (b i)),
      show (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + r * (C⁻¹ (Fin.last N) i) ^ 2) *
          b i ^ 2 = ogmDelta T b i ^ 2 + r * (C⁻¹ (Fin.last N) i * b i) ^ 2 by
        dsimp [ogmDelta]; ring,
      show (2 * r * T i i) * b i ^ 2 = 2 * r * (T i i * b i) * b i by ring]
  have hstep2 : 2 * r * (T i i * b i) * b i ≤ 2 * r * (T i i * b i) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb_le1 i)
      (mul_nonneg (by positivity) (mul_nonneg (hTC.2.1 i) (hb_nn i)))
  have hcut := ogm_cut_identity hTC.1 hb_eq hi
  have hgap_nn : 0 ≤ ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Ioi i, (-T k j) * b j :=
    Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (neg_nonneg.mpr (hTC.2.2.1 k j
        ((Finset.mem_Iio.mp hk).trans (Finset.mem_Ioi.mp hj)))) (hb_nn j)
  exact ⟨hstep1, hstep2, mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

private lemma ogm_terminal_chain {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N)) :
    T (Fin.last N) (Fin.last N) * b (Fin.last N) = 1 ∧ C⁻¹ (Fin.last N) (Fin.last N) = 1 ∧
    ogmDelta T b (Fin.last N) ^ 2 ≤ r - r * (1 - b (Fin.last N)) ^ 2 ∧
    r - r * (1 - b (Fin.last N)) ^ 2 ≤ r := by
  have hTC := h.2.1; have hr := h.2.2.2
  have hTbN : T (Fin.last N) (Fin.last N) * b (Fin.last N) = 1 := by
    have hN := congrFun hb_eq (Fin.last N)
    rw [mulVec, dotProduct, stdBasis_apply_same, Finset.sum_eq_single (Fin.last N)] at hN
    · exact hN
    · intro j _ hj; exact mul_eq_zero_of_left (hTC.1 (lt_of_le_of_ne (Fin.le_last j) hj)) (b j)
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hqN : C⁻¹ (Fin.last N) (Fin.last N) = 1 := hTC.2.2.2.1.inv.apply_diag (Fin.last N)
  have hdiag := (ogm_eliminate_W hTC hr).mp ⟨W, h⟩ (Fin.last N); rw [hqN] at hdiag
  have hp_sq : ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) (Fin.last N)) ^ 2 + r ≤
      2 * r * T (Fin.last N) (Fin.last N) := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * r)).mp hdiag,
      show (T (Fin.last N) (Fin.last N) - (1 / 2 : ℝ) * 1 ^ 2) * (2 * r) =
        2 * r * T (Fin.last N) (Fin.last N) - r by ring]
  have hm := mul_le_mul_of_nonneg_right hp_sq (sq_nonneg (b (Fin.last N)))
  have hrew2 : (2 * r * T (Fin.last N) (Fin.last N)) * b (Fin.last N) ^ 2 =
      2 * r * b (Fin.last N) := by
    calc (2 * r * T (Fin.last N) (Fin.last N)) * b (Fin.last N) ^ 2
        = 2 * r * (T (Fin.last N) (Fin.last N) * b (Fin.last N)) * b (Fin.last N) := by ring
      _ = 2 * r * b (Fin.last N) := by rw [hTbN]; ring
  refine ⟨hTbN, hqN, ?_, by linarith [show 0 ≤ r * (1 - b (Fin.last N)) ^ 2 by positivity]⟩
  linarith [show (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) (Fin.last N)) ^ 2 + r) *
      b (Fin.last N) ^ 2 = ogmDelta T b (Fin.last N) ^ 2 + r * b (Fin.last N) ^ 2 by
      dsimp [ogmDelta]; ring,
    show 2 * r * b (Fin.last N) - r * b (Fin.last N) ^ 2 =
      r - r * (1 - b (Fin.last N)) ^ 2 by ring]

private lemma ogm_simplexObj_le {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N))
    (hb_nn : ∀ a, 0 ≤ b a) (hb_le1 : ∀ a, b a ≤ 1) : simplexObj (ogmDelta T b) ≤ r := by
  have hδ_mem := ogm_delta_mem_stdSimplexSet h.2.1 hb_eq hb_nn
  rw [simplexObj_le_iff]; intro i
  by_cases hi : i < Fin.last N
  · rw [simplexTerm_of_lt _ hi]
    obtain ⟨hc1, hc2, hc3⟩ := ogm_interior_chain h hb_eq hb_nn hb_le1 hi
    have hq_nn : 0 ≤ r * (C⁻¹ (Fin.last N) i * b i) ^ 2 := mul_nonneg h.2.2.2.le (sq_nonneg _)
    set S := ∑ j ∈ Finset.Iic i, ogmDelta T b j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (mem_stdSimplexSet_iff.mp hδ_mem).1 j
    rcases eq_or_lt_of_le hS0 with hSz | hSpos
    · rw [← hSz, mul_zero, div_zero]; exact h.2.2.2.le
    · exact (div_le_iff₀ (by linarith : 0 < 2 * S)).mpr (by linarith)
  · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), simplexTerm_last]
    obtain ⟨_, _, ht1, ht2⟩ := ogm_terminal_chain h hb_eq; linarith

private lemma ogm_superdiag_row_eq {N : ℕ}
    {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hTu : T.IsUpperTriangular)
    {b : Fin (N + 1) → ℝ} (hb_eq : T.mulVec b = stdBasis (Fin.last N))
    {i j : Fin (N + 1)} (hij : i.1 + 1 = j.1) :
    T i j * b j = -T i i * b i - ∑ l ∈ Finset.Ioi j, T i l * b l := by
  have hi_ne : i ≠ Fin.last N := by
    intro h; have := congrArg Fin.val h; simp at this; have := j.2; omega
  have hrow : ∑ l : Fin (N + 1), T i l * b l = 0 := by
    have h1 := congrFun hb_eq i; rwa [mulVec, dotProduct, stdBasis_apply_ne hi_ne] at h1
  rw [sum_fin_split_lt_eq_gt _ j] at hrow
  have hIio : Finset.Iio j = insert i (Finset.Iio i) := by
    ext l; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  rw [hIio, Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_eq_zero fun l hl ↦ by rw [hTu (Finset.mem_Iio.mp hl), zero_mul], add_zero] at hrow
  linarith

/-- Projection onto the Simplex Problem (`lem:ogm-TC-projection`, `eq:ogm-backward-solution`,
`eq:ogm-projected-chain`): every feasible `(W, T, C, r)` induces a backward-substitution vector
`0 ≤ b ≤ 1` solving `T * b = e_N` whose scaled column-sum vector `δ_i = (1ᵀ T e_i) b_i` lies in
`stdSimplexSet N` and satisfies `simplexObj δ ≤ r`. -/
theorem ogm_tc_projection {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ} (h : IsOGMTCFeasible W T C r) :
    ∃ b : Fin (N + 1) → ℝ,
      T.mulVec b = stdBasis (Fin.last N) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ 1) ∧
      (let δ := fun i ↦ (Tᵀ.mulVec (onesVec (Fin (N + 1))) i) * b i
       δ ∈ stdSimplexSet N ∧ simplexObj δ ≤ r) := by
  obtain ⟨b, hb_eq, hb_nn, hb_le1, _, _⟩ := exists_ogm_backward_vec h
  exact ⟨b, hb_eq, hb_nn, hb_le1, ogm_delta_mem_stdSimplexSet h.2.1 hb_eq hb_nn,
    ogm_simplexObj_le h hb_eq hb_nn hb_le1⟩

/-- Lower bound `ogmRate N ≤ r` (`lem:ogm-TC-projection`) for every feasible `(W, T, C, r)` in
`eq:ogm-TC-problem`. -/
theorem IsOGMTCFeasible.ogmRate_le {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsOGMTCFeasible W T C r) : ogmRate N ≤ r := by
  obtain ⟨_, _, _, _, hδ, hobj⟩ := ogm_tc_projection h
  exact (ogmRate_le_simplexObj hδ).trans hobj

/-- Equality characterization in `lem:ogm-TC-projection`: if `(W, T, C, ogmRate N)` is feasible in
`eq:ogm-TC-problem`, then `T = ogmFactorTStar N`, `C = ogmFactorCStar N`, and every diagonal
inequality in `eq:ogm-diagonal-conditions` holds with equality. -/
theorem ogm_tc_projection_eq {N : ℕ}
    {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsOGMTCFeasible W T C (ogmRate N)) :
    T = ogmFactorTStar N ∧ C = ogmFactorCStar N ∧
    ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * ogmRate N) =
        T i i - (1 / 2 : ℝ) * (C⁻¹ (Fin.last N) i) ^ 2 := by
  obtain ⟨b, hb_eq, hb_nn, hb_le1, _, hC_bd⟩ := exists_ogm_backward_vec h
  have hδ_eq : ogmDelta T b = ogmDeltaStar N :=
    (simplexObj_le_ogmRate_iff (ogm_delta_mem_stdSimplexSet h.2.1 hb_eq hb_nn)).mp
      (ogm_simplexObj_le h hb_eq hb_nn hb_le1)
  have hr_pos : 0 < ogmRate N := ogmRate_pos N
  have hint_eq : ∀ i : Fin (N + 1), i < Fin.last N →
      b i = 1 ∧ T i i = ogmFactorTStar N i i ∧ C⁻¹ (Fin.last N) i = 0 ∧
        (∑ j ∈ Finset.Iic i, ogmDelta T b j) - T i i * b i = 0 := fun i hi ↦ by
    obtain ⟨hc1, hc2, hc3⟩ := ogm_interior_chain h hb_eq hb_nn hb_le1 hi
    have hS_eq : ∑ j ∈ Finset.Iic i, ogmDelta T b j = ogmFactorTStar N i i := by
      rw [hδ_eq, sum_Iic_ogmDeltaStar_eq_diag]
    have hS_pos : 0 < ogmFactorTStar N i i := ogmFactorTStar_diag_pos N i
    rw [hδ_eq, ogmDeltaStar_sq_of_lt hi] at hc1; rw [hS_eq] at hc3
    have hq_nn : 0 ≤ ogmRate N * (C⁻¹ (Fin.last N) i * b i) ^ 2 :=
      mul_nonneg hr_pos.le (sq_nonneg _)
    have h2rT_eq : 2 * ogmRate N * (T i i * b i) = 2 * ogmRate N * ogmFactorTStar N i i := by
      linarith
    have hTb_eq : T i i * b i = ogmFactorTStar N i i :=
      mul_left_cancel₀ (by positivity : 2 * ogmRate N ≠ 0) h2rT_eq
    rw [h2rT_eq] at hc1 hc2
    have hbi1 : b i = 1 := mul_left_cancel₀
      (by positivity : 2 * ogmRate N * ogmFactorTStar N i i ≠ 0)
      (show (2 * ogmRate N * ogmFactorTStar N i i) * b i =
        (2 * ogmRate N * ogmFactorTStar N i i) * 1 by linarith)
    have hTi_eq : T i i = ogmFactorTStar N i i := by rwa [hbi1, mul_one] at hTb_eq
    have hqi0 : C⁻¹ (Fin.last N) i = 0 := by
      have h0 := sq_eq_zero_iff.mp (mul_left_cancel₀ hr_pos.ne'
        (show ogmRate N * (C⁻¹ (Fin.last N) i * b i) ^ 2 = ogmRate N * 0 by linarith))
      rwa [hbi1, mul_one] at h0
    exact ⟨hbi1, hTi_eq, hqi0, by linarith⟩
  obtain ⟨hTbN, hqN, ht1, ht2⟩ := ogm_terminal_chain h hb_eq
  rw [hδ_eq, ogmDeltaStar_last, Real.sq_sqrt hr_pos.le] at ht1
  have hbN1 : b (Fin.last N) = 1 := by
    linarith [sq_eq_zero_iff.mp (mul_left_cancel₀ hr_pos.ne'
      (show ogmRate N * (1 - b (Fin.last N)) ^ 2 = ogmRate N * 0 by linarith))]
  have hTN1 : T (Fin.last N) (Fin.last N) = 1 := by rwa [hbN1, mul_one] at hTbN
  have hb_all1 : ∀ i : Fin (N + 1), b i = 1 := fun i ↦ by
    by_cases hi : i < Fin.last N
    · exact (hint_eq i hi).1
    · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi)]; exact hbN1
  have hC_eq : C = ogmFactorCStar N := by
    ext i j; rw [ogmFactorCStar_eq_one]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [h.2.1.2.2.2.1.apply_of_lt hij, one_apply_ne hij.ne]
    · rw [h.2.1.2.2.2.1.apply_diag i, one_apply_eq]
    · rw [one_apply_ne hji.ne']
      have h1 := hC_bd i j hji (by rw [hb_all1 i]; exact zero_lt_one)
      rw [hb_all1 i, sub_self] at h1; linarith [h.2.1.2.2.2.2.1 i j hji]
  have habove0 : ∀ k j : Fin (N + 1), k.1 + 1 < j.1 → T k j = 0 := fun k j hkj ↦ by
    obtain ⟨hm_lt, hnn, hup⟩ := ogm_above_superdiag_bound h.2.1.1 h.2.1.2.2.1 hb_eq hb_nn hkj
    have hgap0 := (hint_eq _ hm_lt).2.2.2
    simp only [hb_all1 j, mul_one] at hnn hup; linarith
  have hT_eq : T = ogmFactorTStar N := by
    ext i j; rw [ogmFactorTStar_apply]
    by_cases hij_eq : i = j
    · subst hij_eq; simp only [↓reduceIte]
      by_cases hi : i < Fin.last N
      · exact (hint_eq i hi).2.1
      · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), hTN1, ogmFactorTStar_apply_diag]; simp
    · simp only [hij_eq, ↓reduceIte]
      by_cases hij1 : i.1 + 1 = j.1
      · have hi : i < Fin.last N := by simp [Fin.lt_def]; have := j.2; omega
        have hrow := ogm_superdiag_row_eq h.2.1.1 hb_eq hij1
        have htail0 : ∑ l ∈ Finset.Ioi j, T i l * b l = 0 := Finset.sum_eq_zero fun l hl ↦ by
          rw [habove0 i l (by have := Fin.lt_def.mp (Finset.mem_Ioi.mp hl); omega), zero_mul]
        simp only [hb_all1 j, hb_all1 i, mul_one, htail0, sub_zero, (hint_eq i hi).2.1] at hrow
        simp [hij1, hrow]
      · simp only [hij1, ↓reduceIte]
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact h.2.1.1 hji
        · exact absurd rfl hij_eq
        · exact habove0 i j (by have := Fin.lt_def.mp hij; omega)
  refine ⟨hT_eq, hC_eq, fun i ↦ ?_⟩
  have hp_eq : (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i = ogmDeltaStar N i := by
    have h1 := congrFun hδ_eq i; dsimp [ogmDelta] at h1; rwa [hb_all1 i, mul_one] at h1
  rw [hp_eq]
  by_cases hi : i < Fin.last N
  · rw [(hint_eq i hi).2.1, (hint_eq i hi).2.2.1, ogmFactorTStar_apply_diag, ogmDeltaStar_of_lt hi]
    simp only [hi, ↓reduceIte]; field_simp [hr_pos.ne']; ring
  · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), hTN1, hqN, ogmDeltaStar_last,
      Real.sq_sqrt hr_pos.le]
    field_simp [hr_pos.ne']; ring

end ProjectionOntoSimplex

/-! ### 4. Uniqueness of limiting optimal factors -/

section LimitingFactors

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma tendsto_of_mul_tendsto_one {u b : ℕ → ℝ} {L : ℝ}
    (hub : Filter.Tendsto (fun k ↦ u k * b k) Filter.atTop (nhds L))
    (hb : Filter.Tendsto b Filter.atTop (nhds 1)) : Filter.Tendsto u Filter.atTop (nhds L) := by
  have hdiv := hub.div hb one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hb.eventually_ne one_ne_zero] with k hk; exact mul_div_cancel_right₀ (u k) hk

private lemma tendsto_cancel_left {u v : ℕ → ℝ} {c L : ℝ} (hc : c ≠ 0)
    (hu : Filter.Tendsto u Filter.atTop (nhds c))
    (huv : Filter.Tendsto (fun k ↦ u k * v k) Filter.atTop (nhds (c * L))) :
    Filter.Tendsto v Filter.atTop (nhds L) := by
  have hdiv := huv.div hu hc; rw [mul_div_cancel_left₀ L hc] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hu.eventually_ne hc] with k hk; exact mul_div_cancel_left₀ (v k) hk

/-- Stability and uniqueness of limiting optimal factors (`prop:ogm-limiting-factors`,
`app:limiting-factors`): for fixed `W`, any sequence `(Tseq k, Cseq k, rseq k)` feasible in
`eq:ogm-TC-problem` with `rseq k → ogmRate N` satisfies `Tseq k → ogmFactorTStar N` and
`Cseq k → ogmFactorCStar N`. -/
theorem tendsto_ogmFactors_of_tendsto_rate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {Tseq Cseq : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {rseq : ℕ → ℝ}
    (hfeas : ∀ k, IsOGMTCFeasible W (Tseq k) (Cseq k) (rseq k))
    (hr : Filter.Tendsto rseq Filter.atTop (nhds (ogmRate N))) :
    Filter.Tendsto Tseq Filter.atTop (nhds (ogmFactorTStar N)) ∧
    Filter.Tendsto Cseq Filter.atTop (nhds (ogmFactorCStar N)) := by
  choose bseq hb_eq hb_nn hb_le1 _ hC_bd using fun k ↦ exists_ogm_backward_vec (hfeas k)
  let δseq : ℕ → Fin (N + 1) → ℝ := fun k ↦ ogmDelta (Tseq k) (bseq k)
  have hδ_coord : ∀ i : Fin (N + 1),
      Filter.Tendsto (fun k ↦ δseq k i) Filter.atTop (nhds (ogmDeltaStar N i)) :=
    tendsto_pi_nhds.mp (tendsto_ogmDeltaStar_of_simplexObj_le_tendsto
      (fun k ↦ ogm_delta_mem_stdSimplexSet (hfeas k).2.1 (hb_eq k) (hb_nn k))
      (fun k ↦ ogm_simplexObj_le (hfeas k) (hb_eq k) (hb_nn k) (hb_le1 k)) hr)
  have hr_pos : 0 < ogmRate N := ogmRate_pos N
  have hint_lim : ∀ i : Fin (N + 1), i < Fin.last N →
      Filter.Tendsto (fun k ↦ bseq k i) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k ↦ Tseq k i i) Filter.atTop (nhds (ogmFactorTStar N i i)) ∧
      Filter.Tendsto (fun k ↦ (∑ j ∈ Finset.Iic i, δseq k j) - Tseq k i i * bseq k i)
        Filter.atTop (nhds 0) := fun i hi ↦ by
    let dStar := ogmFactorTStar N i i
    have hd_pos : 0 < dStar := ogmFactorTStar_diag_pos N i
    have hS_lim : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.Iic i, δseq k j)
        Filter.atTop (nhds dStar) := by
      rw [show dStar = _ from (sum_Iic_ogmDeltaStar_eq_diag N i).symm]
      exact tendsto_sum_finset (Finset.Iic i) fun j _ ↦ hδ_coord j
    have hL_lim : Filter.Tendsto (fun k ↦ δseq k i ^ 2)
        Filter.atTop (nhds (2 * ogmRate N * dStar)) := by
      rw [← ogmDeltaStar_sq_of_lt hi]; exact (hδ_coord i).pow 2
    have hR_lim : Filter.Tendsto (fun k ↦ 2 * rseq k * ∑ j ∈ Finset.Iic i, δseq k j)
        Filter.atTop (nhds (2 * ogmRate N * dStar)) := (tendsto_const_nhds.mul hr).mul hS_lim
    have hchain : ∀ k,
        δseq k i ^ 2 ≤ 2 * rseq k * (Tseq k i i * bseq k i) * bseq k i ∧
        2 * rseq k * (Tseq k i i * bseq k i) * bseq k i ≤ 2 * rseq k * (Tseq k i i * bseq k i) ∧
        2 * rseq k * (Tseq k i i * bseq k i) ≤ 2 * rseq k * ∑ j ∈ Finset.Iic i, δseq k j :=
      fun k ↦ by
        obtain ⟨hc1, hc2, hc3⟩ := ogm_interior_chain (hfeas k) (hb_eq k) (hb_nn k) (hb_le1 k) hi
        have hq_nn : 0 ≤ rseq k * ((Cseq k)⁻¹ (Fin.last N) i * bseq k i) ^ 2 :=
          mul_nonneg (hfeas k).2.2.2.le (sq_nonneg _)
        exact ⟨by linarith, hc2, hc3⟩
    have h2rTb_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le hL_lim hR_lim
      (fun k ↦ (hchain k).1.trans (hchain k).2.1) (fun k ↦ (hchain k).2.2)
    have h2rTbb_lim : Filter.Tendsto (fun k ↦ (2 * rseq k * (Tseq k i i * bseq k i)) * bseq k i)
        Filter.atTop (nhds ((2 * ogmRate N * dStar) * 1)) := by
      rw [mul_one]; exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL_lim hR_lim
        (fun k ↦ (hchain k).1) (fun k ↦ (hchain k).2.1.trans (hchain k).2.2)
    have hb_i_lim := tendsto_cancel_left (by positivity) h2rTb_lim h2rTbb_lim
    have hTb_lim := tendsto_cancel_left (by positivity : 2 * ogmRate N ≠ 0)
      (tendsto_const_nhds.mul hr) h2rTb_lim
    exact ⟨hb_i_lim, tendsto_of_mul_tendsto_one hTb_lim hb_i_lim,
      by simpa only [sub_self] using hS_lim.sub hTb_lim⟩
  have hterm_lim :
      Filter.Tendsto (fun k ↦ bseq k (Fin.last N)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k ↦ Tseq k (Fin.last N) (Fin.last N)) Filter.atTop (nhds 1) := by
    have hL : Filter.Tendsto (fun k ↦ δseq k (Fin.last N) ^ 2) Filter.atTop (nhds (ogmRate N)) := by
      rw [← Real.sq_sqrt hr_pos.le, ← ogmDeltaStar_last]; exact (hδ_coord (Fin.last N)).pow 2
    have hmid := tendsto_of_tendsto_of_tendsto_of_le_of_le hL hr
      (fun k ↦ (ogm_terminal_chain (hfeas k) (hb_eq k)).2.2.1)
      (fun k ↦ (ogm_terminal_chain (hfeas k) (hb_eq k)).2.2.2)
    have hr_sq_lim : Filter.Tendsto (fun k ↦ rseq k * (1 - bseq k (Fin.last N)) ^ 2)
        Filter.atTop (nhds (ogmRate N * 0)) := by
      have hsub := hr.sub hmid; simp only [sub_sub_cancel, sub_self, mul_zero] at hsub ⊢; exact hsub
    have hsq_lim := tendsto_cancel_left hr_pos.ne' hr hr_sq_lim
    have h1mb_lim : Filter.Tendsto (fun k ↦ 1 - bseq k (Fin.last N)) Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim; rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr' (Eventually.of_forall fun k ↦
        Real.sqrt_sq (by linarith [hb_le1 k (Fin.last N)]))
    have hbN_lim : Filter.Tendsto (fun k ↦ bseq k (Fin.last N)) Filter.atTop (nhds 1) := by
      simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1mb_lim
    have hTbN_one : Filter.Tendsto
        (fun k ↦ Tseq k (Fin.last N) (Fin.last N) * bseq k (Fin.last N)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
        ((ogm_terminal_chain (hfeas k) (hb_eq k)).1).symm)
    exact ⟨hbN_lim, tendsto_of_mul_tendsto_one hTbN_one hbN_lim⟩
  have hb_all_lim : ∀ i : Fin (N + 1),
      Filter.Tendsto (fun k ↦ bseq k i) Filter.atTop (nhds 1) := fun i ↦ by
    by_cases hi : i < Fin.last N
    · exact (hint_lim i hi).1
    · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi)]; exact hterm_lim.1
  have habove_lim : ∀ i j : Fin (N + 1), i.1 + 1 < j.1 →
      Filter.Tendsto (fun k ↦ Tseq k i j) Filter.atTop (nhds 0) := fun i j hij ↦ by
    let m : Fin (N + 1) := ⟨i.1 + 1, by have := j.2; omega⟩
    have hm_lt : m < Fin.last N := by simp [m, Fin.lt_def]; have := j.2; omega
    have hprod := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hint_lim m hm_lt).2.2
      (fun k ↦ (ogm_above_superdiag_bound (hfeas k).2.1.1 (hfeas k).2.1.2.2.1
        (hb_eq k) (hb_nn k) hij).2.1)
      (fun k ↦ (ogm_above_superdiag_bound (hfeas k).2.1.1 (hfeas k).2.1.2.2.1
        (hb_eq k) (hb_nn k) hij).2.2)
    simpa only [neg_neg, neg_zero] using (tendsto_of_mul_tendsto_one hprod (hb_all_lim j)).neg
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_,
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  · rw [ogmFactorTStar_apply]
    by_cases hij_eq : i = j
    · subst hij_eq; simp only [↓reduceIte]
      by_cases hi : i < Fin.last N
      · exact (hint_lim i hi).2.1
      · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), ogmFactorTStar_apply_diag]
        simpa using hterm_lim.2
    · simp only [hij_eq, ↓reduceIte]
      by_cases hij1 : i.1 + 1 = j.1
      · simp only [hij1, ↓reduceIte]
        have hi : i < Fin.last N := by simp [Fin.lt_def]; have := j.2; omega
        have htail : Filter.Tendsto (fun k ↦ ∑ l ∈ Finset.Ioi j, Tseq k i l * bseq k l)
            Filter.atTop (nhds 0) := by
          rw [show (0 : ℝ) = ∑ _ ∈ Finset.Ioi j, 0 by simp]
          refine tendsto_sum_finset (Finset.Ioi j) fun l hl ↦ ?_
          have hil : i.1 + 1 < l.1 := by have := Fin.lt_def.mp (Finset.mem_Ioi.mp hl); omega
          simpa only [zero_mul] using (habove_lim i l hil).mul (hb_all_lim l)
        have hhead : Filter.Tendsto
            (fun k ↦ -Tseq k i i * bseq k i - ∑ l ∈ Finset.Ioi j, Tseq k i l * bseq k l)
            Filter.atTop (nhds (-ogmFactorTStar N i i)) := by
          simpa only [mul_one, sub_zero] using
            (((hint_lim i hi).2.1.neg).mul (hb_all_lim i)).sub htail
        exact tendsto_of_mul_tendsto_one (hhead.congr' (Eventually.of_forall fun k ↦
          (ogm_superdiag_row_eq (hfeas k).2.1.1 (hb_eq k) hij1).symm)) (hb_all_lim j)
      · simp only [hij1, ↓reduceIte]
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ((hfeas k).2.1.1 hji).symm)
        · exact absurd rfl hij_eq
        · exact habove_lim i j (by have := Fin.lt_def.mp hij; omega)
  · rw [ogmFactorCStar_eq_one]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [one_apply_ne hij.ne]; exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun k ↦ ((hfeas k).2.1.2.2.2.1.apply_of_lt hij).symm)
    · rw [one_apply_eq]; exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun k ↦ ((hfeas k).2.1.2.2.2.1.apply_diag i).symm)
    · rw [one_apply_ne hji.ne']
      have h1mb : Filter.Tendsto (fun k ↦ 1 - bseq k i) Filter.atTop (nhds 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb_all_lim i)
      have hev_up : ∀ᶠ k in Filter.atTop, -Cseq k i j ≤ 1 - bseq k i := by
        filter_upwards [(hb_all_lim i).eventually (lt_mem_nhds zero_lt_one)] with k hk
        exact hC_bd k i j hji hk
      have hneg := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1mb
        (Eventually.of_forall fun k ↦ neg_nonneg.mpr ((hfeas k).2.1.2.2.2.2.1 i j hji)) hev_up
      simpa only [neg_neg, neg_zero] using hneg.neg

end LimitingFactors

/-! ### 5. Rediscovery of OGM and minimax optimality and uniqueness (Theorem 1.1) -/

section RediscoveryAndMainTheorem

private lemma ogmFactorTStar_admissible (N : ℕ) :
    IsOGMAdmissibleFactors (ogmFactorTStar N) (ogmFactorCStar N) ∧
    (ogmFactorTStar N)ᵀ.mulVec (onesVec (Fin (N + 1))) = ogmDeltaStar N ∧
    ∀ i : Fin (N + 1),
      (((ogmFactorTStar N)ᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 / (2 * ogmRate N) =
        ogmFactorTStar N i i - (1 / 2 : ℝ) * ((ogmFactorCStar N)⁻¹ (Fin.last N) i) ^ 2 := by
  have hTu := ogmFactorTStar_isUpperTriangular N
  have hTd : ∀ i, 0 ≤ ogmFactorTStar N i i := fun i ↦ (ogmFactorTStar_diag_pos N i).le
  have hTn : ∀ i j, i < j → ogmFactorTStar N i j ≤ 0 := fun i j hij ↦ by
    rw [ogmFactorTStar_apply]; simp only [hij.ne, ↓reduceIte]; have := hTd i; split_ifs <;> linarith
  have hOff : HasNonposOffDiag (ogmFactorTStar N * ogmFactorCStar N) := by
    rw [ogmFactorCStar_eq_one, Matrix.mul_one, hasNonposOffDiag_iff]; intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hTn i j hlt
    · exact absurd rfl hij
    · exact (hTu hgt).le
  have hRow : (ogmFactorTStar N).mulVec (onesVec (Fin (N + 1))) = stdBasis (Fin.last N) := by
    ext i; rw [ogmFactorTStar_eq_diagonal_mul_upperBidiagDiff, ← mulVec_mulVec, mulVec_diagonal]
    by_cases hi : i < Fin.last N
    · have hi'lt : i.1 + 1 < N + 1 := by have := Fin.lt_def.mp hi; simp at this; omega
      let i' : Fin (N + 1) := ⟨i.1 + 1, hi'lt⟩
      have hne : i ≠ i' := by simp [i', Fin.ext_iff]
      have hsum : (upperBidiagDiff N *ᵥ onesVec (Fin (N + 1))) i = 0 := by
        rw [mulVec_onesVec, ← Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset _))]
        · rw [Finset.sum_pair hne]; simp [i', hne]
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [Ne.symm hj.1, show i.1 + 1 ≠ j.1 from fun h ↦ hj.2 (Fin.ext h.symm)]
      rw [hsum, mul_zero, stdBasis_apply_ne hi.ne]
    · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), mulVec_onesVec,
        Finset.sum_eq_single (Fin.last N)]
      · simp [ogmFactorTStar_apply_diag]
      · intro j _ hj; simp [hj.symm, show N + 1 ≠ j.1 by have := j.2; omega]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hCol : (ogmFactorTStar N)ᵀ.mulVec (onesVec (Fin (N + 1))) = ogmDeltaStar N := by
    ext ⟨m, hm⟩; rw [transpose_mulVec_onesVec]
    cases m with
    | zero =>
      change ∑ i : Fin (N + 1), ogmFactorTStar N i 0 = ogmDeltaStar N 0
      rw [Finset.sum_eq_single 0]
      · rw [← sum_Iic_ogmDeltaStar_eq_diag]
        have hI0 : Finset.Iic (0 : Fin (N + 1)) = {0} := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_singleton]
          exact ⟨fun h ↦ le_antisymm h (Fin.zero_le k), fun h ↦ h.le⟩
        rw [hI0, Finset.sum_singleton]
      · intro i _ hi0; rw [ogmFactorTStar_apply]; simp [hi0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ m =>
      let j₁ : Fin (N + 1) := ⟨m + 1, hm⟩
      let j₀ : Fin (N + 1) := ⟨m, by omega⟩
      change ∑ i : Fin (N + 1), ogmFactorTStar N i j₁ = ogmDeltaStar N j₁
      have hne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
      rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁} : Finset _))]
      · rw [Finset.sum_pair hne]
        have h1 : ogmFactorTStar N j₀ j₁ = -ogmFactorTStar N j₀ j₀ := by
          rw [ogmFactorTStar_apply]; simp [j₀, j₁, hne]
        rw [h1, ← sum_Iic_ogmDeltaStar_eq_diag N j₀, ← sum_Iic_ogmDeltaStar_eq_diag N j₁]
        have hins : Finset.Iic j₁ = insert j₁ (Finset.Iic j₀) := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
            j₀, j₁]; omega
        rw [hins, Finset.sum_insert (by simp [j₀, j₁, Fin.le_iff_val_le_val])]; ring
      · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hns : i.1 + 1 ≠ j₁.1 := by intro h; apply hi.1; ext; dsimp [j₀]; dsimp [j₁] at h; omega
        rw [ogmFactorTStar_apply]; simp [hi.2, hns]
  have hAdm : IsOGMAdmissibleFactors (ogmFactorTStar N) (ogmFactorCStar N) :=
    ⟨hTu, hTd, hTn, isUnitLowerTriangular_one,
      fun i j hji ↦ by rw [ogmFactorCStar_eq_one, one_apply_ne hji.ne'], hOff,
      fun i ↦ by rw [ogmFactorCStar_eq_one, Matrix.mul_one, hRow], fun j ↦ by
        rw [ogmFactorCStar_eq_one, transpose_one, Matrix.one_mul, hCol]
        exact (ogmDeltaStar_pos N j).le⟩
  refine ⟨hAdm, hCol, fun i ↦ ?_⟩
  have hr_pos := ogmRate_pos N
  rw [hCol, ogmFactorCStar_eq_one, inv_one]
  by_cases hi : i < Fin.last N
  · rw [ogmDeltaStar_of_lt hi, ogmFactorTStar_apply_diag, one_apply_ne hi.ne']
    simp only [hi, ↓reduceIte]; field_simp [hr_pos.ne']; ring
  · rw [le_antisymm (Fin.le_last i) (not_lt.mp hi), ogmDeltaStar_last, Real.sq_sqrt hr_pos.le,
      ogmFactorTStar_apply_diag, one_apply_eq]
    simp only [lt_irrefl, ↓reduceIte]; field_simp [hr_pos.ne']; ring

private lemma diag_mul_ogmMatrix_of_le {N : ℕ} {m i : Fin (N + 1)} (him : i ≤ m) :
    ogmFactorTStar N m m * ogmMatrix N m i =
      ogmFactorTStar N i i +
        (ogmDeltaStar N i / ogmRate N) * (ogmFactorTStar N m m - ogmFactorTStar N i i) := by
  rcases eq_or_lt_of_le him with rfl | hlt
  · rw [ogmMatrix_apply_diag]; ring
  · have hi_lt : i < Fin.last N := hlt.trans_le (Fin.le_last m)
    have hr_ne := (ogmRate_pos N).ne'
    rw [ogmFactorTStar_apply_diag N i, ogmDeltaStar_of_lt hi_lt]
    simp only [hi_lt, ↓reduceIte]
    by_cases hm_lt : m < Fin.last N
    · have hθm_ne := (ogmTheta_pos N m).ne'
      rw [ogmFactorTStar_apply_diag N m, ogmMatrix_apply_lt_lt hlt hm_lt]
      simp only [hm_lt, ↓reduceIte]; field_simp [hr_ne, hθm_ne]
    · rw [le_antisymm (Fin.le_last m) (not_lt.mp hm_lt)]
      have hθN_ne := (ogmTheta_pos N (Fin.last N)).ne'
      rw [ogmFactorTStar_apply_diag N (Fin.last N), ogmMatrix_apply_last_of_lt hi_lt]
      simp only [lt_irrefl, ↓reduceIte, ogmRate_def]; field_simp [hθN_ne]

/-- Explicit zero-slack completion product `(T_F^⋆)ᵀ * W_{\mathtt{OGM}}`
(`eq:forward-tight-completion`, `subsec:discovering-ogm`). -/
theorem ogmFactorTStar_transpose_mul_ogmMatrix (N : ℕ) (n i : Fin (N + 1)) :
    ((ogmFactorTStar N)ᵀ * ogmMatrix N) n i =
      if n = i then ogmFactorTStar N i i
      else if i < n then ogmDeltaStar N n * ogmDeltaStar N i / ogmRate N else 0 := by
  have hTt : (ogmFactorTStar N)ᵀ.IsLowerTriangular := fun a b hab ↦
    ogmFactorTStar_isUpperTriangular N hab
  have hWu := ogmMatrix_isUnitLowerTriangular N
  rcases lt_trichotomy n i with hni | rfl | hin
  · simp [hni.ne, not_lt_of_gt hni, (hTt.mul hWu.isLowerTriangular) hni]
  · simp [mul_apply_diag_of_isLowerTriangular hTt hWu.isLowerTriangular]
  · simp only [hin.ne', hin, ↓reduceIte]
    have hn0_pos : 1 ≤ n.1 := by have := Fin.lt_def.mp hin; omega
    let n₀ : Fin (N + 1) := ⟨n.1 - 1, by omega⟩
    have hin₀ : i ≤ n₀ := by simp [n₀, Fin.le_iff_val_le_val]; have := Fin.lt_def.mp hin; omega
    have hne : n₀ ≠ n := by simp [n₀, Fin.ext_iff]; omega
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({n₀, n} : Finset _))]
    · rw [Finset.sum_pair hne, transpose_apply, transpose_apply]
      have hsub : ogmFactorTStar N n₀ n = -ogmFactorTStar N n₀ n₀ := by
        have hn1 : n₀.1 + 1 = n.1 := by dsimp [n₀]; omega
        rw [ogmFactorTStar_apply]; simp [hne, hn1]
      rw [hsub, neg_mul, diag_mul_ogmMatrix_of_le hin.le, diag_mul_ogmMatrix_of_le hin₀]
      have hdiff : ogmFactorTStar N n n = ogmDeltaStar N n + ogmFactorTStar N n₀ n₀ := by
        rw [← sum_Iic_ogmDeltaStar_eq_diag N n, ← sum_Iic_ogmDeltaStar_eq_diag N n₀]
        have hins : Finset.Iic n = insert n (Finset.Iic n₀) := by
          ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
            n₀]; omega
        have hnot : n ∉ Finset.Iic n₀ := by
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val]; dsimp [n₀]; omega
        rw [hins, Finset.sum_insert hnot]
      rw [hdiff]; ring
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hns : k.1 + 1 ≠ n.1 := by intro h; apply hk.1; ext; dsimp [n₀]; omega
      rw [transpose_apply, ogmFactorTStar_apply]; simp [hk.2, hns]

/-- `ogmMatrix N` is feasible in the `TC` reformulation at `(ogmFactorTStar N, ogmFactorCStar N,
ogmRate N)` (`subsec:discovering-ogm`). -/
theorem ogmMatrix_tc_feasible (N : ℕ) :
    IsOGMTCFeasible (ogmMatrix N) (ogmFactorTStar N) (ogmFactorCStar N) (ogmRate N) := by
  obtain ⟨hAdm, hCol, hDiagEq⟩ := ogmFactorTStar_admissible N
  have hr := ogmRate_pos N
  have hCu : (ogmFactorCStar N).IsUnitLowerTriangular := by
    rw [ogmFactorCStar_eq_one]; exact isUnitLowerTriangular_one
  refine ⟨ogmMatrix_isUnitLowerTriangular N, hAdm, (tc_psd_iff_reducedSlack hCu hr).mpr ?_, hr⟩
  suffices h0 : ogmReducedSlack (ogmMatrix N) (ogmFactorTStar N) (ogmFactorCStar N) (ogmRate N) =
      0 by rw [h0]; exact PosSemidef.zero
  dsimp [ogmReducedSlack]; rw [hCol, ogmFactorCStar_eq_one, inv_one, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, symMatrix_apply, ogmFactorTStar_transpose_mul_ogmMatrix,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hi_ne : Fin.last N ≠ i := (hij.trans_le (Fin.le_last j)).ne'
    simp only [hij.ne, hij.ne', not_lt_of_gt hij, hij, ↓reduceIte, one_apply_ne hi_ne, zero_mul]
    ring
  · simp only [↓reduceIte]
    have hd := hDiagEq i; rw [hCol, ogmFactorCStar_eq_one, inv_one] at hd
    linarith [show (1 / (2 * ogmRate N)) * (ogmDeltaStar N i * ogmDeltaStar N i) =
        (ogmDeltaStar N i) ^ 2 / (2 * ogmRate N) by ring,
      show (1 / 2 : ℝ) *
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Fin.last N) i *
          (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Fin.last N) i) =
        (1 / 2 : ℝ) * ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Fin.last N) i) ^ 2 by ring]
  · have hj_ne : Fin.last N ≠ j := (hji.trans_le (Fin.le_last i)).ne'
    simp only [hji.ne', hji.ne, hji, not_lt_of_gt hji, ↓reduceIte, one_apply_ne hj_ne, mul_zero]
    ring

/-- The compact distance-to-suboptimality dual PEP optimal value of `ogmMatrix N` is at most
`ogmRate N`. -/
theorem distDualPEPVal_ogmMatrix_le (N : ℕ) : distDualPEPVal (ogmMatrix N) ≤ ogmRate N := by
  rw [distDualPEPVal_def]
  exact csInf_le ⟨0, fun _ ⟨_, hd⟩ ↦ hd.nonneg⟩
    ⟨-(ogmFactorTStar N * ogmFactorCStar N), (ogmMatrix_tc_feasible N).isDistDualPEPFeasible⟩

/-- In every dimension `d`, the worst-case suboptimality of `ogmMatrix N` over `probClassDist d` is
at most `ogmRate N`. -/
theorem worstCaseDistToSubopt_ogmMatrix_le (d N : ℕ) :
    worstCaseDistToSubopt d (ogmMatrix N) ≤ ogmRate N :=
  (worstCaseDistToSubopt_le_distPrimalPEPVal d (ogmMatrix N)).trans
    ((distPrimalPEPVal_le_distDualPEPVal (ogmMatrix_isUnitLowerTriangular N)).trans
      (distDualPEPVal_ogmMatrix_le N))

private lemma posSemidef_of_tendsto_entrywise {N : ℕ}
    {Mseq : ℕ → Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    {M : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hPsd : ∀ k, (Mseq k).PosSemidef)
    (hlim : ∀ x y, Filter.Tendsto (fun k ↦ Mseq k x y) Filter.atTop (nhds (M x y))) :
    M.PosSemidef := by
  have hSymm : M.IsSymm := by
    ext x y; rw [transpose_apply]
    exact tendsto_nhds_unique (hlim y x) ((hlim x y).congr fun k ↦
      ((isHermitian_iff_isSymm.mp (hPsd k).isHermitian).apply x y).symm)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hSymm, fun z ↦ ?_⟩
  simp only [star_trivial]
  have hqlim : Filter.Tendsto (fun k ↦ dotProduct z ((Mseq k).mulVec z))
      Filter.atTop (nhds (dotProduct z (M.mulVec z))) := by
    simp only [dotProduct, mulVec]
    refine tendsto_sum_finset Finset.univ fun x _ ↦ tendsto_const_nhds.mul ?_
    exact tendsto_sum_finset Finset.univ fun y _ ↦ (hlim x y).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hqlim (Eventually.of_forall fun k ↦ by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp (hPsd k)).2 z)

/-- Universal dual-PEP lower bound `ogmRate N ≤ distDualPEPVal W` for every unit lower triangular
method `W` (`thm:disttosubopt`). -/
theorem ogmRate_le_distDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ogmRate N ≤ distDualPEPVal W := by
  obtain ⟨Λseq, rseq, hseq, hr_lim⟩ := exists_pos_distDualPEPFeasible_seq hW
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hr_lim (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨T, C, _, hTC⟩ := (hseq k).2.exists_ogmTCFeasible hW (hseq k).1
  exact hTC.ogmRate_le

/-- Exact optimality and uniqueness for `distDualPEPVal`: for unit lower triangular `W`,
`distDualPEPVal W = ogmRate N` if and only if `W = ogmMatrix N`. -/
theorem distDualPEPVal_eq_ogmRate_iff {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    distDualPEPVal W = ogmRate N ↔ W = ogmMatrix N := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ le_antisymm (distDualPEPVal_ogmMatrix_le N)
    (ogmRate_le_distDualPEPVal (ogmMatrix_isUnitLowerTriangular N))⟩
  obtain ⟨Λseq, rseq, hseq, hr_lim⟩ := exists_pos_distDualPEPFeasible_seq hW
  rw [hEq] at hr_lim
  choose Tseq Cseq _ hTC using fun k ↦ (hseq k).2.exists_ogmTCFeasible hW (hseq k).1
  obtain ⟨hT_lim, hC_lim⟩ := tendsto_ogmFactors_of_tendsto_rate hTC hr_lim
  have hTC_prod : ∀ a b, Filter.Tendsto (fun k ↦ (Tseq k * Cseq k) a b) Filter.atTop
      (nhds ((ogmFactorTStar N * ogmFactorCStar N) a b)) := fun a b ↦ by
    simp only [Matrix.mul_apply]; exact tendsto_sum_finset Finset.univ fun c _ ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT_lim a) c).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC_lim c) b)
  have hWTC_prod : ∀ a b, Filter.Tendsto (fun k ↦ (Wᵀ * (Tseq k * Cseq k)) a b) Filter.atTop
      (nhds ((Wᵀ * (ogmFactorTStar N * ogmFactorCStar N)) a b)) := fun a b ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_sum_finset Finset.univ fun c _ ↦ tendsto_const_nhds.mul (hTC_prod c b)
  have hCol_lim : ∀ j, Filter.Tendsto
      (fun k ↦ (-(1 / 2 : ℝ) • (((Cseq k)ᵀ * (Tseq k)ᵀ).mulVec (onesVec (Fin (N + 1))))) j)
      Filter.atTop (nhds (-(1 / 2 : ℝ) •
        (((ogmFactorCStar N)ᵀ * (ogmFactorTStar N)ᵀ).mulVec (onesVec (Fin (N + 1)))) j)) :=
    fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← transpose_mul, transpose_mulVec_onesVec]
      exact tendsto_const_nhds.mul (tendsto_sum_finset Finset.univ fun i _ ↦ hTC_prod i j)
  have hPsd_lim : (scalarTopLeftBlock (ogmRate N / 2)
      (-(1 / 2 : ℝ) •
        (((ogmFactorCStar N)ᵀ * (ogmFactorTStar N)ᵀ).mulVec (onesVec (Fin (N + 1)))))
      (symMatrix (Wᵀ * (ogmFactorTStar N * ogmFactorCStar N)) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef := by
    refine posSemidef_of_tendsto_entrywise (fun k ↦ (hTC k).2.2.1) fun x y ↦ ?_
    rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j
    · simp only [scalarTopLeftBlock_inl_inl]; exact hr_lim.div_const 2
    · simp only [scalarTopLeftBlock_inl_inr]; exact hCol_lim j
    · simp only [scalarTopLeftBlock_inr_inl]; exact hCol_lim i
    · simp only [scalarTopLeftBlock_inr_inr, Matrix.sub_apply, symMatrix_apply]
      exact (((hWTC_prod i j).add (hWTC_prod j i)).div_const 2).sub tendsto_const_nhds
  obtain ⟨hAdm, _, hDiagEq⟩ := ogmFactorTStar_admissible N
  exact ogm_eliminate_W_unique (isUnit_det_ogmFactorTStar N) hDiagEq
    ⟨hW, hAdm, hPsd_lim, ogmRate_pos N⟩ (ogmMatrix_tc_feasible N)

/-- Exact worst-case suboptimality guarantee `worstCaseDistToSubopt d (ogmMatrix N) = ogmRate N` for
`N + 2 ≤ d` (`thm:disttosubopt`). -/
theorem worstCaseDistToSubopt_ogmMatrix {N d : ℕ} (hd : N + 2 ≤ d) :
    worstCaseDistToSubopt d (ogmMatrix N) = ogmRate N := by
  rw [worstCaseDistToSubopt_eq_distDualPEPVal hd (ogmMatrix_isUnitLowerTriangular N)]
  exact (distDualPEPVal_eq_ogmRate_iff (ogmMatrix_isUnitLowerTriangular N)).mpr rfl

/-- Minimax lower bound `ogmRate N ≤ worstCaseDistToSubopt d W` for every `W ∈ fixedStepMethods N`
when `N + 2 ≤ d` (`thm:disttosubopt`). -/
theorem ogmRate_le_worstCaseDistToSubopt {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    ogmRate N ≤ worstCaseDistToSubopt d W := by
  rw [worstCaseDistToSubopt_eq_distDualPEPVal hd (mem_fixedStepMethods_iff.mp hW)]
  exact ogmRate_le_distDualPEPVal (mem_fixedStepMethods_iff.mp hW)

/-- Exact minimax optimal distance-to-suboptimality rate `minimaxDistToSubopt N d = ogmRate N` when
`N + 2 ≤ d` (`thm:disttosubopt`). -/
theorem minimaxDistToSubopt_eq_ogmRate {N d : ℕ} (hd : N + 2 ≤ d) :
    minimaxDistToSubopt N d = ogmRate N := by
  rw [minimaxDistToSubopt_def]
  refine le_antisymm
    (csInf_le ⟨ogmRate N, fun _ ⟨W, hW, hEq⟩ ↦ hEq ▸ ogmRate_le_worstCaseDistToSubopt hd hW⟩
      ⟨ogmMatrix N, ogmMatrix_mem_fixedStepMethods N, worstCaseDistToSubopt_ogmMatrix hd⟩)
    (le_csInf ((nonempty_fixedStepMethods N).image _)
      fun _ ⟨W, hW, hEq⟩ ↦ hEq ▸ ogmRate_le_worstCaseDistToSubopt hd hW)

/-- Minimax optimality and uniqueness of OGM (`thm:disttosubopt`): when `N + 2 ≤ d`, a fixed-step
first-order method `W ∈ fixedStepMethods N` attains `minimaxDistToSubopt N d` if and only if
`W = ogmMatrix N`. -/
theorem worstCaseDistToSubopt_eq_minimax_iff_eq_ogmMatrix {N d : ℕ} (hd : N + 2 ≤ d)
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    worstCaseDistToSubopt d W = minimaxDistToSubopt N d ↔ W = ogmMatrix N := by
  rw [minimaxDistToSubopt_eq_ogmRate hd,
    worstCaseDistToSubopt_eq_distDualPEPVal hd (mem_fixedStepMethods_iff.mp hW),
    distDualPEPVal_eq_ogmRate_iff (mem_fixedStepMethods_iff.mp hW)]

/-- Asymptotic minimax distance-to-suboptimality rate `Θ(1 / N ^ 2)` along `d = N + 2`
(`thm:disttosubopt`). -/
theorem minimaxDistToSubopt_isTheta :
    (fun N : ℕ ↦ minimaxDistToSubopt N (N + 2)) =Θ[Filter.atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  rw [show (fun N : ℕ ↦ minimaxDistToSubopt N (N + 2)) = ogmRate from
    funext fun N ↦ minimaxDistToSubopt_eq_ogmRate le_rfl]
  exact ogmRate_isTheta

/-- Asymptotic minimax distance-to-suboptimality rate `Θ(1 / N ^ 2)` for any dimension schedule
`d : ℕ → ℕ` eventually satisfying `N + 2 ≤ d N` (`thm:disttosubopt`). -/
theorem minimaxDistToSubopt_isTheta_of_eventually_ge {d : ℕ → ℕ}
    (hd : ∀ᶠ N in Filter.atTop, N + 2 ≤ d N) :
    (fun N : ℕ ↦ minimaxDistToSubopt N (d N)) =Θ[Filter.atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  have hEq : (fun N : ℕ ↦ minimaxDistToSubopt N (d N)) =ᶠ[Filter.atTop] ogmRate :=
    hd.mono fun _ hN ↦ minimaxDistToSubopt_eq_ogmRate hN
  exact hEq.isTheta.trans ogmRate_isTheta

end RediscoveryAndMainTheorem

end Papers.arxiv_2609_07671
