module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28198.Defs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Sections 2–3: Full Spark, Balan–Wang Formula, and Critical-Threshold Reduction

Formalization of Sections 2 and 3 of Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`),
using standard Lean axioms.

## Main declarations

* Full spark characterizations (Section 2): `isFullSpark_iff_forall_det_isUnit`,
  `isFullSpark_iff_forall_rank`.
* Balan–Wang Lipschitz and condition-number theorem (Section 2):
  `upperLipschitz_eq_spectralNorm`, `lowerLipschitz_eq_deltaParam`,
  `condNumber_eq_spectralNorm_div_deltaParam`.
* Row-addition monotonicity (Section 3): `gram_rowSubmatrix_sub_eq`,
  `posSemidef_gram_rowSubmatrix_sub`, `sigmaMin_rowSubmatrix_mono`.
* Critical-threshold reduction (Section 3): `critical_threshold_reduction`,
  `condNumber_eq_spectralNorm_div_omega`.
* Almost-sure full spark for standard Gaussian matrices (Section 3):
  `ae_isFullSpark_stdGaussianMatrix`.
* Non-degenerate witness: `fullSparkWitness`, `isFullSpark_fullSparkWitness`,
  `fullSparkWitness_critical_threshold`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Real
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2609_28198

/-! ### 1. Full Spark Characterizations -/

section FullSpark

private theorem rank_submatrix_equiv_rows {ι ι' : Type*} [Finite ι] [Finite ι'] {M : ℕ}
    (B : Matrix ι (Fin M) ℝ) (e : ι' ≃ ι) :
    (B.submatrix e id).rank = B.rank := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  have hker : LinearMap.ker (B.submatrix e id).toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      ext i
      have h := congrArg (fun v : EuclideanSpace ℝ ι' ↦ v (e.symm i)) hx
      change ((B.submatrix e id) *ᵥ x.ofLp) (e.symm i) = 0 at h
      simpa [Matrix.mulVec, dotProduct] using h
    · intro hx
      ext i
      have h := congrArg (fun v : EuclideanSpace ℝ ι ↦ v (e i)) hx
      change (B *ᵥ x.ofLp) (e i) = 0 at h
      simpa [Matrix.mulVec, dotProduct] using h
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have h1 := LinearMap.finrank_range_add_finrank_ker (B.submatrix e id).toEuclideanLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [hker] at h1
  omega

private theorem rank_rowSubmatrixFin_eq {N M k : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (S : Finset (Fin N)) (hS : S.card = k) :
    (rowSubmatrixFin A S hS).rank = (rowSubmatrix A S).rank := by
  rw [rowSubmatrixFin_eq_submatrix_rowSubmatrix]
  exact rank_submatrix_equiv_rows (rowSubmatrix A S) (S.orderIsoOfFin hS).toEquiv

private theorem rank_eq_iff_isUnit_det {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    B.rank = M ↔ IsUnit B.det := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, isUnit_iff_ne_zero]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by
    simp [finrank_euclideanSpace]
  have h1 := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  constructor
  · intro hrank
    have hker : LinearMap.ker B.toEuclideanLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      omega
    have hinj : Function.Injective B.mulVecLin := by
      intro x y hxy
      have hsub : B.toEuclideanLin (WithLp.toLp 2 (x - y)) = 0 := by
        ext i
        have hi := congrFun hxy i
        change (B *ᵥ (x - y)) i = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
        exact hi
      have hmem : WithLp.toLp 2 (x - y) ∈ LinearMap.ker B.toEuclideanLin := hsub
      rw [hker, Submodule.mem_bot] at hmem
      funext i
      have hi : (x - y) i = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) hmem
      exact sub_eq_zero.mp hi
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
    have h0 : B.mulVecLin v = B.mulVecLin 0 := by
      simpa [Matrix.mulVecLin_apply] using hv0
    exact hv_ne (hinj h0)
  · intro hdet
    have hker : LinearMap.ker B.toEuclideanLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have hx0' : x.ofLp ≠ 0 := by
        intro h
        exact hx0 (by ext i; exact congrFun h i)
      have hmul : B *ᵥ x.ofLp = 0 := by
        funext i
        exact congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) hx
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x.ofLp, hx0', hmul⟩)
    rw [hker, finrank_bot, add_zero, hdim] at h1
    exact h1

private theorem rank_rowSubmatrix_mono {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    {R T : Finset (Fin N)} (hRT : R ⊆ T) :
    (rowSubmatrix A R).rank ≤ (rowSubmatrix A T).rank := by
  have hker : LinearMap.ker (rowSubmatrix A T).toEuclideanLin ≤
      LinearMap.ker (rowSubmatrix A R).toEuclideanLin := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext i
    have hi : ((rowSubmatrix A T).toEuclideanLin x) ⟨i.1, hRT i.2⟩ = 0 := by
      simp [hx]
    change ((rowSubmatrix A R) *ᵥ x.ofLp) i = 0
    change ((rowSubmatrix A T) *ᵥ x.ofLp) ⟨i.1, hRT i.2⟩ = 0 at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hR := LinearMap.finrank_range_add_finrank_ker (rowSubmatrix A R).toEuclideanLin
  have hT := LinearMap.finrank_range_add_finrank_ker (rowSubmatrix A T).toEuclideanLin
  have hle := Submodule.finrank_mono hker
  omega

private theorem rank_rowSubmatrix_eq_card_of_subset_fullRank {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) {S T : Finset (Fin N)} (hST : S ⊆ T)
    (hT : (rowSubmatrix A T).rank = T.card) :
    (rowSubmatrix A S).rank = S.card := by
  classical
  have hT_trans : (rowSubmatrix A T)ᵀ.rank = T.card := by
    rw [Matrix.rank_transpose, hT]
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hT_trans
  have hdimT : Module.finrank ℝ (EuclideanSpace ℝ T) = T.card := by
    simp [finrank_euclideanSpace]
  have hrnT := LinearMap.finrank_range_add_finrank_ker (rowSubmatrix A T)ᵀ.toEuclideanLin
  have hkerT : LinearMap.ker (rowSubmatrix A T)ᵀ.toEuclideanLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  have hkerS : LinearMap.ker (rowSubmatrix A S)ᵀ.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let w : EuclideanSpace ℝ T :=
      WithLp.toLp 2 (fun i : T ↦ if hi : i.1 ∈ S then v ⟨i.1, hi⟩ else 0)
    have hw : (rowSubmatrix A T)ᵀ.toEuclideanLin w = 0 := by
      ext j
      have hvj : ((rowSubmatrix A S)ᵀ.toEuclideanLin v) j = 0 := by
        rw [hv]
        rfl
      change ((rowSubmatrix A T)ᵀ *ᵥ w.ofLp) j = 0
      change ((rowSubmatrix A S)ᵀ *ᵥ v.ofLp) j = 0 at hvj
      rw [Matrix.mulVec, dotProduct] at hvj ⊢
      have hsumT :
          ∑ i : T, (rowSubmatrix A T)ᵀ j i * w.ofLp i =
            ∑ i ∈ T, (if hi : i ∈ S then A i j * v ⟨i, hi⟩ else 0) := by
        have h1 : ∑ i : T, (rowSubmatrix A T)ᵀ j i * w.ofLp i =
            ∑ i ∈ T.attach, (if hi : i.1 ∈ S then A i.1 j * v ⟨i.1, hi⟩ else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply, rowSubmatrix_apply, w]
          split_ifs <;> ring
        rw [h1]
        exact Finset.sum_attach T (fun i ↦ if hi : i ∈ S then A i j * v ⟨i, hi⟩ else 0)
      have hsumS :
          ∑ i : S, (rowSubmatrix A S)ᵀ j i * v.ofLp i =
            ∑ i ∈ S.attach, A i.1 j * v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.transpose_apply, rowSubmatrix_apply]
      have hfilt :
          ∑ i ∈ T, (if hi : i ∈ S then A i j * v ⟨i, hi⟩ else 0) =
            ∑ i ∈ S.attach, A i.1 j * v i := by
        rw [← Finset.sum_subset hST (fun i _ hi ↦ by simp [hi])]
        rw [← Finset.sum_attach S (fun i ↦ if hi : i ∈ S then A i j * v ⟨i, hi⟩ else 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.2]
      rw [hsumT, hfilt, ← hsumS]
      exact hvj
    have hw0 : w = 0 := by
      have hmem : w ∈ LinearMap.ker (rowSubmatrix A T)ᵀ.toEuclideanLin := hw
      rwa [hkerT, Submodule.mem_bot] at hmem
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ T ↦ u ⟨i.1, hST i.2⟩) hw0
    simpa [w, i.2] using hi
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hrnS := LinearMap.finrank_range_add_finrank_ker (rowSubmatrix A S)ᵀ.toEuclideanLin
  have hdimS : Module.finrank ℝ (EuclideanSpace ℝ S) = S.card := by
    simp [finrank_euclideanSpace]
  rw [hkerS, finrank_bot, add_zero, hdimS] at hrnS
  exact hrnS

/-- **Full spark via determinants (Section 2)**:
`A ∈ ℝ^{N × M}` is full spark if and only if every `M`-row submatrix has unit determinant. -/
theorem isFullSpark_iff_forall_det_isUnit {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    IsFullSpark A ↔
      ∀ (T : Finset (Fin N)) (hT : T.card = M), IsUnit (rowSubmatrixFin A T hT).det := by
  rw [isFullSpark_def]
  constructor
  · intro h T hT
    rw [← rank_eq_iff_isUnit_det, rank_rowSubmatrixFin_eq]
    exact h T hT
  · intro h T hT
    rw [← rank_rowSubmatrixFin_eq A T hT, rank_eq_iff_isUnit_det]
    exact h T hT

/-- **Full spark via ranks of all row submatrices (Section 2)**:
For `M ≤ N`, `A ∈ ℝ^{N × M}` is full spark if and only if `rank(A_S) = min(|S|, M)` for every
`S ⊆ Fin N`. -/
theorem isFullSpark_iff_forall_rank {N M : ℕ} (hMN : M ≤ N) (A : Matrix (Fin N) (Fin M) ℝ) :
    IsFullSpark A ↔ ∀ S : Finset (Fin N), (rowSubmatrix A S).rank = min S.card M := by
  rw [isFullSpark_def]
  constructor
  · intro h S
    by_cases hSM : M ≤ S.card
    · rw [min_eq_right hSM]
      rcases Finset.exists_subset_card_eq hSM with ⟨T, hTS, hTcard⟩
      have hge : M ≤ (rowSubmatrix A S).rank := by
        calc
          M = (rowSubmatrix A T).rank := (h T hTcard).symm
          _ ≤ (rowSubmatrix A S).rank := rank_rowSubmatrix_mono A hTS
      have hle : (rowSubmatrix A S).rank ≤ M := by
        simpa using Matrix.rank_le_card_width (rowSubmatrix A S)
      omega
    · have hSM' : S.card ≤ M := by omega
      rw [min_eq_left hSM']
      have hcompl : M - S.card ≤ Sᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hcompl with ⟨U, hUc, hUcard⟩
      have hdisj : Disjoint S U :=
        Finset.disjoint_left.mpr fun i hiS hiU ↦ (Finset.mem_compl.mp (hUc hiU)) hiS
      have hTcard : (S ∪ U).card = M := by
        rw [Finset.card_union_of_disjoint hdisj, hUcard]
        omega
      have hTrank : (rowSubmatrix A (S ∪ U)).rank = (S ∪ U).card := by
        rw [hTcard]
        exact h (S ∪ U) hTcard
      exact rank_rowSubmatrix_eq_card_of_subset_fullRank A Finset.subset_union_left hTrank
  · intro h T hT
    simpa [hT] using h T

end FullSpark

/-! ### 2. Balan–Wang Lower and Upper Lipschitz Formula (Section 2) -/

section BalanWangFormula

private theorem abs_sub_abs_le_abs_add (a b : ℝ) : |(|a| - |b|)| ≤ |a + b| := by
  simpa [abs_neg, sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub a (-b)

private theorem norm_phaselessMap_sub_le_norm_sub {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x y : EuclideanSpace ℝ (Fin M)) :
    ‖phaselessMap A x - phaselessMap A y‖ ≤ ‖A.toEuclideanLin (x - y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, phaselessMap_apply, map_sub, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2

private theorem norm_phaselessMap_sub_le_norm_add {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (x y : EuclideanSpace ℝ (Fin M)) :
    ‖phaselessMap A x - phaselessMap A y‖ ≤ ‖A.toEuclideanLin (x + y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, phaselessMap_apply, map_add, PiLp.add_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_abs_le_abs_add _ _) 2

private theorem lipschitzQuotientSet_nonempty {N M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin N) (Fin M) ℝ) :
    {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧
        r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y}.Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨‖phaselessMap A e₀ - phaselessMap A 0‖ / quotientDist e₀ 0, e₀, 0, ?_, rfl⟩
  rw [quotientDist_zero_right, he₀]
  exact one_ne_zero

/-- **Balan–Wang upper Lipschitz formula (Section 2)**:
For `1 ≤ M`, `U_A = ‖A‖_2` (`Matrix.spectralNorm A`). -/
theorem upperLipschitz_eq_spectralNorm {N M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin N) (Fin M) ℝ) :
    upperLipschitz A = Matrix.spectralNorm A := by
  rw [upperLipschitz_def]
  have hne := lipschitzQuotientSet_nonempty hM A
  have hub : ∀ r ∈ {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y},
      r ≤ Matrix.spectralNorm A := by
    rintro r ⟨x, y, hdist, rfl⟩
    have hpos : 0 < quotientDist x y := lt_of_le_of_ne (quotientDist_nonneg x y) hdist.symm
    rw [div_le_iff₀ hpos]
    have h1 : ‖phaselessMap A x - phaselessMap A y‖ ≤ Matrix.spectralNorm A * ‖x - y‖ :=
      (norm_phaselessMap_sub_le_norm_sub A x y).trans
        (Matrix.norm_toEuclideanLin_le_spectralNorm A (x - y))
    have h2 : ‖phaselessMap A x - phaselessMap A y‖ ≤ Matrix.spectralNorm A * ‖x + y‖ :=
      (norm_phaselessMap_sub_le_norm_add A x y).trans
        (Matrix.norm_toEuclideanLin_le_spectralNorm A (x + y))
    rw [quotientDist_def, mul_min_of_nonneg _ _ (Matrix.spectralNorm_nonneg A)]
    exact le_min h1 h2
  have hbdd : BddAbove {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} :=
    ⟨Matrix.spectralNorm A, hub⟩
  refine le_antisymm (csSup_le hne hub) ?_
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := by
    simp [finrank_euclideanSpace]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) := ⟨0, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin M) := A.toEuclideanLin.rightSingularBasis idx
  have hx₀ : ‖x₀‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
  have hAx₀ : ‖A.toEuclideanLin x₀‖ = Matrix.spectralNorm A := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_def]
    simp [x₀, idx, A.toEuclideanLin.norm_apply_rightSingularBasis idx]
  have hph : ‖phaselessMap A x₀ - phaselessMap A 0‖ = ‖A.toEuclideanLin x₀‖ := by
    rw [phaselessMap_zero, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hmem : Matrix.spectralNorm A ∈ {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} := by
    refine ⟨x₀, 0, ?_, ?_⟩
    · rw [quotientDist_zero_right, hx₀]; exact one_ne_zero
    · rw [hph, hAx₀, quotientDist_zero_right, hx₀, div_one]
  exact le_csSup hbdd hmem

/-- **Balan–Wang lower Lipschitz formula (Section 2)**:
For `1 ≤ M`, `L_A = Δ_A`. -/
theorem lowerLipschitz_eq_deltaParam {N M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin N) (Fin M) ℝ) :
    lowerLipschitz A = deltaParam A := by
  classical
  rw [lowerLipschitz_def]
  have hne := lipschitzQuotientSet_nonempty hM A
  have hbdd : BddBelow {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
      quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} :=
    ⟨0, by rintro r ⟨x, y, _, rfl⟩; exact div_nonneg (norm_nonneg _) (quotientDist_nonneg x y)⟩
  refine le_antisymm ?_ ?_
  · rw [deltaParam_def, Finset.le_inf'_iff]
    intro I _
    rcases exists_unit_rayleigh_eq_minEigenvalueGram hM (rowSubmatrix A I) with ⟨u, hu, hAu⟩
    rcases exists_unit_rayleigh_eq_minEigenvalueGram hM (rowSubmatrix A Iᶜ) with ⟨v, hv, hAv⟩
    let x : EuclideanSpace ℝ (Fin M) := u + v
    let y : EuclideanSpace ℝ (Fin M) := v - u
    have hxy_sub : x - y = (2 : ℝ) • u := by
      ext j
      change (u j + v j) - (v j - u j) = 2 * u j
      ring
    have hxy_add : x + y = (2 : ℝ) • v := by
      ext j
      change (u j + v j) + (v j - u j) = 2 * v j
      ring
    have hdist : quotientDist x y = 2 := by
      rw [quotientDist_def, hxy_sub, hxy_add, norm_smul, norm_smul, hu, hv]
      norm_num
    have hsq_le : ‖phaselessMap A x - phaselessMap A y‖ ^ 2 ≤
        4 * (minEigenvalueGram (rowSubmatrix A I) + minEigenvalueGram (rowSubmatrix A Iᶜ)) := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl I]
      have hI : ∑ i ∈ I, ‖(phaselessMap A x - phaselessMap A y) i‖ ^ 2 ≤
          4 * minEigenvalueGram (rowSubmatrix A I) := by
        rw [← hAu, norm_sq_rowSubmatrix_toEuclideanLin, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [PiLp.sub_apply, phaselessMap_apply, Real.norm_eq_abs]
        have hlin : (A.toEuclideanLin x) i - (A.toEuclideanLin y) i =
            2 * (A.toEuclideanLin u) i := by
          have h := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i)
            (show A.toEuclideanLin x - A.toEuclideanLin y = (2 : ℝ) • A.toEuclideanLin u by
              rw [← map_sub, hxy_sub, map_smul])
          simpa using h
        calc
          |(|(A.toEuclideanLin x) i| - |(A.toEuclideanLin y) i|)| ^ 2
              ≤ |(A.toEuclideanLin x) i - (A.toEuclideanLin y) i| ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
          _ = ((A.toEuclideanLin x) i - (A.toEuclideanLin y) i) ^ 2 := sq_abs _
          _ = 4 * ((A.toEuclideanLin u) i) ^ 2 := by rw [hlin]; ring
      have hIc : ∑ i ∈ Iᶜ, ‖(phaselessMap A x - phaselessMap A y) i‖ ^ 2 ≤
          4 * minEigenvalueGram (rowSubmatrix A Iᶜ) := by
        rw [← hAv, norm_sq_rowSubmatrix_toEuclideanLin, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [PiLp.sub_apply, phaselessMap_apply, Real.norm_eq_abs]
        have hlin : (A.toEuclideanLin x) i + (A.toEuclideanLin y) i =
            2 * (A.toEuclideanLin v) i := by
          have h := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i)
            (show A.toEuclideanLin x + A.toEuclideanLin y = (2 : ℝ) • A.toEuclideanLin v by
              rw [← map_add, hxy_add, map_smul])
          simpa using h
        calc
          |(|(A.toEuclideanLin x) i| - |(A.toEuclideanLin y) i|)| ^ 2
              ≤ |(A.toEuclideanLin x) i + (A.toEuclideanLin y) i| ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_sub_abs_le_abs_add _ _) 2
          _ = ((A.toEuclideanLin x) i + (A.toEuclideanLin y) i) ^ 2 := sq_abs _
          _ = 4 * ((A.toEuclideanLin v) i) ^ 2 := by rw [hlin]; ring
      linarith
    have hquot : ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y ≤
        Real.sqrt (minEigenvalueGram (rowSubmatrix A I) +
          minEigenvalueGram (rowSubmatrix A Iᶜ)) := by
      rw [hdist]
      refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [div_pow, Real.sq_sqrt (add_nonneg (minEigenvalueGram_nonneg _)
        (minEigenvalueGram_nonneg _))]
      linarith
    have hmem : ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y ∈
        {r : ℝ | ∃ x y : EuclideanSpace ℝ (Fin M),
          quotientDist x y ≠ 0 ∧ r = ‖phaselessMap A x - phaselessMap A y‖ / quotientDist x y} :=
      ⟨x, y, by rw [hdist]; norm_num, rfl⟩
    exact (csInf_le hbdd hmem).trans hquot
  · refine le_csInf hne ?_
    rintro r ⟨x, y, hdist, rfl⟩
    have hpos : 0 < quotientDist x y := lt_of_le_of_ne (quotientDist_nonneg x y) hdist.symm
    let I : Finset (Fin N) := Finset.univ.filter
      (fun i ↦ 0 ≤ (A.toEuclideanLin x) i * (A.toEuclideanLin y) i)
    have hsum_eq : ‖phaselessMap A x - phaselessMap A y‖ ^ 2 =
        ‖(rowSubmatrix A I).toEuclideanLin (x - y)‖ ^ 2 +
          ‖(rowSubmatrix A Iᶜ).toEuclideanLin (x + y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl I,
        norm_sq_rowSubmatrix_toEuclideanLin, norm_sq_rowSubmatrix_toEuclideanLin]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnonneg : 0 ≤ (A.toEuclideanLin x) i * (A.toEuclideanLin y) i :=
          (Finset.mem_filter.mp hi).2
        simp only [PiLp.sub_apply, phaselessMap_apply, map_sub, Real.norm_eq_abs, sq_abs]
        have habs : |(A.toEuclideanLin x) i| * |(A.toEuclideanLin y) i| =
            (A.toEuclideanLin x) i * (A.toEuclideanLin y) i := by
          rw [← abs_mul, abs_of_nonneg hnonneg]
        nlinarith [sq_abs ((A.toEuclideanLin x) i), sq_abs ((A.toEuclideanLin y) i), habs]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hneg : (A.toEuclideanLin x) i * (A.toEuclideanLin y) i < 0 := by
          have hnot : ¬ (0 ≤ (A.toEuclideanLin x) i * (A.toEuclideanLin y) i) := by
            intro hle
            exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
          linarith
        simp only [PiLp.sub_apply, phaselessMap_apply, map_add, PiLp.add_apply, Real.norm_eq_abs,
          sq_abs]
        have habs : |(A.toEuclideanLin x) i| * |(A.toEuclideanLin y) i| =
            -((A.toEuclideanLin x) i * (A.toEuclideanLin y) i) := by
          rw [← abs_mul, abs_of_neg hneg]
        nlinarith [sq_abs ((A.toEuclideanLin x) i), sq_abs ((A.toEuclideanLin y) i), habs]
    have hdist_sub : quotientDist x y ^ 2 ≤ ‖x - y‖ ^ 2 := by
      refine pow_le_pow_left₀ (quotientDist_nonneg x y) ?_ 2
      rw [quotientDist_def]
      exact min_le_left _ _
    have hdist_add : quotientDist x y ^ 2 ≤ ‖x + y‖ ^ 2 := by
      refine pow_le_pow_left₀ (quotientDist_nonneg x y) ?_ 2
      rw [quotientDist_def]
      exact min_le_right _ _
    have hlow1 : minEigenvalueGram (rowSubmatrix A I) * quotientDist x y ^ 2 ≤
        ‖(rowSubmatrix A I).toEuclideanLin (x - y)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hdist_sub (minEigenvalueGram_nonneg _)).trans
        (minEigenvalueGram_mul_norm_sq_le _ _)
    have hlow2 : minEigenvalueGram (rowSubmatrix A Iᶜ) * quotientDist x y ^ 2 ≤
        ‖(rowSubmatrix A Iᶜ).toEuclideanLin (x + y)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hdist_add (minEigenvalueGram_nonneg _)).trans
        (minEigenvalueGram_mul_norm_sq_le _ _)
    have hdelta_le : deltaParam A ≤
        Real.sqrt (minEigenvalueGram (rowSubmatrix A I) +
          minEigenvalueGram (rowSubmatrix A Iᶜ)) := by
      rw [deltaParam_def]
      exact Finset.inf'_le _ (Finset.mem_univ I)
    have hdelta_sq : deltaParam A ^ 2 ≤
        minEigenvalueGram (rowSubmatrix A I) + minEigenvalueGram (rowSubmatrix A Iᶜ) := by
      calc
        deltaParam A ^ 2
            ≤ (Real.sqrt (minEigenvalueGram (rowSubmatrix A I) +
                minEigenvalueGram (rowSubmatrix A Iᶜ))) ^ 2 :=
              pow_le_pow_left₀ (deltaParam_nonneg A) hdelta_le 2
        _ = minEigenvalueGram (rowSubmatrix A I) + minEigenvalueGram (rowSubmatrix A Iᶜ) :=
              Real.sq_sqrt (add_nonneg (minEigenvalueGram_nonneg _) (minEigenvalueGram_nonneg _))
    rw [le_div_iff₀ hpos]
    refine (sq_le_sq₀ (mul_nonneg (deltaParam_nonneg A) hpos.le) (norm_nonneg _)).mp ?_
    rw [mul_pow, hsum_eq]
    nlinarith [sq_nonneg (quotientDist x y)]

/-- **Balan–Wang condition-number formula (Section 2)**:
For `1 ≤ M`, `β_A = ‖A‖_2 / Δ_A` (and `⊤` if `Δ_A = 0`). -/
theorem condNumber_eq_spectralNorm_div_deltaParam {N M : ℕ} (hM : 1 ≤ M)
    (A : Matrix (Fin N) (Fin M) ℝ) :
    condNumber A =
      if deltaParam A = 0 then ⊤ else ENNReal.ofReal (Matrix.spectralNorm A / deltaParam A) := by
  rw [condNumber_def, lowerLipschitz_eq_deltaParam hM, upperLipschitz_eq_spectralNorm hM]

end BalanWangFormula

/-! ### 3. Monotonicity Under Adding Rows and Critical-Threshold Reduction (Section 3) -/

section CriticalThreshold

/-- **Row-addition Gram identity (Section 3)**:
For `R ⊆ T ⊆ Fin N`, `A_Tᵀ A_T - A_Rᵀ A_R = A_{T \ R}ᵀ A_{T \ R}`. -/
theorem gram_rowSubmatrix_sub_eq {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    {R T : Finset (Fin N)} (hRT : R ⊆ T) :
    (rowSubmatrix A T)ᵀ * (rowSubmatrix A T) - (rowSubmatrix A R)ᵀ * (rowSubmatrix A R) =
      (rowSubmatrix A (T \ R))ᵀ * (rowSubmatrix A (T \ R)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, rowSubmatrix_apply]
  have hsum : ∀ S : Finset (Fin N),
      ∑ k : S, A k.1 i * A k.1 j = ∑ k ∈ S, A k i * A k j := fun S ↦ by
    exact Finset.sum_attach S (fun k ↦ A k i * A k j)
  rw [hsum T, hsum R, hsum (T \ R)]
  have hsplit := Finset.sum_sdiff hRT (f := fun k ↦ A k i * A k j)
  linarith

/-- For `R ⊆ T ⊆ Fin N`, `A_Tᵀ A_T - A_Rᵀ A_R` is positive semidefinite. -/
theorem posSemidef_gram_rowSubmatrix_sub {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    {R T : Finset (Fin N)} (hRT : R ⊆ T) :
    ((rowSubmatrix A T)ᵀ * (rowSubmatrix A T) -
      (rowSubmatrix A R)ᵀ * (rowSubmatrix A R)).PosSemidef := by
  rw [gram_rowSubmatrix_sub_eq A hRT]
  have hconj : (rowSubmatrix A (T \ R))ᴴ = (rowSubmatrix A (T \ R))ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self (rowSubmatrix A (T \ R))

/-- **Monotonicity under adding rows (Section 3)**:
If `R ⊆ T ⊆ Fin N`, then `σ_M(A_R) ≤ σ_M(A_T)`. -/
theorem sigmaMin_rowSubmatrix_mono {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    {R T : Finset (Fin N)} (hRT : R ⊆ T) :
    sigmaMin (rowSubmatrix A R) ≤ sigmaMin (rowSubmatrix A T) := by
  by_cases hM : M = 0
  · subst hM
    simp [sigmaMin_zero_cols]
  · rcases exists_unit_norm_apply_eq_sigmaMin (by omega) (rowSubmatrix A T) with ⟨x, hx, hTx⟩
    have hsq : sigmaMin (rowSubmatrix A R) ^ 2 ≤ sigmaMin (rowSubmatrix A T) ^ 2 := by
      calc
        sigmaMin (rowSubmatrix A R) ^ 2
            = minEigenvalueGram (rowSubmatrix A R) := (minEigenvalueGram_def _).symm
        _ ≤ ‖(rowSubmatrix A R).toEuclideanLin x‖ ^ 2 :=
              minEigenvalueGram_le_rayleigh (rowSubmatrix A R) hx
        _ = ∑ i ∈ R, ((A.toEuclideanLin x) i) ^ 2 :=
              norm_sq_rowSubmatrix_toEuclideanLin A R x
        _ ≤ ∑ i ∈ T, ((A.toEuclideanLin x) i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hRT (fun _ _ _ ↦ sq_nonneg _)
        _ = ‖(rowSubmatrix A T).toEuclideanLin x‖ ^ 2 :=
              (norm_sq_rowSubmatrix_toEuclideanLin A T x).symm
        _ = sigmaMin (rowSubmatrix A T) ^ 2 := by rw [hTx]
    exact (sq_le_sq₀ (sigmaMin_nonneg _) (sigmaMin_nonneg _)).mp hsq

/-- **Critical-threshold reduction (Theorem in Section 3)**:
If `1 ≤ M` and `A ∈ ℝ^{(2M - 1) × M}` is full spark, then
`ω(A) = L_A = Δ_A = min_{|T| = M} σ_min(A_T)`, and moreover `ω(A) > 0`. -/
theorem critical_threshold_reduction {M : ℕ} (hM : 1 ≤ M)
    {A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ} (hfs : IsFullSpark A)
    (hne : ((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simp; omega)) :
    omega A = lowerLipschitz A ∧
      lowerLipschitz A = deltaParam A ∧
      deltaParam A =
        ((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).inf' hne
          (fun T ↦ sigmaMin (rowSubmatrix A T)) ∧
      0 < omega A := by
  have hMN : M ≤ 2 * M - 1 := by omega
  have hrank : ∀ S : Finset (Fin (2 * M - 1)), (rowSubmatrix A S).rank = min S.card M :=
    (isFullSpark_iff_forall_rank hMN A).mp hfs
  let mMin : ℝ :=
    ((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).inf' hne
      (fun T ↦ sigmaMin (rowSubmatrix A T))
  have homega : omega A = mMin := by
    have hbad_ne : ((Finset.univ : Finset (Finset (Fin (2 * M - 1)))).filter
        (fun S ↦ (rowSubmatrix A S).rank < M)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrank]; simp; omega⟩⟩
    rw [omega_eq_inf' hM A hbad_ne]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro T hT
      have hTcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
      have hTc_card : Tᶜ.card = M - 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hTcard]
        omega
      have hTc_mem : Tᶜ ∈ (Finset.univ : Finset (Finset (Fin (2 * M - 1)))).filter
          (fun S ↦ (rowSubmatrix A S).rank < M) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hrank, hTc_card]
        omega
      have hle := Finset.inf'_le (fun S ↦ sigmaMin (rowSubmatrix A Sᶜ)) hTc_mem
      exact hle.trans_eq (by rw [compl_compl])
    · rw [Finset.le_inf'_iff]
      intro S hS
      have hSrank : (rowSubmatrix A S).rank < M := (Finset.mem_filter.mp hS).2
      rw [hrank] at hSrank
      have hSc_card : M ≤ Sᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hSc_card with ⟨T, hTsub, hTcard⟩
      have hTmem : T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
      exact (Finset.inf'_le (fun T ↦ sigmaMin (rowSubmatrix A T)) hTmem).trans
        (sigmaMin_rowSubmatrix_mono A hTsub)
  have hdelta : deltaParam A = mMin := by
    rw [deltaParam_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro T hT
      have hTcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
      have hTc_card : Tᶜ.card < M := by
        rw [Finset.card_compl, Fintype.card_fin, hTcard]
        omega
      have hzero : minEigenvalueGram (rowSubmatrix A Tᶜ) = 0 :=
        minEigenvalueGram_eq_zero_of_card_lt (rowSubmatrix A Tᶜ)
          (by rw [Fintype.card_coe]; exact hTc_card)
      have hle := Finset.inf'_le (fun I : Finset (Fin (2 * M - 1)) ↦
        Real.sqrt (minEigenvalueGram (rowSubmatrix A I) +
          minEigenvalueGram (rowSubmatrix A Iᶜ))) (Finset.mem_univ T)
      rw [hzero, add_zero, minEigenvalueGram_def, Real.sqrt_sq (sigmaMin_nonneg _)] at hle
      exact hle
    · rw [Finset.le_inf'_iff]
      intro I _
      by_cases hI : I.card < M
      · have hzero : minEigenvalueGram (rowSubmatrix A I) = 0 :=
          minEigenvalueGram_eq_zero_of_card_lt (rowSubmatrix A I)
            (by rw [Fintype.card_coe]; exact hI)
        rw [hzero, zero_add, minEigenvalueGram_def, Real.sqrt_sq (sigmaMin_nonneg _)]
        have hIc_card : M ≤ Iᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        rcases Finset.exists_subset_card_eq hIc_card with ⟨T, hTsub, hTcard⟩
        have hTmem : T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
        exact (Finset.inf'_le (fun T ↦ sigmaMin (rowSubmatrix A T)) hTmem).trans
          (sigmaMin_rowSubmatrix_mono A hTsub)
      · have hIge : M ≤ I.card := by omega
        have hIc_lt : Iᶜ.card < M := by
          rw [Finset.card_compl, Fintype.card_fin]
          omega
        have hzero : minEigenvalueGram (rowSubmatrix A Iᶜ) = 0 :=
          minEigenvalueGram_eq_zero_of_card_lt (rowSubmatrix A Iᶜ)
            (by rw [Fintype.card_coe]; exact hIc_lt)
        rw [hzero, add_zero, minEigenvalueGram_def, Real.sqrt_sq (sigmaMin_nonneg _)]
        rcases Finset.exists_subset_card_eq hIge with ⟨T, hTsub, hTcard⟩
        have hTmem : T ∈ (Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
        exact (Finset.inf'_le (fun T ↦ sigmaMin (rowSubmatrix A T)) hTmem).trans
          (sigmaMin_rowSubmatrix_mono A hTsub)
  have hpos : 0 < omega A := by
    rw [homega]
    change 0 < ((Finset.univ : Finset (Fin (2 * M - 1))).powersetCard M).inf' hne
      (fun T ↦ sigmaMin (rowSubmatrix A T))
    rw [Finset.lt_inf'_iff]
    intro T hT
    have hTcard : T.card = M := (Finset.mem_powersetCard.mp hT).2
    exact (sigmaMin_pos_iff hM (rowSubmatrix A T)).mpr ((isFullSpark_def A).mp hfs T hTcard)
  have hL : lowerLipschitz A = deltaParam A := lowerLipschitz_eq_deltaParam hM A
  exact ⟨by rw [homega, hL, hdelta], hL, hdelta, hpos⟩

/-- **Critical-threshold condition-number identity (Section 3)**:
If `1 ≤ M` and `A ∈ ℝ^{(2M - 1) × M}` is full spark, then `β_A = ‖A‖_2 / ω(A)`. -/
theorem condNumber_eq_spectralNorm_div_omega {M : ℕ} (hM : 1 ≤ M)
    {A : Matrix (Fin (2 * M - 1)) (Fin M) ℝ} (hfs : IsFullSpark A) :
    condNumber A = ENNReal.ofReal (Matrix.spectralNorm A / omega A) := by
  have hred := critical_threshold_reduction hM hfs
  rw [condNumber_eq_spectralNorm_div_deltaParam hM, ← hred.2.1, ← hred.1,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hred.2.2.2.ne' h))]

end CriticalThreshold

/-! ### 4. Almost-Sure Full Spark for Standard Gaussian Matrices (Section 3) -/

section AlmostSureFullSpark

private theorem det_rowSubmatrixFin_ae_ne_zero {N M : ℕ} (T : Finset (Fin N)) (hT : T.card = M) :
    ∀ᵐ A ∂(stdGaussianMatrix N M), (rowSubmatrixFin A T hT).det ≠ 0 := by
  let P : MvPolynomial (Fin N × Fin M) ℝ :=
    Matrix.det (Matrix.of fun (i j : Fin M) ↦ MvPolynomial.X ((T.orderEmbOfFin hT i), j))
  have heval : ∀ A : Matrix (Fin N) (Fin M) ℝ,
      MvPolynomial.eval (fun p : Fin N × Fin M ↦ A p.1 p.2) P =
        (rowSubmatrixFin A T hT).det := by
    intro A
    have hmap := RingHom.map_det (MvPolynomial.eval (fun p : Fin N × Fin M ↦ A p.1 p.2))
      (Matrix.of fun (i j : Fin M) ↦ MvPolynomial.X ((T.orderEmbOfFin hT i), j))
    rw [hmap]
    congr 1
    ext i j
    simp [rowSubmatrixFin_apply]
  have hP_ne : P ≠ 0 := by
    intro hP0
    let A₀ : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦
      if i = T.orderEmbOfFin hT j then 1 else 0
    have hsub : rowSubmatrixFin A₀ T hT = 1 := by
      ext i j
      simp only [rowSubmatrixFin_apply, A₀, Matrix.of_apply, Matrix.one_apply,
        (T.orderEmbOfFin hT).injective.eq_iff]
    have h1 : MvPolynomial.eval (fun p : Fin N × Fin M ↦ A₀ p.1 p.2) P = 1 := by
      rw [heval A₀, hsub, Matrix.det_one]
    rw [hP0, map_zero] at h1
    exact zero_ne_one h1
  have : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton x)]
      exact setLIntegral_measure_zero _ _ (measure_singleton x)⟩
  have hzero_pi : (Measure.pi fun _ : Fin N × Fin M ↦ gaussianReal 0 1)
      {x | MvPolynomial.eval x P = 0} = 0 :=
    MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) P hP_ne
  have hmp := measurePreserving_entry_stdGaussianMatrix N M
  have hmeas : MeasurableSet {x : Fin N × Fin M → ℝ | MvPolynomial.eval x P = 0} :=
    MvPolynomial.measurableSet_setOfPred_eval_eq_zero P
  have hzero : (stdGaussianMatrix N M) {A | (rowSubmatrixFin A T hT).det = 0} = 0 := by
    have hpre : {A : Matrix (Fin N) (Fin M) ℝ | (rowSubmatrixFin A T hT).det = 0} =
        (fun A : Matrix (Fin N) (Fin M) ℝ ↦ fun p : Fin N × Fin M ↦ A p.1 p.2) ⁻¹'
          {x | MvPolynomial.eval x P = 0} := by
      ext A
      simp [heval A]
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, hzero_pi]
  rw [ae_iff]
  simpa using hzero

/-- **Almost-sure full spark (Section 3)**:
For `M ≤ N`, a standard Gaussian matrix `A ∈ ℝ^{N × M}` is almost surely full spark. -/
theorem ae_isFullSpark_stdGaussianMatrix {N M : ℕ} (_hMN : M ≤ N) :
    ∀ᵐ A ∂(stdGaussianMatrix N M), IsFullSpark A := by
  have hall : ∀ᵐ A ∂(stdGaussianMatrix N M),
      ∀ (T : Finset (Fin N)) (hT : T.card = M), (rowSubmatrixFin A T hT).det ≠ 0 :=
    ae_all_iff.mpr fun T ↦ ae_all_iff.mpr fun hT ↦ det_rowSubmatrixFin_ae_ne_zero T hT
  filter_upwards [hall] with A hA
  rw [isFullSpark_iff_forall_det_isUnit]
  intro T hT
  exact isUnit_iff_ne_zero.mpr (hA T hT)

end AlmostSureFullSpark

/-! ### 5. Non-Degenerate Full-Spark Witness -/

section Witness

/-- Concrete `3 × 2` full-spark matrix `[[1, 0], [0, 1], [1, 1]]` at the critical threshold
`N = 2M - 1 = 3` (`M = 2`). -/
def fullSparkWitness : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 1, 1]

/-- Definitional expansion of `fullSparkWitness`. -/
theorem fullSparkWitness_def :
    fullSparkWitness = !![(1 : ℝ), 0; 0, 1; 1, 1] := by rfl

private theorem orderEmbOfFin_pair {N : ℕ} {a b : Fin N} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin N)).card = 2) :
    ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 = b := by
  have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin N)) hcard 0
  have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin N)) hcard 1
  have hlt : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 <
      ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 :=
    (({a, b} : Finset (Fin N)).orderEmbOfFin hcard).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · rw [h0, h1] at hlt; exact False.elim (lt_irrefl a hlt)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact False.elim (not_lt.mpr hab.le hlt)
  · rw [h0, h1] at hlt; exact False.elim (lt_irrefl b hlt)

/-- `fullSparkWitness` is full spark. -/
theorem isFullSpark_fullSparkWitness : IsFullSpark fullSparkWitness := by
  rw [isFullSpark_iff_forall_det_isUnit]
  intro T hT
  have hcases : T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} := by
    revert hT
    fin_cases T <;> decide
  rcases hcases with rfl | rfl | rfl
  · rcases orderEmbOfFin_pair (a := (0 : Fin 3)) (b := 1) (by decide) hT with ⟨h0, h1⟩
    have hdet : (rowSubmatrixFin fullSparkWitness ({0, 1} : Finset (Fin 3)) hT).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [rowSubmatrixFin_apply, fullSparkWitness_def, h0, h1]
    rw [hdet]
    exact isUnit_one
  · rcases orderEmbOfFin_pair (a := (0 : Fin 3)) (b := 2) (by decide) hT with ⟨h0, h1⟩
    have hdet : (rowSubmatrixFin fullSparkWitness ({0, 2} : Finset (Fin 3)) hT).det = 1 := by
      rw [Matrix.det_fin_two]
      simp [rowSubmatrixFin_apply, fullSparkWitness_def, h0, h1]
    rw [hdet]
    exact isUnit_one
  · rcases orderEmbOfFin_pair (a := (1 : Fin 3)) (b := 2) (by decide) hT with ⟨h0, h1⟩
    have hdet : (rowSubmatrixFin fullSparkWitness ({1, 2} : Finset (Fin 3)) hT).det = -1 := by
      rw [Matrix.det_fin_two]
      simp [rowSubmatrixFin_apply, fullSparkWitness_def, h0, h1]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The critical-threshold reduction applies non-trivially to `fullSparkWitness` with strictly
positive `omega fullSparkWitness`. -/
theorem fullSparkWitness_critical_threshold :
    omega fullSparkWitness = lowerLipschitz fullSparkWitness ∧
      lowerLipschitz fullSparkWitness = deltaParam fullSparkWitness ∧
      0 < omega fullSparkWitness ∧
      condNumber fullSparkWitness =
        ENNReal.ofReal (Matrix.spectralNorm fullSparkWitness / omega fullSparkWitness) := by
  have hred := critical_threshold_reduction (M := 2) (by omega) isFullSpark_fullSparkWitness
  exact ⟨hred.1, hred.2.1, hred.2.2.2,
    condNumber_eq_spectralNorm_div_omega (M := 2) (by omega) isFullSpark_fullSparkWitness⟩

end Witness

end Papers.arxiv_2609_28198
