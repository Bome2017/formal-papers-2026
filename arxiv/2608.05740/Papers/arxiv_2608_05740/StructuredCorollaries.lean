module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.MachineLearning.OnlineLearning.FTRL
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_05740.OGDRegret
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Structured Measurement Corollaries (Low-Rank and Sparse Effects) and Quantum RFTL

Formalizes Corollaries 1 and 2 (Section 2, lines 165–179) of Bansal and Liu,
*Online learning of quantum states under structure* (`arXiv:2608.05740`), including a full,
unconditional proof under standard Lean axioms of the general `O(L √(n T))` regret bound of
Aaronson, Chen, Hazan, Kale, and Nayak (2018) via von Neumann entropy Regularized
Follow-the-Leader (RFTL), derived from `CslibFrontier`'s quantum Pinsker inequality and FTRL
framework.

## Main definitions

* `Papers.arxiv_2608_05740.IsEntrySparse`: a matrix has at most `κ` nonzero entries.
* `Papers.arxiv_2608_05740.IsDiagSparse`: a matrix has at most `κ` nonzero diagonal entries.
* `Papers.arxiv_2608_05740.negEntropy`: negative von Neumann entropy in nats,
  `Re (tr (ρ log ρ))`.

## Main results

* `Papers.arxiv_2608_05740.frobenius_norm_le_sqrt_rank`: for any effect `0 ≼ E ≼ 1`,
  `‖E‖_F ≤ √(rank E)`.
* `Papers.arxiv_2608_05740.frobenius_norm_le_sqrt_of_isEntrySparse` and
  `Papers.arxiv_2608_05740.frobenius_norm_le_sqrt_of_isDiagSparse`: for any `κ`-sparse effect
  `0 ≼ E ≼ 1`, `‖E‖_F ≤ √κ`.
* `Papers.arxiv_2608_05740.negEntropy_strongConvex_traceNorm`: `negEntropy` is `1`-strongly
  convex on `D(X)` with respect to the trace norm (via
  `traceNorm_sub_sq_div_two_le_relativeEntropy`).
* `Papers.arxiv_2608_05740.exists_quantumRFTL_regret_le`: unconditional `O(L √(n T))` regret
  bound for von Neumann RFTL on `n`-qubit states (specifically `≤ √2 L √(n T)`).
* `Papers.arxiv_2608_05740.corollary_low_rank_regret` (Corollary 1): for rank-`≤ r` effects on
  `n`-qubit states, regret `≤ √2 L √(min r n · T)` (and `≤ 2 L √(min r n · T)`).
* `Papers.arxiv_2608_05740.corollary_sparse_regret` (Corollary 2): for `κ`-sparse effects on
  `n`-qubit states, regret `≤ √2 L √(min κ n · T)` (and `≤ 2 L √(min κ n · T)`), with companion
  `corollary_diag_sparse_regret` for diagonal-support sparsity.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib Cslib.Quantum Cslib.MachineLearning.OnlineLearning.OCO
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

section RankAndSparsityBounds

variable {ι : Type*}

/-- For a positive semidefinite matrix `E`, any vanishing diagonal entry forces its entire row
to vanish. -/
theorem eq_zero_of_posSemidef_diag_eq_zero [Finite ι] {E : Matrix ι ι ℂ} (hE : E.PosSemidef)
    {i : ι} (hii : E i i = 0) (j : ι) : E i j = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hdot : star (Pi.single i 1 : ι → ℂ) ⬝ᵥ (E *ᵥ Pi.single i 1) = 0 := by
    simp [hii]
  have hmul : E *ᵥ Pi.single i 1 = 0 := hE.dotProduct_mulVec_zero_iff.mp hdot
  have hji : E j i = 0 := by
    have := congrFun hmul j
    simpa [Matrix.mulVec_single] using this
  have hsym := congrFun (congrFun hE.isHermitian.eq i) j
  simp only [Matrix.conjTranspose_apply] at hsym
  rw [← hsym, hji, star_zero]

variable [Fintype ι]

/-- A matrix `E` is entrywise `κ`-sparse if it has at most `κ` nonzero entries. -/
def IsEntrySparse (E : Matrix ι ι ℂ) (κ : ℕ) : Prop :=
  (@Finset.filter (ι × ι) (fun p ↦ E p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ).card ≤ κ

/-- A matrix `E` is diagonally `κ`-sparse (basis support size `≤ κ`) if it has at most `κ`
nonzero diagonal entries. -/
def IsDiagSparse (E : Matrix ι ι ℂ) (κ : ℕ) : Prop :=
  (@Finset.filter ι (fun i ↦ E i i ≠ 0) (Classical.decPred _) Finset.univ).card ≤ κ

/-- Characterization of `IsEntrySparse` for any `Decidable` instance on entry equality. -/
theorem isEntrySparse_iff {E : Matrix ι ι ℂ} {κ : ℕ}
    [DecidablePred fun p : ι × ι ↦ E p.1 p.2 ≠ 0] :
    IsEntrySparse E κ ↔ (Finset.univ.filter fun p : ι × ι ↦ E p.1 p.2 ≠ 0).card ≤ κ := by
  unfold IsEntrySparse
  convert Iff.rfl

/-- Every entrywise `κ`-sparse matrix is diagonally `κ`-sparse. -/
theorem IsEntrySparse.isDiagSparse {E : Matrix ι ι ℂ} {κ : ℕ} (h : IsEntrySparse E κ) :
    IsDiagSparse E κ := by
  classical
  have h' : (Finset.univ.filter fun p : ι × ι ↦ E p.1 p.2 ≠ 0).card ≤ κ :=
    isEntrySparse_iff.mp h
  have hinj : Function.Injective (fun i : ι ↦ (i, i)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hsub : (Finset.univ.filter fun i : ι ↦ E i i ≠ 0).image (fun i ↦ (i, i)) ⊆
      Finset.univ.filter fun p : ι × ι ↦ E p.1 p.2 ≠ 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hle : (Finset.univ.filter fun i : ι ↦ E i i ≠ 0).card ≤ κ := calc
    (Finset.univ.filter fun i : ι ↦ E i i ≠ 0).card
      = ((Finset.univ.filter fun i : ι ↦ E i i ≠ 0).image (fun i ↦ (i, i))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun p : ι × ι ↦ E p.1 p.2 ≠ 0).card := Finset.card_le_card hsub
    _ ≤ κ := h'
  unfold IsDiagSparse
  convert hle

/-- For a positive semidefinite matrix `E`, `rank E ≤ #{i | E i i ≠ 0}`. -/
theorem rank_le_card_diag_ne_zero {E : Matrix ι ι ℂ} (hE : E.PosSemidef) :
    E.rank ≤ (@Finset.filter ι (fun i ↦ E i i ≠ 0) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ E i i ≠ 0
  have hspan : Submodule.span ℂ (Set.range E.row) ≤ Submodule.span ℂ (E.row '' (S : Set ι)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : E i i = 0
    · have hrow : E.row i = 0 := by
        ext j
        exact eq_zero_of_posSemidef_diag_eq_zero hE hi j
      rw [hrow]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hi⟩), rfl⟩
  have hcoe : (E.row '' (S : Set ι)) = ((S.image E.row : Finset (ι → ℂ)) : Set (ι → ℂ)) := by
    rw [Finset.coe_image]
  have hle : Module.finrank ℂ (Submodule.span ℂ (Set.range E.row)) ≤ S.card := calc
    Module.finrank ℂ (Submodule.span ℂ (Set.range E.row))
      ≤ Module.finrank ℂ (Submodule.span ℂ (E.row '' (S : Set ι))) := Submodule.finrank_mono hspan
    _ = Module.finrank ℂ (Submodule.span ℂ ((S.image E.row : Finset (ι → ℂ)) : Set (ι → ℂ))) := by
        rw [hcoe]
    _ ≤ (S.image E.row).card := by
        simpa using finrank_span_le_card ((S.image E.row : Finset (ι → ℂ)) : Set (ι → ℂ))
    _ ≤ S.card := Finset.card_image_le
  convert hle

/-- A positive semidefinite diagonally `κ`-sparse matrix has rank at most `κ`. -/
theorem IsDiagSparse.rank_le {E : Matrix ι ι ℂ} {κ : ℕ} (hE : E.PosSemidef)
    (hsp : IsDiagSparse E κ) : E.rank ≤ κ :=
  (rank_le_card_diag_ne_zero hE).trans hsp

variable [DecidableEq ι]

/-- An effect `0 ≼ E ≼ 1` has all eigenvalues in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_of_isEffect {E : Matrix ι ι ℂ} (hE : IsEffect E) (i : ι) :
    hE.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hE.posSemidef.eigenvalues_nonneg i, ?_⟩
  let v : EuclideanSpace ℂ ι := hE.isHermitian.eigenvectorBasis i
  have hvnorm : ‖v‖ = 1 := hE.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hstar_v : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [EuclideanSpace.star_dotProduct_self_eq_norm_sq, hvnorm, Complex.ofReal_one, one_pow]
  have hEv : E *ᵥ v.ofLp = (hE.isHermitian.eigenvalues i : ℂ) • v.ofLp := by
    simpa [v] using hE.isHermitian.mulVec_eigenvectorBasis i
  have hnn := hE.one_sub_posSemidef.dotProduct_mulVec_nonneg v.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hstar_v, hEv, dotProduct_smul,
    hstar_v, smul_eq_mul, mul_one] at hnn
  have hre := (Complex.nonneg_iff.mp hnn).1
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith

/-- For any measurement effect `0 ≼ E ≼ 1`, `‖E‖_F^2 ≤ rank E`. -/
theorem frobenius_norm_sq_le_rank {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    ‖E‖ ^ 2 ≤ (E.rank : ℝ) := by
  have hH := hE.isHermitian
  have hnorm : ‖E‖ ^ 2 = ∑ i : ι, hH.eigenvalues i ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_mul_self hH]
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hspec : E = U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have htr : (E * E).trace = ∑ i : ι, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      have hmul : (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) *
          (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) =
          U * (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hrank : E.rank = (Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ≠ 0).card := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [hnorm, hrank, ← Finset.sum_filter_ne_zero (f := fun i : ι ↦ hH.eigenvalues i ^ 2)]
  have hfilt : (Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ^ 2 ≠ 0) =
      (Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ≠ 0) := by
    ext i
    simp
  rw [hfilt]
  calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ hH.eigenvalues i ≠ 0), hH.eigenvalues i ^ 2
      ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ hH.eigenvalues i ≠ 0), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmem := eigenvalues_mem_Icc_of_isEffect hE i
        nlinarith [hmem.1, hmem.2]
    _ = ((Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ≠ 0).card : ℝ) := by simp

/-- For any measurement effect `0 ≼ E ≼ 1`, `‖E‖_F ≤ √(rank E)`. -/
theorem frobenius_norm_le_sqrt_rank {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    ‖E‖ ≤ Real.sqrt (E.rank : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg E)]
  exact Real.sqrt_le_sqrt (frobenius_norm_sq_le_rank hE)

/-- For any measurement effect `0 ≼ E ≼ 1` with `rank E ≤ r`, `‖E‖_F ≤ √r`. -/
theorem frobenius_norm_le_sqrt_of_rank_le {E : Matrix ι ι ℂ} {r : ℕ}
    (hE : IsEffect E) (hr : E.rank ≤ r) :
    ‖E‖ ≤ Real.sqrt (r : ℝ) :=
  (frobenius_norm_le_sqrt_rank hE).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr))

/-- For any diagonally `κ`-sparse measurement effect `0 ≼ E ≼ 1`, `‖E‖_F ≤ √κ`. -/
theorem frobenius_norm_le_sqrt_of_isDiagSparse {E : Matrix ι ι ℂ} {κ : ℕ}
    (hE : IsEffect E) (hκ : IsDiagSparse E κ) :
    ‖E‖ ≤ Real.sqrt (κ : ℝ) :=
  frobenius_norm_le_sqrt_of_rank_le hE ((rank_le_card_diag_ne_zero hE.posSemidef).trans hκ)

/-- For any entrywise `κ`-sparse measurement effect `0 ≼ E ≼ 1`, `‖E‖_F ≤ √κ`. -/
theorem frobenius_norm_le_sqrt_of_isEntrySparse {E : Matrix ι ι ℂ} {κ : ℕ}
    (hE : IsEffect E) (hκ : IsEntrySparse E κ) :
    ‖E‖ ≤ Real.sqrt (κ : ℝ) :=
  frobenius_norm_le_sqrt_of_isDiagSparse hE hκ.isDiagSparse

end RankAndSparsityBounds

section QuantumRFTL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative von Neumann entropy in nats: `R(ρ) = Re (tr (ρ log ρ)) = -log 2 · S(ρ)`. -/
noncomputable def negEntropy (ρ : Matrix ι ι ℂ) : ℝ :=
  (ρ * cfc Real.log ρ).trace.re

/-- `negEntropy ρ` equals `-Real.log 2 * vonNeumannEntropy ρ`. -/
theorem negEntropy_eq_neg_log_two_mul_vonNeumannEntropy (ρ : Matrix ι ι ℂ) :
    negEntropy ρ = -(Real.log 2 * vonNeumannEntropy ρ) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [negEntropy, vonNeumannEntropy]
  field_simp [hlog2]

/-- On `D(X)`, negative von Neumann entropy lies in `[-log |ι|, 0]`. -/
theorem negEntropy_mem_Icc {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    -Real.log (Fintype.card ι : ℝ) ≤ negEntropy ρ ∧ negEntropy ρ ≤ 0 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [negEntropy_eq_neg_log_two_mul_vonNeumannEntropy]
  have hnn : 0 ≤ vonNeumannEntropy ρ := vonNeumannEntropy_nonneg hρ
  have hle : vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card ι) := vonNeumannEntropy_le_logb_card hρ
  have hmul : Real.log 2 * vonNeumannEntropy ρ ≤ Real.log (Fintype.card ι : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hle hlog2.le
    rw [Real.logb, mul_div_cancel₀ _ hlog2.ne'] at h
    exact h
  exact ⟨by linarith, by nlinarith⟩

/-- For any two density matrices `ρ, σ ∈ D(X)`, `negEntropy ρ - negEntropy σ ≤ log |ι|`. -/
theorem negEntropy_sub_le_log_card {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    negEntropy ρ - negEntropy σ ≤ Real.log (Fintype.card ι : ℝ) := by
  linarith [(negEntropy_mem_Icc hρ).2, (negEntropy_mem_Icc hσ).1]

/-- For a Hermitian matrix `ρ`, `ρ * cfc Real.log ρ = cfc (fun x ↦ x * Real.log x) ρ`. -/
private theorem mul_cfc_log_eq_cfc_mul_log {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ρ * cfc Real.log ρ = cfc (fun x : ℝ ↦ x * Real.log x) ρ := by
  rw [hρ.cfc_eq Real.log, hρ.cfc_eq (fun x : ℝ ↦ x * Real.log x)]
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  let D1 : Matrix ι ι ℂ := diagonal fun i ↦ (hρ.eigenvalues i : ℂ)
  let D2 : Matrix ι ι ℂ := diagonal fun i ↦ (Real.log (hρ.eigenvalues i) : ℂ)
  let D3 : Matrix ι ι ℂ := diagonal fun i ↦ ((hρ.eigenvalues i * Real.log (hρ.eigenvalues i) :
    ℝ) : ℂ)
  have hspec : ρ = U * D1 * Uᴴ := hρ.spectral_theorem
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change ρ * (U * D2 * Uᴴ) = U * D3 * Uᴴ
  rw [hspec]
  have hmul : (U * D1 * Uᴴ) * (U * D2 * Uᴴ) = U * (D1 * D2) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  rw [hmul, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [D3, hij]

/-- Negative von Neumann entropy is continuous on `D(X)`. -/
theorem continuousOn_negEntropy : ContinuousOn (negEntropy (ι := ι)) (densityMatrixSet ι) := by
  have hcfc : ContinuousOn (fun ρ : Matrix ι ι ℂ ↦ cfc (fun x : ℝ ↦ x * Real.log x) ρ)
      (densityMatrixSet ι) := by
    open scoped Matrix.Norms.L2Operator in
    refine ContinuousOn.cfc' (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
      (fun x : ℝ ↦ x * Real.log x) continuousOn_id (fun ρ hρ ↦ ?_)
      (fun ρ hρ ↦ hρ.posSemidef.isHermitian.isSelfAdjoint)
      Real.continuous_mul_log.continuousOn
    have hH := hρ.posSemidef.isHermitian
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    have hnn := hρ.posSemidef.eigenvalues_nonneg i
    have hsum : ∑ j : ι, hH.eigenvalues j = 1 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [hρ.trace_eq_one] at ht
      change (1 : ℂ) = ∑ j, (hH.eigenvalues j : ℂ) at ht
      exact_mod_cast ht.symm
    have hle1 : hH.eigenvalues i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j ↦ hH.eigenvalues j)
        (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact ⟨hnn, hle1⟩
  have htr : Continuous fun A : Matrix ι ι ℂ ↦ A.trace.re := by
    have ht : Continuous fun A : Matrix ι ι ℂ ↦ A.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      fun_prop
    exact Complex.continuous_re.comp ht
  have hcomp : ContinuousOn (fun ρ : Matrix ι ι ℂ ↦ (cfc (fun x : ℝ ↦ x * Real.log x) ρ).trace.re)
      (densityMatrixSet ι) :=
    htr.comp_continuousOn hcfc
  refine hcomp.congr fun ρ hρ ↦ ?_
  rw [negEntropy, mul_cfc_log_eq_cfc_mul_log hρ.posSemidef.isHermitian]

/-- **Trace-norm `1`-strong convexity of negative von Neumann entropy** on `D(X)`:
`R(a • ρ + b • σ) ≤ a R(ρ) + b R(σ) - (a b / 2) ‖ρ - σ‖_1^2`, derived from `CslibFrontier`'s
quantum Pinsker inequality (`traceNorm_sub_sq_div_two_le_relativeEntropy`). -/
theorem negEntropy_strongConvex_traceNorm {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    negEntropy (a • ρ + b • σ) ≤
      a * negEntropy ρ + b * negEntropy σ - (a * b / 2) * (ρ - σ).traceNorm ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set m : Matrix ι ι ℂ := a • ρ + b • σ
  have hm : IsDensityMatrix m := convex_densityMatrixSet hρ hσ ha hb hab
  have hsupp_ρ : SupportLE ρ m := by
    have hle : a • ρ ≤ m := by
      rw [Matrix.le_iff]
      have hdiff : m - a • ρ = b • σ := by simp [m]
      rw [hdiff]
      exact posSemidef_real_smul hb hσ.posSemidef
    have hs := SupportLE.of_le (posSemidef_real_smul ha hρ.posSemidef) hle
    intro v hv
    have h0 := hs v hv
    rw [Matrix.smul_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left hapos.ne'
  have hsupp_σ : SupportLE σ m := by
    have hle : b • σ ≤ m := by
      rw [Matrix.le_iff]
      have hdiff : m - b • σ = a • ρ := by simp [m]
      rw [hdiff]
      exact posSemidef_real_smul ha hρ.posSemidef
    have hs := SupportLE.of_le (posSemidef_real_smul hb hσ.posSemidef) hle
    intro v hv
    have h0 := hs v hv
    rw [Matrix.smul_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left hbpos.ne'
  have hpin_ρ : (ρ - m).traceNorm ^ 2 / 2 ≤ relativeEntropyReal ρ m := by
    have h := traceNorm_sub_sq_div_two_le_relativeEntropy hρ hm
    rw [relativeEntropy_of_supportLE hsupp_ρ, WithTop.coe_le_coe] at h
    exact h
  have hpin_σ : (σ - m).traceNorm ^ 2 / 2 ≤ relativeEntropyReal σ m := by
    have h := traceNorm_sub_sq_div_two_le_relativeEntropy hσ hm
    rw [relativeEntropy_of_supportLE hsupp_σ, WithTop.coe_le_coe] at h
    exact h
  have hid : a * relativeEntropyReal ρ m + b * relativeEntropyReal σ m =
      a * negEntropy ρ + b * negEntropy σ - negEntropy m := by
    simp only [relativeEntropyReal, negEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hlin : a * (ρ * cfc Real.log m).trace.re + b * (σ * cfc Real.log m).trace.re =
        (m * cfc Real.log m).trace.re := by
      simp only [m, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    linarith
  have hdiff_ρ : ρ - m = (b : ℂ) • (ρ - σ) := by
    ext i j
    have ha_eq : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (show a = 1 - b by linarith)
    simp only [m, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, ha_eq]
    ring
  have hdiff_σ : σ - m = (-(a : ℂ)) • (ρ - σ) := by
    ext i j
    have hb_eq : (b : ℂ) = 1 - (a : ℂ) := by exact_mod_cast (show b = 1 - a by linarith)
    simp only [m, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, hb_eq]
    ring
  have htn_ρ : (ρ - m).traceNorm = b * (ρ - σ).traceNorm := by
    rw [hdiff_ρ, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
  have htn_σ : (σ - m).traceNorm = a * (ρ - σ).traceNorm := by
    rw [hdiff_σ, Matrix.traceNorm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha]
  rw [htn_ρ] at hpin_ρ
  rw [htn_σ] at hpin_σ
  have hcomb : a * ((b * (ρ - σ).traceNorm) ^ 2 / 2) + b * ((a * (ρ - σ).traceNorm) ^ 2 / 2) ≤
      a * relativeEntropyReal ρ m + b * relativeEntropyReal σ m :=
    add_le_add (mul_le_mul_of_nonneg_left hpin_ρ ha) (mul_le_mul_of_nonneg_left hpin_σ hb)
  have halg : a * ((b * (ρ - σ).traceNorm) ^ 2 / 2) + b * ((a * (ρ - σ).traceNorm) ^ 2 / 2) =
      (a * b / 2) * (ρ - σ).traceNorm ^ 2 := by
    have : a + b = 1 := hab
    linear_combination (a * b * (ρ - σ).traceNorm ^ 2 / 2) * this
  linarith

/-- For any measurement effect `0 ≼ E ≼ 1` and density matrices `ρ, σ ∈ D(X)`,
`|Re(tr(E ρ)) - Re(tr(E σ))| ≤ (1 / 2) ‖ρ - σ‖_1`. -/
theorem abs_re_trace_effect_sub_le_half_traceNorm {E ρ σ : Matrix ι ι ℂ}
    (hE : IsEffect E) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |(E * ρ).trace.re - (E * σ).trace.re| ≤ (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  let M : POVM Bool ι :=
    { effect := fun b ↦ bif b then 1 - E else E
      posSemidef := fun b ↦ by
        cases b with
        | false => exact hE.posSemidef
        | true => exact hE.one_sub_posSemidef
      sum_effect := by
        rw [Fintype.sum_bool]
        simp }
  have h := POVM.abs_sum_densityProb_sub_le_traceDistance M {false} hρ hσ
  simp only [Finset.sum_singleton, POVM.densityProb, M, Bool.cond_false, traceDistance] at h
  linarith

/-- Quadratic growth at a minimizer of a `μ`-strongly convex function with respect to `traceNorm`
on `D(X)`. -/
private theorem traceNorm_quadratic_growth {F : Matrix ι ι ℂ → ℝ} {μ : ℝ}
    (hF : ∀ ρ ∈ densityMatrixSet ι, ∀ σ ∈ densityMatrixSet ι,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (a • ρ + b • σ) ≤ a * F ρ + b * F σ - (a * b) * (μ / 2 * (ρ - σ).traceNorm ^ 2))
    {x : Matrix ι ι ℂ} (hx : x ∈ densityMatrixSet ι) (hmin : IsMinOn F (densityMatrixSet ι) x)
    {y : Matrix ι ι ℂ} (hy : y ∈ densityMatrixSet ι) :
    F x + μ / 2 * (y - x).traceNorm ^ 2 ≤ F y := by
  set c := μ / 2 * (y - x).traceNorm ^ 2 with hc
  set g := F y - F x with hg
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a * (1 - a) * c ≤ a * g := by
    intro a ha0 ha1
    have hconv := hF y hy x hx a (1 - a) ha0 (sub_nonneg.mpr ha1) (by ring)
    have hle : F x ≤ F (a • y + (1 - a) • x) :=
      hmin (convex_densityMatrixSet hy hx ha0 (sub_nonneg.mpr ha1) (by ring))
    rw [hc]
    nlinarith
  have hg0 : 0 ≤ g := sub_nonneg.mpr (hmin hy)
  by_contra hlt
  have hcg : 0 < c - g := by linarith
  have hc0 : 0 < c := by linarith
  have h := key ((c - g) / (2 * c)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hid : ((c - g) / (2 * c)) * (1 - (c - g) / (2 * c)) * c - ((c - g) / (2 * c)) * g =
      (c - g) ^ 2 / (4 * c) := by
    field_simp [hc0.ne']
    ring
  linarith [show 0 < (c - g) ^ 2 / (4 * c) by positivity]

/-- Stability bound for a trace-norm `μ`-strongly convex minimizer under a one-sided trace-norm
Lipschitz perturbation. -/
private theorem traceNorm_ftrl_stability {F ℓ : Matrix ι ι ℂ → ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hF : ∀ ρ ∈ densityMatrixSet ι, ∀ σ ∈ densityMatrixSet ι,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (a • ρ + b • σ) ≤ a * F ρ + b * F σ - (a * b) * (μ / 2 * (ρ - σ).traceNorm ^ 2))
    {x : Matrix ι ι ℂ} (hx : x ∈ densityMatrixSet ι) (hmin : IsMinOn F (densityMatrixSet ι) x)
    {y : Matrix ι ι ℂ} (hy : y ∈ densityMatrixSet ι)
    (hℓ : ℓ x - ℓ y ≤ L * (x - y).traceNorm) :
    F x + ℓ x - (F y + ℓ y) ≤ L ^ 2 / (2 * μ) := by
  have hq := traceNorm_quadratic_growth hF hx hmin hy
  have hrev : (y - x).traceNorm = (x - y).traceNorm := by
    rw [← neg_sub x y, Matrix.traceNorm_neg]
  rw [hrev] at hq
  set d := (x - y).traceNorm
  have hsq : L * d - μ / 2 * d ^ 2 ≤ L ^ 2 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (μ * d - L)]
  linarith

/-- Existence of a minimizer of the linearized quantum von Neumann RFTL objective on `D(X)`. -/
private theorem exists_isMinOn_rftlObj [Nonempty ι] (η : ℝ) (t : ℕ)
    (E_hist : Fin t → Matrix ι ι ℂ) (g_hist : Fin t → ℝ) :
    ∃ ρ ∈ densityMatrixSet ι,
      IsMinOn (fun X ↦ negEntropy X / η + ∑ s : Fin t, g_hist s * (E_hist s * X).trace.re)
        (densityMatrixSet ι) ρ := by
  have hcont_lin : ∀ s : Fin t,
      Continuous fun X : Matrix ι ι ℂ ↦ g_hist s * (E_hist s * X).trace.re := fun s ↦ by
    have hmul : Continuous fun X : Matrix ι ι ℂ ↦ (E_hist s * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    exact continuous_const.mul (Complex.continuous_re.comp hmul)
  have hcont_sum : ContinuousOn
      (fun X : Matrix ι ι ℂ ↦ ∑ s : Fin t, g_hist s * (E_hist s * X).trace.re)
      (densityMatrixSet ι) := by
    have : ∀ S : Finset (Fin t),
        Continuous fun X : Matrix ι ι ℂ ↦ ∑ s ∈ S, g_hist s * (E_hist s * X).trace.re := fun S ↦ by
      classical
      induction S using Finset.induction with
      | empty => simp [continuous_const]
      | @insert a S ha ih =>
        have hEq : (fun X : Matrix ι ι ℂ ↦ ∑ s ∈ insert a S, g_hist s * (E_hist s * X).trace.re) =
            fun X ↦ g_hist a * (E_hist a * X).trace.re +
              ∑ s ∈ S, g_hist s * (E_hist s * X).trace.re := by
          ext X; exact Finset.sum_insert ha
        rw [hEq]
        exact (hcont_lin a).add ih
    exact (this Finset.univ).continuousOn
  exact isCompact_densityMatrixSet.exists_isMinOn densityMatrixSet_nonempty
    ((continuousOn_negEntropy.div_const η).add hcont_sum)

/-- Auxiliary structural recursion producing both the prefix of past plays and the round-`t`
quantum von Neumann RFTL play from strictly past history `hist : Fin t → ...`. -/
private noncomputable def causalQuantumRFTL_aux [Nonempty ι] (η : ℝ) :
    (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → (Fin t → Matrix ι ι ℂ) × Matrix ι ι ℂ
  | 0, _ =>
      let hmin := exists_isMinOn_rftlObj (ι := ι) η 0 Fin.elim0 Fin.elim0
      (Fin.elim0, hmin.choose)
  | t + 1, hist =>
      let prev := causalQuantumRFTL_aux η t fun s ↦ hist s.castSucc
      let ω_pref : Fin (t + 1) → Matrix ι ι ℂ := Fin.snoc prev.1 prev.2
      let g_pref : Fin (t + 1) → ℝ := fun s ↦
        canonSubderiv (hist s).2 ((hist s).1 * ω_pref s).trace.re
      let hmin := exists_isMinOn_rftlObj (ι := ι) η (t + 1) (fun s ↦ (hist s).1) g_pref
      (ω_pref, hmin.choose)

/-- Strictly causal quantum von Neumann RFTL online learner: at round `t`, outputs a density
matrix minimizing `negEntropy ρ / η + ∑_{s < t} ℓ'_s(tr(E_s ω_s)) tr(E_s ρ)` determined solely
by past rounds `(E_0, ℓ_0), …, (E_{t-1}, ℓ_{t-1})`. -/
noncomputable def causalQuantumRFTL [Nonempty ι] (η : ℝ) (t : ℕ)
    (hist : Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) : Matrix ι ι ℂ :=
  (causalQuantumRFTL_aux η t hist).2

/-- Every output of `causalQuantumRFTL` is a valid density matrix. -/
theorem causalQuantumRFTL_isDensityMatrix [Nonempty ι] (η : ℝ) :
    ∀ (t : ℕ) (hist : Fin t → Matrix ι ι ℂ × (ℝ → ℝ)),
      IsDensityMatrix (causalQuantumRFTL η t hist)
  | 0, _ =>
      (exists_isMinOn_rftlObj (ι := ι) η 0 Fin.elim0 Fin.elim0).choose_spec.1
  | t + 1, hist =>
      (exists_isMinOn_rftlObj (ι := ι) η (t + 1) (fun s ↦ (hist s).1) _).choose_spec.1

private theorem causalQuantumRFTL_aux_fst [Nonempty ι] (η : ℝ)
    (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ) :
    ∀ (t : ℕ) (s : Fin t),
      (causalQuantumRFTL_aux η t (fun j : Fin t ↦ (E j.1, ℓ j.1))).1 s =
        causalQuantumRFTL η s.1 (fun j : Fin s.1 ↦ (E j.1, ℓ j.1))
  | 0, s => Fin.elim0 s
  | t + 1, s => by
      dsimp only [causalQuantumRFTL_aux]
      refine Fin.lastCases ?_ (fun i ↦ ?_) s
      · simp [Fin.snoc_last, causalQuantumRFTL]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact causalQuantumRFTL_aux_fst η E ℓ t i

/-- On any measurement/loss stream `(E, ℓ)`, the trajectory of `causalQuantumRFTL η` satisfies
`IsFTRL` with regularizer `ρ ↦ negEntropy ρ / η` and linearized subgradient losses. -/
theorem isFTRL_causalQuantumRFTL [Nonempty ι] (η : ℝ)
    (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ) :
    let ω : ℕ → Matrix ι ι ℂ := fun t ↦ causalQuantumRFTL η t fun s : Fin t ↦ (E s.1, ℓ s.1)
    IsFTRL (densityMatrixSet ι) (fun ρ ↦ negEntropy ρ / η)
      (fun s ρ ↦ canonSubderiv (ℓ s) (E s * ω s).trace.re * (E s * ρ).trace.re) ω := by
  intro ω
  refine ⟨fun t ↦ causalQuantumRFTL_isDensityMatrix η t _, fun t ↦ ?_⟩
  cases t with
  | zero =>
      have hspec := (exists_isMinOn_rftlObj (ι := ι) η 0 Fin.elim0 Fin.elim0).choose_spec.2
      have hobj : ftrlObjective (fun ρ ↦ negEntropy ρ / η)
          (fun s ρ ↦ canonSubderiv (ℓ s) (E s * ω s).trace.re * (E s * ρ).trace.re) 0 =
          fun X ↦ negEntropy X / η + ∑ s : Fin 0, Fin.elim0 s * (Fin.elim0 s * X).trace.re := by
        ext X
        simp [ftrlObjective_def]
      rw [hobj]
      exact hspec
  | succ t =>
      let hist : Fin (t + 1) → Matrix ι ι ℂ × (ℝ → ℝ) := fun s ↦ (E s.1, ℓ s.1)
      have hpref : ∀ s : Fin (t + 1),
          (causalQuantumRFTL_aux η (t + 1) hist).1 s = ω s.1 :=
        fun s ↦ causalQuantumRFTL_aux_fst η E ℓ (t + 1) s
      let prev := causalQuantumRFTL_aux η t fun s ↦ hist s.castSucc
      let ω_pref : Fin (t + 1) → Matrix ι ι ℂ := Fin.snoc prev.1 prev.2
      let g_pref : Fin (t + 1) → ℝ := fun s ↦
        canonSubderiv (hist s).2 ((hist s).1 * ω_pref s).trace.re
      have hspec := (exists_isMinOn_rftlObj (ι := ι) η (t + 1)
        (fun s ↦ (hist s).1) g_pref).choose_spec.2
      have hobj : ftrlObjective (fun ρ ↦ negEntropy ρ / η)
          (fun s ρ ↦ canonSubderiv (ℓ s) (E s * ω s).trace.re * (E s * ρ).trace.re) (t + 1) =
          fun X ↦ negEntropy X / η + ∑ s : Fin (t + 1), g_pref s * ((hist s).1 * X).trace.re := by
        ext X
        rw [ftrlObjective_def, ← Fin.sum_univ_eq_sum_range
          (fun k ↦ canonSubderiv (ℓ k) (E k * ω k).trace.re * (E k * X).trace.re)]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : ω_pref s = ω s.1 := hpref s
        simp only [g_pref, hist, hs]
      rw [hobj]
      exact hspec

/-- **Unconditional Manifestly Causal Quantum RFTL Regret Bound
(Aaronson–Chen–Hazan–Kale–Nayak 2018)**:
For any nonempty `ℂ^ι` (e.g., `n` qubits with `|ι| = 2^n`), Lipschitz constant `L ≥ 0`, and
horizon `T : ℕ`, there exists a strictly causal online learner `A` (whose round-`t` density
matrix depends solely on past rounds `(E_0, ℓ_0), …, (E_{t-1}, ℓ_{t-1})`) achieving regret
`≤ L * √(log |ι| · T / 2)` uniformly over all measurement effect streams `0 ≼ E_t ≼ 1`, all
convex `L`-Lipschitz losses, and all fixed comparator states `U ∈ D(X)`. -/
theorem exists_quantumRFTL_regret_le [Nonempty ι] {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            L * Real.sqrt (Real.log (Fintype.card ι : ℝ) * (T : ℝ) / 2) := by
  by_cases hcard1 : Fintype.card ι = 1
  · refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun E ℓ _ _ _ U hU ↦ ?_⟩
    have heq : U = maximallyMixed ι := by
      have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      ext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      have htr : U.trace = U i i := by
        rw [Matrix.trace, Fintype.sum_subsingleton _ i, Matrix.diag_apply]
      rw [← htr, hU.trace_eq_one, maximallyMixed_apply]
      simp [hcard1]
    rw [heq]
    simp [hcard1]
  have hcard_gt1 : 1 < Fintype.card ι :=
    lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
  have hlog_pos : 0 < Real.log (Fintype.card ι : ℝ) :=
    Real.log_pos (by exact_mod_cast hcard_gt1)
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun _ _ _ _ _ _ _ ↦ ?_⟩
    simp
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  by_cases hL : L = 0
  · subst hL
    refine ⟨fun _ _ ↦ maximallyMixed ι, fun _ _ ↦ isDensityMatrix_maximallyMixed,
      fun E ℓ _ _ hLip U _ ↦ ?_⟩
    have hzero : ∀ t ∈ Finset.range T,
        ℓ t (E t * maximallyMixed ι).trace.re - ℓ t (E t * U).trace.re = 0 := fun t _ ↦ by
      have h := hLip t (E t * maximallyMixed ι).trace.re (E t * U).trace.re
      rw [zero_mul] at h
      exact abs_nonpos_iff.mp h
    rw [Finset.sum_eq_zero hzero]
    simp
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set η : ℝ := Real.sqrt (8 * Real.log (Fintype.card ι : ℝ) / ((T : ℝ) * L ^ 2)) with hηdef
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine ⟨causalQuantumRFTL η, causalQuantumRFTL_isDensityMatrix η,
    fun E ℓ hE hconv hLip U hU ↦ ?_⟩
  let ω : ℕ → Matrix ι ι ℂ := fun t ↦ causalQuantumRFTL η t fun s : Fin t ↦ (E s.1, ℓ s.1)
  let ℓ' : ℕ → ℝ → ℝ := fun s ↦ canonSubderiv (ℓ s)
  have hℓ' : ∀ t x, IsSubderiv (ℓ t) x (ℓ' t x) := fun t x ↦ isSubderiv_canonSubderiv (hconv t) x
  have hFTRL : IsFTRL (densityMatrixSet ι) (fun ρ ↦ negEntropy ρ / η)
      (fun s ρ ↦ ℓ' s (E s * ω s).trace.re * (E s * ρ).trace.re) ω :=
    isFTRL_causalQuantumRFTL η E ℓ
  let g : ℕ → Matrix ι ι ℂ → ℝ := fun s ρ ↦ ℓ' s (E s * ω s).trace.re * (E s * ρ).trace.re
  have hlin_reg : ∑ t ∈ Finset.range T, (ℓ t (E t * ω t).trace.re - ℓ t (E t * U).trace.re) ≤
      ∑ t ∈ Finset.range T, (g t (ω t) - g t U) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hsub := (hℓ' t (E t * ω t).trace.re).le (E t * U).trace.re
    dsimp only [g]
    linarith
  have hreg_eq := ftrl_regret_eq (fun ρ ↦ negEntropy ρ / η) g ω U T
  have hobj_le : ftrlObjective (fun ρ ↦ negEntropy ρ / η) g T (ω T) -
      ftrlObjective (fun ρ ↦ negEntropy ρ / η) g T U ≤ 0 :=
    sub_nonpos.mpr (hFTRL.objective_le T hU)
  have hsc_obj : ∀ t : ℕ, ∀ ρ ∈ densityMatrixSet ι, ∀ σ ∈ densityMatrixSet ι,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ftrlObjective (fun X ↦ negEntropy X / η) g t (a • ρ + b • σ) ≤
          a * ftrlObjective (fun X ↦ negEntropy X / η) g t ρ +
            b * ftrlObjective (fun X ↦ negEntropy X / η) g t σ -
            (a * b) * (η⁻¹ / 2 * (ρ - σ).traceNorm ^ 2) := by
    intro t ρ hρ σ hσ a b ha hb hab
    have hne := negEntropy_strongConvex_traceNorm hρ hσ ha hb hab
    have hdiv : negEntropy (a • ρ + b • σ) / η ≤
        a * (negEntropy ρ / η) + b * (negEntropy σ / η) -
          (a * b) * (η⁻¹ / 2 * (ρ - σ).traceNorm ^ 2) := by
      have h := div_le_div_of_nonneg_right hne hη.le
      have hr : (a * negEntropy ρ + b * negEntropy σ -
          (a * b / 2) * (ρ - σ).traceNorm ^ 2) / η =
          a * (negEntropy ρ / η) + b * (negEntropy σ / η) -
            (a * b) * (η⁻¹ / 2 * (ρ - σ).traceNorm ^ 2) := by
        field_simp [hη.ne']
      linarith
    have hsum_aff : ∑ s ∈ Finset.range t, g s (a • ρ + b • σ) =
        a * (∑ s ∈ Finset.range t, g s ρ) + b * (∑ s ∈ Finset.range t, g s σ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [g, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    simp only [ftrlObjective_def, hsum_aff]
    linarith
  have hstab : ∀ t ∈ Finset.range T,
      ftrlObjective (fun X ↦ negEntropy X / η) g t (ω t) -
        ftrlObjective (fun X ↦ negEntropy X / η) g (t + 1) (ω (t + 1)) + g t (ω t) ≤
        (L / 2) ^ 2 / (2 * η⁻¹) := by
    intro t _
    rw [ftrlObjective_succ]
    have hlip_g : g t (ω t) - g t (ω (t + 1)) ≤ (L / 2) * (ω t - ω (t + 1)).traceNorm := by
      have hderiv_le : |ℓ' t (E t * ω t).trace.re| ≤ L :=
        abs_le_of_isSubderiv_of_lipschitz (hLip t) (hℓ' t _)
      have htr_le : |(E t * ω t).trace.re - (E t * ω (t + 1)).trace.re| ≤
          (1 / 2 : ℝ) * (ω t - ω (t + 1)).traceNorm :=
        abs_re_trace_effect_sub_le_half_traceNorm (hE t) (hFTRL.mem t) (hFTRL.mem (t + 1))
      have hsub_eq : g t (ω t) - g t (ω (t + 1)) =
          ℓ' t (E t * ω t).trace.re * ((E t * ω t).trace.re - (E t * ω (t + 1)).trace.re) := by
        dsimp only [g]; ring
      calc g t (ω t) - g t (ω (t + 1))
          ≤ |g t (ω t) - g t (ω (t + 1))| := le_abs_self _
        _ = |ℓ' t (E t * ω t).trace.re| *
              |(E t * ω t).trace.re - (E t * ω (t + 1)).trace.re| := by rw [hsub_eq, abs_mul]
        _ ≤ L * ((1 / 2 : ℝ) * (ω t - ω (t + 1)).traceNorm) :=
            mul_le_mul hderiv_le htr_le (abs_nonneg _) hLpos.le
        _ = (L / 2) * (ω t - ω (t + 1)).traceNorm := by ring
    have hst := traceNorm_ftrl_stability (inv_pos.mpr hη) (hsc_obj t) (hFTRL.mem t)
      (hFTRL.isMinOn t) (hFTRL.mem (t + 1)) hlip_g
    linarith
  have hsum_stab : ∑ t ∈ Finset.range T,
      (ftrlObjective (fun X ↦ negEntropy X / η) g t (ω t) -
        ftrlObjective (fun X ↦ negEntropy X / η) g (t + 1) (ω (t + 1)) + g t (ω t)) ≤
      (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹)) := by
    calc _ ≤ ∑ _t ∈ Finset.range T, ((L / 2) ^ 2 / (2 * η⁻¹)) := Finset.sum_le_sum hstab
      _ = (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹)) := by simp
  have hreg_div : negEntropy U / η - negEntropy (ω 0) / η ≤
      Real.log (Fintype.card ι : ℝ) / η := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (negEntropy_sub_le_log_card hU (hFTRL.mem 0)) hη.le
  have hηsq : η ^ 2 = 8 * Real.log (Fintype.card ι : ℝ) / ((T : ℝ) * L ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hopt : Real.log (Fintype.card ι : ℝ) / η + (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹)) =
      L * Real.sqrt (Real.log (Fintype.card ι : ℝ) * (T : ℝ) / 2) := by
    have hpos_rhs : 0 ≤ L * Real.sqrt (Real.log (Fintype.card ι : ℝ) * (T : ℝ) / 2) := by
      positivity
    have hpos_lhs : 0 ≤ Real.log (Fintype.card ι : ℝ) / η +
        (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹)) := by
      positivity
    have hsq_eq : (Real.log (Fintype.card ι : ℝ) / η + (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹))) ^ 2 =
        (L * Real.sqrt (Real.log (Fintype.card ι : ℝ) * (T : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsimp : Real.log (Fintype.card ι : ℝ) / η + (T : ℝ) * ((L / 2) ^ 2 / (2 * η⁻¹)) =
          (Real.log (Fintype.card ι : ℝ) + (T : ℝ) * L ^ 2 * η ^ 2 / 8) / η := by
        field_simp [hη.ne']
        ring
      rw [hsimp, div_pow, hηsq]
      field_simp [hlog_pos.ne', hTr.ne', hLpos.ne']
      ring
    nlinarith [hsq_eq]
  linarith

/-- Specialization of `exists_quantumRFTL_regret_le` to `n`-qubit states (`|ι| = 2^n`):
strictly causal von Neumann RFTL achieves regret `≤ √2 * L * √(n * T)` uniformly over all
measurement effect streams `0 ≼ E_t ≼ 1` and convex `L`-Lipschitz losses. -/
theorem exists_quantumRFTL_regret_le_qubits [Nonempty ι] {n : ℕ}
    (hcard : Fintype.card ι = 2 ^ n) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((n : ℝ) * (T : ℝ)) := by
  obtain ⟨A, hA, hreg⟩ := exists_quantumRFTL_regret_le (ι := ι) hL0 T
  refine ⟨A, hA, fun E ℓ hE hconv hLip U hU ↦ (hreg E ℓ hE hconv hLip U hU).trans ?_⟩
  have hlog : Real.log (Fintype.card ι : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog]
  have hlog2_le : Real.log 2 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log 2 * (T : ℝ) / 2) ≤
      Real.sqrt 2 * Real.sqrt ((n : ℝ) * (T : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ (n : ℝ) * (T : ℝ) := by positivity
    nlinarith
  calc L * Real.sqrt ((n : ℝ) * Real.log 2 * (T : ℝ) / 2)
      ≤ L * (Real.sqrt 2 * Real.sqrt ((n : ℝ) * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hL0
    _ = Real.sqrt 2 * L * Real.sqrt ((n : ℝ) * (T : ℝ)) := by ring

end QuantumRFTL

section Corollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Corollary 1 (OGD-only low-rank bound)**: There exists a strictly causal online learner
(Projected OGD) achieving regret `≤ √2 * L * √(r * T)` uniformly over all measurement effect
streams `0 ≼ E_t ≼ 1` with `rank E_t ≤ r` and all convex `L`-Lipschitz losses (independent of
qubit count `n`). -/
theorem ogd_regret_bound_low_rank [Nonempty ι] (r : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, (E t).rank ≤ r) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((r : ℝ) * (T : ℝ)) := by
  obtain ⟨A, hA, hreg⟩ := exists_pgd_regret_bound (ι := ι) hL0 (Real.sqrt_nonneg (r : ℝ)) T
  refine ⟨A, hA, fun E ℓ hE hrank hconv hLip U hU ↦ ?_⟩
  have h := hreg E ℓ (fun t ↦ (hE t).isHermitian)
    (fun t ↦ frobenius_norm_le_sqrt_of_rank_le (hE t) (hrank t)) hconv hLip U hU
  refine h.trans_eq ?_
  rw [mul_assoc (Real.sqrt 2 * L), ← Real.sqrt_mul (Nat.cast_nonneg r)]

/-- **Corollary 1 (Section 2, lines 165–170)**: For `n`-qubit quantum states (`|ι| = 2^n`),
combining strictly causal Projected OGD (`r ≤ n`) with strictly causal von Neumann RFTL (`n < r`)
yields a single causal online learner achieving regret `≤ √2 * L * √(min r n · T)` (hence
`O(L √(min {r, n} T))`) uniformly over all rank-`≤ r` effect streams and convex `L`-Lipschitz
losses. -/
theorem corollary_low_rank_regret [Nonempty ι] {n : ℕ}
    (hcard : Fintype.card ι = 2 ^ n) (r : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, (E t).rank ≤ r) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((min r n : ℝ) * (T : ℝ)) := by
  by_cases h : r ≤ n
  · rw [min_eq_left (Nat.cast_le.mpr h)]
    exact ogd_regret_bound_low_rank r hL0 T
  · rw [min_eq_right (Nat.cast_le.mpr (le_of_not_ge h))]
    obtain ⟨A, hA, hreg⟩ := exists_quantumRFTL_regret_le_qubits hcard hL0 T
    exact ⟨A, hA, fun E ℓ hE _ hconv hLip U hU ↦ hreg E ℓ hE hconv hLip U hU⟩

/-- **Corollary 2 (OGD-only `κ`-sparse bound)**: There exists a strictly causal online learner
(Projected OGD) achieving regret `≤ √2 * L * √(κ * T)` uniformly over all entrywise `κ`-sparse
effect streams `0 ≼ E_t ≼ 1` and all convex `L`-Lipschitz losses. -/
theorem ogd_regret_bound_sparse [Nonempty ι] (κ : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, IsEntrySparse (E t) κ) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((κ : ℝ) * (T : ℝ)) := by
  obtain ⟨A, hA, hreg⟩ := ogd_regret_bound_low_rank (ι := ι) κ hL0 T
  exact ⟨A, hA, fun E ℓ hE hsparse hconv hLip U hU ↦ hreg E ℓ hE
    (fun t ↦ (rank_le_card_diag_ne_zero (hE t).posSemidef).trans (hsparse t).isDiagSparse)
    hconv hLip U hU⟩

/-- **Corollary 2 (Section 2, lines 174–179)**: For `n`-qubit quantum states (`|ι| = 2^n`),
combining strictly causal Projected OGD with strictly causal von Neumann RFTL yields a single
causal online learner achieving regret `≤ √2 * L * √(min κ n · T)` (hence `O(L √(min {κ, n} T))`)
uniformly over all entrywise `κ`-sparse effect streams and convex `L`-Lipschitz losses. -/
theorem corollary_sparse_regret [Nonempty ι] {n : ℕ}
    (hcard : Fintype.card ι = 2 ^ n) (κ : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, IsEntrySparse (E t) κ) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((min κ n : ℝ) * (T : ℝ)) := by
  obtain ⟨A, hA, hreg⟩ := corollary_low_rank_regret hcard κ hL0 T
  exact ⟨A, hA, fun E ℓ hE hsparse hconv hLip U hU ↦ hreg E ℓ hE
    (fun t ↦ (rank_le_card_diag_ne_zero (hE t).posSemidef).trans (hsparse t).isDiagSparse)
    hconv hLip U hU⟩

/-- Companion to Corollary 2 for basis-support (`IsDiagSparse`) sparsity: even if an effect is
merely supported on at most `κ` diagonal basis states (allowing up to `κ^2` nonzero entries),
combining strictly causal Projected OGD with von Neumann RFTL yields a single causal online
learner achieving regret `≤ √2 * L * √(min κ n · T)`. -/
theorem corollary_diag_sparse_regret [Nonempty ι] {n : ℕ}
    (hcard : Fintype.card ι = 2 ^ n) (κ : ℕ) {L : ℝ} (hL0 : 0 ≤ L) (T : ℕ) :
    ∃ A : (t : ℕ) → (Fin t → Matrix ι ι ℂ × (ℝ → ℝ)) → Matrix ι ι ℂ,
      (∀ t hist, IsDensityMatrix (A t hist)) ∧
      ∀ (E : ℕ → Matrix ι ι ℂ) (ℓ : ℕ → ℝ → ℝ),
        (∀ t, IsEffect (E t)) →
        (∀ t, IsDiagSparse (E t) κ) →
        (∀ t, ConvexOn ℝ Set.univ (ℓ t)) →
        (∀ t, ∀ u v : ℝ, |ℓ t u - ℓ t v| ≤ L * |u - v|) →
        ∀ U : Matrix ι ι ℂ, IsDensityMatrix U →
          ∑ t ∈ Finset.range T,
              (ℓ t (E t * A t (fun s : Fin t ↦ (E s.1, ℓ s.1))).trace.re -
                ℓ t (E t * U).trace.re) ≤
            Real.sqrt 2 * L * Real.sqrt ((min κ n : ℝ) * (T : ℝ)) := by
  obtain ⟨A, hA, hreg⟩ := corollary_low_rank_regret hcard κ hL0 T
  exact ⟨A, hA, fun E ℓ hE hsparse hconv hLip U hU ↦ hreg E ℓ hE
    (fun t ↦ (rank_le_card_diag_ne_zero (hE t).posSemidef).trans (hsparse t))
    hconv hLip U hU⟩

end Corollaries

end Papers.arxiv_2608_05740
