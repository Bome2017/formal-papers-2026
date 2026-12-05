module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor-Train / MPS Algebra, Matrix Product Operators, and Shared-Core Contractions

This module formalizes the tensor-train / matrix-product state (TT/MPS), matrix-product operator
(MPO), two-level low-rank density-matrix factorization, mixed-canonical orthogonality, and
shared-core jump-operator contraction algebra from DelMastro, Appelö, and Cheng, *Completely
Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation*
(`arXiv:2605.01494v1`).

## Main declarations

* Two-level low-rank density-matrix format: `MultiIndex`, `card_multiIndex`, `multiIndexEquivFin`,
  `TTFactorMatrix`, `TTFactorMatrix.totalStorageCount`, `TTFactorMatrix.toFactorMatrix`,
  `TTFactorMatrix.toDensityMatrix`, `TTFactorMatrix.isHermitian_toDensityMatrix`,
  `TTFactorMatrix.posSemidef_toDensityMatrix`, `TTFactorMatrix.trace_toDensityMatrix`,
  `TTFactorMatrix.frobenius_norm_sq_toFactorMatrix`,
  `TTFactorMatrix.frobenius_norm_sq_toFactorMatrix_eq_trace_re`.
* TT/MPS bond-chain evaluation and sequential inner products: `ttEval_eq_sum_bondChain`, `ttAdd`,
  `eval_ttAdd`, `ttTransferStep`, `ttInnerPrefix`, `ttInnerSeq`, `ttInnerSeq_eq_sum_conj_mul`,
  `TTFactorMatrix.gramMatrix_apply_eq_ttInnerSeq`.
* Matrix product operators (extending canonical `TensorTrain.TTOperator`): `mpoStorageCount`,
  `ttOperator_eval_eq_sum_bondChain`, `ttOperatorOfSiteOps`, `cores_ttOperatorOfSiteOps`,
  `eval_ttOperatorOfSiteOps`, `ttOperator_eval_applyTT_mulVec`, `ttOperator_eval_comp_matrix`.
* Single-site jumps, mixed-canonical form, and shared-core contractions: `singleSiteMatrix`,
  `eval_mapCore_eq_singleSiteMatrix_mulVec`, `jumpFactorBlock`, `jumpFactorBlock_mul_conjTranspose`,
  `IsLeftOrthoCore`, `IsRightOrthoCore`, `IsMixedCanonical`, `witnessMixedCanonicalFinThree`,
  `norm_sq_eval_eq_center_core_of_isMixedCanonical`, `ttInnerSuffix`, `ttLocalTransfer`,
  `ttInnerSeq_mapCore_eq_localTransfer`, `sharedPartialOverlap`, `CanonicalSweepData`,
  `IsGaugeCompatibleSweep`, `doubleInteriorRank`, `sharedCoreLinComb`, `eval_sharedCoreLinComb`.

## Source correspondence

* Section 1 (`main.tex`, lines 97–105) & Section 4.1 (`main.tex`, lines 346–372, Eq. (4.1),
  Figure 1): `MultiIndex`, `card_multiIndex`, `multiIndexEquivFin`, `TTFactorMatrix`,
  `TTFactorMatrix.toFactorMatrix`, `TTFactorMatrix.toDensityMatrix`,
  `TTFactorMatrix.isHermitian_toDensityMatrix`, `TTFactorMatrix.posSemidef_toDensityMatrix`.
* Section 2.1–2.4 (`main.tex`, lines 160–236, Eqs. (2.1)–(2.7)): `ttEval_eq_sum_bondChain`,
  `TTFactorMatrix.totalStorageCount`, `ttAdd`, `eval_ttAdd`, `ttTransferStep`, `ttInnerPrefix`,
  `ttInnerSeq`, `ttInnerSeq_eq_sum_conj_mul`, `mpoStorageCount`, `ttOperatorOfSiteOps`,
  `ttOperator_eval_applyTT_mulVec`, `ttOperator_eval_comp_matrix`
  (built on `TensorTrain.TTOperator`).
* Section 4.4 & Section 4.6 (`main.tex`, lines 512–567, 602–611, Eqs. (4.7)–(4.14)):
  `singleSiteMatrix`, `eval_mapCore_eq_singleSiteMatrix_mulVec`, `jumpFactorBlock`,
  `jumpFactorBlock_mul_conjTranspose`, `IsLeftOrthoCore`, `IsRightOrthoCore`, `IsMixedCanonical`,
  `norm_sq_eval_eq_center_core_of_isMixedCanonical`, `ttInnerSeq_mapCore_eq_localTransfer`,
  `sharedPartialOverlap`, `sharedCoreLinComb`, `eval_sharedCoreLinComb`,
  `TTFactorMatrix.trace_toDensityMatrix`, `TTFactorMatrix.frobenius_norm_sq_toFactorMatrix`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder
open TensorTrain (TTDecomposition TTOperator sumRank sumRank_interior storageCount storageCount_def
  storageCount_le_mul_sq)

namespace Papers.arxiv_2605_01494

/-! ### 1. Composite Hilbert Space Multi-Indices and Two-Level Low-Rank Density-Matrix Format -/
/-- Multi-index tuple `(i_0, …, i_{d-1})` indexing basis states of `ℂ^{n_0} ⊗ ⋯ ⊗ ℂ^{n_{d-1}}`. -/
abbrev MultiIndex {d : ℕ} (n : Fin d → ℕ) : Type := (k : Fin d) → Fin (n k)
/-- The composite basis index type `MultiIndex n` has cardinality `∏ k : Fin d, n k`. -/
theorem card_multiIndex {d : ℕ} (n : Fin d → ℕ) :
    Fintype.card (MultiIndex n) = ∏ k : Fin d, n k := by simp [MultiIndex]
/-- Canonical bijection identifying `MultiIndex n` with `Fin (∏ k : Fin d, n k)`. -/
def multiIndexEquivFin {d : ℕ} (n : Fin d → ℕ) : MultiIndex n ≃ Fin (∏ k : Fin d, n k) :=
  Fintype.equivFinOfCardEq (card_multiIndex n)
/-- Two-level low-rank density-matrix factor representation `V = [v_0, …, v_{r-1}]`, where each of
the `r` columns of the tall-skinny factor matrix is stored in complex tensor-train (TT/MPS) format
with its own bond-dimension profile `b j : Fin (d + 1) → ℕ`. -/
@[ext]
structure TTFactorMatrix (d : ℕ) (n : Fin d → ℕ) (r : ℕ) (b : Fin r → Fin (d + 1) → ℕ) where
  /-- Column-wise complex tensor-train decompositions representing the `r` columns of `V`. -/
  cols : (j : Fin r) → TTDecomposition d n (b j) ℂ

namespace TTFactorMatrix

section Basic
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r → Fin (d + 1) → ℕ}
/-- Total scalar degrees of freedom across all `r` tensor-train columns of a `TTFactorMatrix`. -/
def totalStorageCount (_F : TTFactorMatrix d n r b) : ℕ :=
  ∑ j : Fin r, storageCount d n (b j)
/-- Definitional expansion of `TTFactorMatrix.totalStorageCount`. -/
theorem totalStorageCount_def (F : TTFactorMatrix d n r b) :
    F.totalStorageCount = ∑ j : Fin r, storageCount d n (b j) := by rfl
/-- Explicit core-entry parameter count of `TTFactorMatrix.totalStorageCount`. -/
theorem totalStorageCount_eq_sum_cores (F : TTFactorMatrix d n r b) : F.totalStorageCount = ∑ j :
    Fin r, ∑ k : Fin d, b j k.castSucc * n k * b j k.succ := by
  simp [totalStorageCount, storageCount_def]
/-- Uniform upper bound `r * (d * N * Bmax ^ 2)` on `TTFactorMatrix.totalStorageCount`. -/
theorem totalStorageCount_le_mul_sq (F : TTFactorMatrix d n r b) {N Bmax : ℕ} (hn : ∀ k : Fin d, n
    k ≤ N) (hb : ∀ (j : Fin r) (k : Fin (d + 1)), b j k ≤ Bmax) : F.totalStorageCount ≤ r * (d * N
    * Bmax ^ 2) := by
  calc F.totalStorageCount = ∑ j : Fin r, storageCount d n (b j) := rfl
    _ ≤ ∑ _j : Fin r, d * N * Bmax ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ storageCount_le_mul_sq hn (hb j)
    _ = r * (d * N * Bmax ^ 2) := by simp
variable [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
/-- Tall-skinny factor matrix `V ∈ ℂ^{N × r}` assembled by evaluating each TT column `F.cols j`. -/
def toFactorMatrix (F : TTFactorMatrix d n r b) : Matrix (MultiIndex n) (Fin r) ℂ :=
  Matrix.of fun i j ↦ (F.cols j).eval i
/-- Definitional expansion of `TTFactorMatrix.toFactorMatrix`. -/
theorem toFactorMatrix_def (F : TTFactorMatrix d n r b) :
    F.toFactorMatrix = Matrix.of fun i j ↦ (F.cols j).eval i := by rfl
/-- Entrywise evaluation of `TTFactorMatrix.toFactorMatrix`. -/
@[simp, grind =] theorem toFactorMatrix_apply (F : TTFactorMatrix d n r b)
    (i : MultiIndex n) (j : Fin r) : F.toFactorMatrix i j = (F.cols j).eval i := by rfl
/-- Two-level low-rank density matrix `ρ = V * Vᴴ` induced by `F : TTFactorMatrix d n r b`. -/
def toDensityMatrix (F : TTFactorMatrix d n r b) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  F.toFactorMatrix * (F.toFactorMatrix)ᴴ
/-- Definitional expansion of `TTFactorMatrix.toDensityMatrix`. -/
theorem toDensityMatrix_def (F : TTFactorMatrix d n r b) :
    F.toDensityMatrix = F.toFactorMatrix * (F.toFactorMatrix)ᴴ := by rfl
/-- Entrywise expansion of `TTFactorMatrix.toDensityMatrix` over the `r` TT columns. -/
@[simp, grind =] theorem toDensityMatrix_apply (F : TTFactorMatrix d n r b) (i i' : MultiIndex n) :
    F.toDensityMatrix i i' = ∑ j : Fin r, (F.cols j).eval i * star ((F.cols j).eval i') := by
  simp [toDensityMatrix, Matrix.mul_apply]
/-- Every density matrix `ρ = V * Vᴴ` represented by `TTFactorMatrix` is positive semidefinite. -/
theorem posSemidef_toDensityMatrix (F : TTFactorMatrix d n r b) : F.toDensityMatrix.PosSemidef :=
    by
  rw [toDensityMatrix_def]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (F.toFactorMatrix)ᴴ
/-- Every density matrix `ρ = V * Vᴴ` represented by `TTFactorMatrix` is Hermitian. -/
theorem isHermitian_toDensityMatrix (F : TTFactorMatrix d n r b) :
    F.toDensityMatrix.IsHermitian := F.posSemidef_toDensityMatrix.isHermitian
/-- Trace identity `\mathrm{tr}(V Vᴴ) = ∑_j ∑_i ‖v_j(i)‖²` in `ℂ` for a `TTFactorMatrix`. -/
theorem trace_toDensityMatrix (F : TTFactorMatrix d n r b) : F.toDensityMatrix.trace = ∑ j : Fin r,
    ∑ i : MultiIndex n, ((‖(F.cols j).eval i‖ : ℝ) ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, toDensityMatrix_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
/-- Columnwise expansion of the squared Frobenius norm `‖V‖_F² = ∑_j ∑_i ‖v_j(i)‖²`. -/
theorem frobenius_norm_sq_toFactorMatrix (F : TTFactorMatrix d n r b) : ‖F.toFactorMatrix‖ ^ 2 = ∑
    j : Fin r, ∑ i : MultiIndex n, ‖(F.cols j).eval i‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toFactorMatrix_apply, Complex.normSq_eq_norm_sq]
/-- Real-part trace identity `(\mathrm{tr}(V Vᴴ)).re = ∑_j ∑_i ‖v_j(i)‖²`. -/
theorem trace_re_toDensityMatrix (F : TTFactorMatrix d n r b) : F.toDensityMatrix.trace.re = ∑ j :
    Fin r, ∑ i : MultiIndex n, ‖(F.cols j).eval i‖ ^ 2 := by
  rw [F.trace_toDensityMatrix]; simp [← Complex.ofReal_pow]
/-- Equivalence between the squared Frobenius norm `‖V‖_F²` and `(\mathrm{tr}(V Vᴴ)).re`. -/
theorem frobenius_norm_sq_toFactorMatrix_eq_trace_re (F : TTFactorMatrix d n r b) :
    ‖F.toFactorMatrix‖ ^ 2 = F.toDensityMatrix.trace.re := by
  rw [F.frobenius_norm_sq_toFactorMatrix, F.trace_re_toDensityMatrix]
/-- Complex cast of `‖V‖_F²` equals `\mathrm{tr}(V Vᴴ)`. -/
theorem trace_toDensityMatrix_eq_frobenius_norm_sq (F : TTFactorMatrix d n r b) :
    F.toDensityMatrix.trace = ((‖F.toFactorMatrix‖ ^ 2 : ℝ) : ℂ) := by
  rw [F.trace_toDensityMatrix, F.frobenius_norm_sq_toFactorMatrix]; push_cast; rfl
/-- Normalizing nonzero `V` by `‖V‖_F` yields a positive semidefinite unit-trace density matrix. -/
theorem trace_normalizedFactorMatrix (F : TTFactorMatrix d n r b) (hF : F.toFactorMatrix ≠ 0) :
    let V' := ((‖F.toFactorMatrix‖ : ℂ)⁻¹) • F.toFactorMatrix
    (V' * V'ᴴ).PosSemidef ∧ (V' * V'ᴴ).trace = 1 := by
  intro V'
  have hc_ne : ((‖F.toFactorMatrix‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)
  refine ⟨by simpa using Matrix.posSemidef_conjTranspose_mul_self V'ᴴ, ?_⟩
  have hmul : V' * V'ᴴ = (((‖F.toFactorMatrix‖ ^ 2 : ℝ) : ℂ)⁻¹) • F.toDensityMatrix := by
    dsimp [V']
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_inv, Complex.conj_ofReal, ← mul_inv, ← pow_two]
    push_cast; rfl
  rw [hmul, Matrix.trace_smul, F.trace_toDensityMatrix_eq_frobenius_norm_sq, smul_eq_mul,
    inv_mul_cancel₀ hc_ne]

end Basic

end TTFactorMatrix

/-! ### 2. TT/MPS Bond-Chain Evaluation, Addition, and Sequential Transfer-Matrix Inner Product -/
private def piSnocEquiv {k : ℕ} (α : Fin (k + 1) → Type*) : ((m : Fin k) → α m.castSucc) × α
    (Fin.last k) ≃ ((m : Fin (k + 1)) → α m) where
  toFun p m := if h : m.1 < k then cast (congr_arg α (Fin.ext (by simp))) (p.1 ⟨m.1, h⟩)
    else cast (congr_arg α (Fin.ext (by simp; omega))) p.2
  invFun f := (fun m ↦ f m.castSucc, f (Fin.last k))
  left_inv p := Prod.ext
    (funext fun m ↦ by
      dsimp only; split_ifs with h
      · exact cast_eq _ _
      · exact False.elim (h m.2))
    (by
      dsimp only; split_ifs with h
      · exact False.elim (Nat.lt_irrefl k h)
      · exact cast_eq _ _)
  right_inv f := funext fun m ↦ by
    dsimp only; split_ifs with h
    · exact cast_eq_iff_heq.mpr (congr_arg_heq f (Fin.ext rfl))
    · exact cast_eq_iff_heq.mpr (congr_arg_heq f (Fin.ext (by simp; omega)))
private lemma piSnocEquiv_castSucc {k : ℕ} (α : Fin (k + 1) → Type*)
    (init : (m : Fin k) → α m.castSucc) (x : α (Fin.last k)) (m : Fin k) :
    piSnocEquiv α (init, x) m.castSucc = init m :=
  congr_fun (congr_arg Prod.fst ((piSnocEquiv α).left_inv (init, x))) m
private lemma piSnocEquiv_last {k : ℕ} (α : Fin (k + 1) → Type*)
    (init : (m : Fin k) → α m.castSucc) (x : α (Fin.last k)) :
    piSnocEquiv α (init, x) (Fin.last k) = x :=
  congr_arg Prod.snd ((piSnocEquiv α).left_inv (init, x))
private lemma prefixMat_eq_sum_bondPaths {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) (i : MultiIndex n) (α₀ :
    Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) : T.prefixMat k hk i
    α₀ β = ∑ σ : (m : Fin (k + 1)) → Fin (r ⟨m.1, Nat.lt_succ_of_le (by omega)⟩), if (σ ⟨0,
    Nat.zero_lt_succ k⟩).1 = α₀.1 ∧ (σ (Fin.last k)).1 = β.1 then ∏ m : Fin k, T.cores ⟨m.1,
    Nat.lt_of_lt_of_le m.2 hk⟩ (σ m.castSucc) (i ⟨m.1, Nat.lt_of_lt_of_le m.2 hk⟩) (σ m.succ) else
    0 := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let σ₀ : (m : Fin 1) → Fin (r ⟨m.1, Nat.lt_succ_of_le (by omega)⟩) := fun m ↦
      Fin.cast (congr_arg r (Fin.ext (by dsimp; omega))) α₀
    simp_rw [Fintype.prod_empty]; split_ifs with hαβ
    · subst hαβ; rw [Finset.sum_eq_single σ₀]
      · have h0 : (σ₀ z0).1 = α₀.1 := rfl
        have hlast : (Fin.last 0 : Fin 1) = z0 := rfl
        rw [hlast, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨h0, h0⟩)]
      · intro σ _ hne
        have hcond : ¬ ((σ z0).1 = α₀.1) := fun heq ↦ hne <| funext fun m ↦
          Fin.ext (by rw [Subsingleton.elim m z0, heq]; rfl)
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h.1)
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ σ₀))
    · symm; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hlast : (Fin.last 0 : Fin 1) = z0 := rfl; rw [hlast]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hαβ (Fin.ext (h.1.symm.trans h.2)))
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]; simp_rw [TTDecomposition.slice_apply]
    let βType : Fin (k + 2) → Type := fun m ↦ Fin (r ⟨m.1, Nat.lt_succ_of_le (by omega)⟩)
    let β' : βType (Fin.last (k + 1)) := β
    rw [← (piSnocEquiv βType).sum_comp, Fintype.sum_prod_type_right]
    have hsnoc_zero (init : (m : Fin (k + 1)) → βType m.castSucc) (x : βType (Fin.last (k + 1))) :
        ((piSnocEquiv βType) (init, x) ⟨0, Nat.zero_lt_succ (k + 1)⟩).1 =
          (init ⟨0, Nat.zero_lt_succ k⟩).1 :=
      congr_arg Fin.val (piSnocEquiv_castSucc βType init x ⟨0, Nat.zero_lt_succ k⟩)
    have hsnoc_last (init : (m : Fin (k + 1)) → βType m.castSucc) (x : βType (Fin.last (k + 1))) :
        ((piSnocEquiv βType) (init, x) (Fin.last (k + 1))).1 = x.1 :=
      congr_arg Fin.val (piSnocEquiv_last βType init x)
    symm; rw [Finset.sum_eq_single β']
    · symm; simp_rw [ih (Nat.le_of_succ_le hk), Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun init _ ↦ ?_
      rw [hsnoc_zero init β', show β.1 = β'.1 from rfl, hsnoc_last init β']; simp only [and_true]
      let γ₀ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) := init (Fin.last k)
      rw [Finset.sum_eq_single γ₀]
      · by_cases hinit : (init ⟨0, Nat.zero_lt_succ k⟩).1 = α₀.1
        · simp only [γ₀, hinit, true_and, ↓reduceIte]; rw [Fin.prod_univ_castSucc]; congr 1
          · exact Finset.prod_congr rfl fun m _ ↦ by
              rw [piSnocEquiv_castSucc βType init β' m.castSucc,
                show (piSnocEquiv βType) (init, β') m.castSucc.succ = init m.succ from
                  piSnocEquiv_castSucc βType init β' m.succ]; rfl
          · rw [piSnocEquiv_castSucc βType init β' (Fin.last k),
              show (piSnocEquiv βType) (init, β') (Fin.last k).succ = β' from
                piSnocEquiv_last βType init β']; rfl
        · exact Eq.trans (ite_eq_right_iff.mpr fun h ↦ False.elim (hinit h.1))
            (ite_eq_right_iff.mpr fun h ↦ False.elim (hinit h)).symm
      · intro γ _ hγ; simp [show (init (Fin.last k)).1 ≠ γ.1 from fun heq ↦ hγ (Fin.ext heq.symm)]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro γ _ hγ; refine Finset.sum_eq_zero fun init _ ↦ ?_
      rw [hsnoc_last init γ]; simp [show γ.1 ≠ β.1 from fun heq ↦ hγ (Fin.ext heq)]
    · exact fun hβ ↦ False.elim (hβ (Finset.mem_univ β'))
/-- Full bond-chain sum expansion of `T.eval` when `r 0 = 1` and `r (Fin.last d) = 1`. -/
theorem ttEval_eq_sum_bondChain {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) (hr0 :
    r 0 = 1) (hrd : r (Fin.last d) = 1) (i : MultiIndex n) : T.eval i = ∑ σ : (k : Fin (d + 1)) →
    Fin (r k), ∏ k : Fin d, T.cores k (σ k.castSucc) (i k) (σ k.succ) := by
  rw [TTDecomposition.eval_def, prefixMat_eq_sum_bondPaths T d le_rfl i]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h0 : (σ ⟨0, Nat.zero_lt_succ d⟩).1 = 0 :=
    Nat.lt_one_iff.mp (by simpa [show (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, hr0]
      using (σ ⟨0, Nat.zero_lt_succ d⟩).2)
  have hd : (σ (Fin.last d)).1 = 0 := by
    have hlt : (σ (Fin.last d)).1 < r (Fin.last d) := (σ (Fin.last d)).2; omega
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨h0, hd⟩)
/-- Complex TT/MPS direct-sum addition producing bond dimensions `sumRank bx by_`. -/
def ttAdd {d : ℕ} {n : Fin d → ℕ} {bx by_ : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n bx ℂ) (Y : TTDecomposition d n by_ ℂ)
    (hbx0 : bx 0 = 1) (hbxd : bx (Fin.last d) = 1)
    (hby0 : by_ 0 = 1) (hbyd : by_ (Fin.last d) = 1) :
    TTDecomposition d n (sumRank bx by_) ℂ :=
  X.add Y hbx0 hbxd hby0 hbyd
/-- Definitional expansion of `ttAdd`. -/
theorem ttAdd_def {d : ℕ} {n : Fin d → ℕ} {bx by_ : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n bx ℂ) (Y : TTDecomposition d n by_ ℂ)
    (hbx0 : bx 0 = 1) (hbxd : bx (Fin.last d) = 1)
    (hby0 : by_ 0 = 1) (hbyd : by_ (Fin.last d) = 1) :
    ttAdd X Y hbx0 hbxd hby0 hbyd = X.add Y hbx0 hbxd hby0 hbyd := by rfl
/-- Interior bond dimensions of `ttAdd` equal `bx k + by_ k` for `0 < k < d`. -/
theorem ttAdd_bond_interior {d : ℕ} (bx by_ : Fin (d + 1) → ℕ) {k : Fin (d + 1)}
    (hk0 : 0 < k.1) (hkd : k.1 < d) :
    sumRank bx by_ k = bx k + by_ k :=
  sumRank_interior bx by_ (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd)
/-- Componentwise evaluation identity `(ttAdd X Y ...).eval = X.eval + Y.eval` for `0 < d`. -/
theorem eval_ttAdd {d : ℕ} {n : Fin d → ℕ} {bx by_ : Fin (d + 1) → ℕ}
    [NeZero (bx 0)] [NeZero (bx (Fin.last d))] [NeZero (by_ 0)] [NeZero (by_ (Fin.last d))]
    (X : TTDecomposition d n bx ℂ) (Y : TTDecomposition d n by_ ℂ)
    (hbx0 : bx 0 = 1) (hbxd : bx (Fin.last d) = 1)
    (hby0 : by_ 0 = 1) (hbyd : by_ (Fin.last d) = 1) (hd : 0 < d) :
    (ttAdd X Y hbx0 hbxd hby0 hbyd).eval = X.eval + Y.eval :=
  X.eval_add Y hbx0 hbxd hby0 hbyd hd
/-- Pointwise evaluation identity `(ttAdd X Y ...).eval i = X.eval i + Y.eval i` for `0 < d`. -/
@[simp, grind =] theorem eval_ttAdd_apply {d : ℕ} {n : Fin d → ℕ} {bx by_ : Fin (d + 1) → ℕ}
    [NeZero (bx 0)] [NeZero (bx (Fin.last d))] [NeZero (by_ 0)] [NeZero (by_ (Fin.last d))]
    (X : TTDecomposition d n bx ℂ) (Y : TTDecomposition d n by_ ℂ)
    (hbx0 : bx 0 = 1) (hbxd : bx (Fin.last d) = 1)
    (hby0 : by_ 0 = 1) (hbyd : by_ (Fin.last d) = 1) (hd : 0 < d) (i : MultiIndex n) :
    (ttAdd X Y hbx0 hbxd hby0 hbyd).eval i = X.eval i + Y.eval i :=
  congr_fun (eval_ttAdd X Y hbx0 hbxd hby0 hbyd hd) i
/-- Single-site left-to-right transfer-matrix contraction step `P ↦ ∑ s, (Gy s)ᴴ * P * Gx s`. -/
def ttTransferStep {m rxL rxR ryL ryR : ℕ}
    (Gx : Fin m → Matrix (Fin rxL) (Fin rxR) ℂ) (Gy : Fin m → Matrix (Fin ryL) (Fin ryR) ℂ)
    (P : Matrix (Fin ryL) (Fin rxL) ℂ) : Matrix (Fin ryR) (Fin rxR) ℂ :=
  ∑ s : Fin m, (Gy s)ᴴ * P * Gx s
/-- Definitional expansion of `ttTransferStep`. -/
theorem ttTransferStep_def {m rxL rxR ryL ryR : ℕ}
    (Gx : Fin m → Matrix (Fin rxL) (Fin rxR) ℂ) (Gy : Fin m → Matrix (Fin ryL) (Fin ryR) ℂ)
    (P : Matrix (Fin ryL) (Fin rxL) ℂ) :
    ttTransferStep Gx Gy P = ∑ s : Fin m, (Gy s)ᴴ * P * Gx s := by rfl
/-- Left-to-right transfer-matrix prefix contraction across sites `0, …, k - 1` of `X` and `Y`. -/
def ttInnerPrefix {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (ry ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (rx ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ
  | 0, _ => Matrix.of fun α β ↦ if α.1 = 0 ∧ β.1 = 0 then 1 else 0
  | k + 1, hk =>
    ttTransferStep (X.slice ⟨k, hk⟩) (Y.slice ⟨k, hk⟩)
      (ttInnerPrefix X Y k (Nat.le_of_succ_le hk))
/-- Base equation `k = 0` of `ttInnerPrefix`. -/
@[simp, grind =] theorem ttInnerPrefix_zero {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (h₀ : 0 ≤ d) :
    ttInnerPrefix X Y 0 h₀ = Matrix.of fun α β ↦ if α.1 = 0 ∧ β.1 = 0 then 1 else 0 := by rfl
/-- Step equation `k + 1` of `ttInnerPrefix`. -/
@[simp, grind =] theorem ttInnerPrefix_succ {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (k : ℕ) (hk : k + 1 ≤ d) :
    ttInnerPrefix X Y (k + 1) hk =
      ∑ s : Fin (n ⟨k, hk⟩),
        (Y.slice ⟨k, hk⟩ s)ᴴ * ttInnerPrefix X Y k (Nat.le_of_succ_le hk) *
          X.slice ⟨k, hk⟩ s := by rfl
/-- Sequential transfer-matrix inner product `⟨x, y⟩ = ∑_i conj(y(i)) * x(i)`. -/
def ttInnerSeq {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ}
    [NeZero (rx (Fin.last d))] [NeZero (ry (Fin.last d))]
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ) : ℂ :=
  ttInnerPrefix X Y d le_rfl ⟨0, NeZero.pos (ry (Fin.last d))⟩ ⟨0, NeZero.pos (rx (Fin.last d))⟩
/-- Definitional expansion of `ttInnerSeq`. -/
theorem ttInnerSeq_def {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ}
    [NeZero (rx (Fin.last d))] [NeZero (ry (Fin.last d))]
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ) :
    ttInnerSeq X Y =
      ttInnerPrefix X Y d le_rfl ⟨0, NeZero.pos (ry (Fin.last d))⟩
        ⟨0, NeZero.pos (rx (Fin.last d))⟩ := by rfl
private abbrev PrefixMultiIndex {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) : Type :=
  (q : Fin k) → Fin (n ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩)
private def prefixChain {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TTDecomposition d n r ℂ) :
    (k : ℕ) → (hk : k ≤ d) → PrefixMultiIndex n k hk →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ
  | 0, _, _ => 1
  | k + 1, hk, ip =>
    prefixChain T k (Nat.le_of_succ_le hk) (fun q ↦ ip q.castSucc) *
      T.slice ⟨k, hk⟩ (ip (Fin.last k))
private lemma prefixChain_eq_prefixMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T :
    TTDecomposition d n r ℂ) (k : ℕ) (hk : k ≤ d) (i : MultiIndex n) : prefixChain T k hk (fun q ↦
    i ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩) = T.prefixMat k hk i := by
  induction k with
  | zero => rw [prefixChain, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    simp only [prefixChain, TTDecomposition.prefixMat_succ]
    have harg : (fun q : Fin k ↦ i ⟨q.castSucc.1, Nat.lt_of_lt_of_le q.castSucc.2 hk⟩) =
        (fun q : Fin k ↦ i ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_of_succ_le hk)⟩) := rfl
    have hlast : i ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ = i ⟨k, hk⟩ := rfl
    rw [harg, ih (Nat.le_of_succ_le hk), hlast]
private lemma ttInnerPrefix_eq_sum_prefixChain {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ} (X
    : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ) (k : ℕ) (hk : k ≤ d) : ttInnerPrefix
    X Y k hk = ∑ ip : PrefixMultiIndex n k hk, (prefixChain Y k hk ip)ᴴ * ttInnerPrefix X Y 0
    (Nat.zero_le d) * prefixChain X k hk ip := by
  induction k with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    change ttInnerPrefix X Y 0 hk = 1ᴴ * ttInnerPrefix X Y 0 (Nat.zero_le d) * 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    let pType : Fin (k + 1) → Type := fun q ↦ Fin (n ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩)
    rw [ttInnerPrefix_succ, ih (Nat.le_of_succ_le hk), ← (piSnocEquiv pType).sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ip _ ↦ ?_
    have hcs : (fun q : Fin k ↦ (piSnocEquiv pType) (ip, s) q.castSucc) = ip :=
      funext fun q ↦ piSnocEquiv_castSucc pType ip s q
    have hls : (piSnocEquiv pType) (ip, s) (Fin.last k) = s := piSnocEquiv_last pType ip s
    rw [prefixChain, prefixChain, hcs, hls, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
/-- `ttInnerSeq X Y` equals `∑ i, conj(Y.eval i) * X.eval i` when `rx 0 = 1` and `ry 0 = 1`. -/
theorem ttInnerSeq_eq_sum_conj_mul {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ} [NeZero (rx
    0)] [NeZero (rx (Fin.last d))] [NeZero (ry 0)] [NeZero (ry (Fin.last d))] (X : TTDecomposition
    d n rx ℂ) (Y : TTDecomposition d n ry ℂ) (hrx0 : rx 0 = 1) (hry0 : ry 0 = 1) : ttInnerSeq X Y =
    ∑ i : MultiIndex n, star (Y.eval i) * X.eval i := by
  rw [ttInnerSeq_def, ttInnerPrefix_eq_sum_prefixChain X Y d le_rfl, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixChain_eq_prefixMat X d le_rfl i, prefixChain_eq_prefixMat Y d le_rfl i]
  let x0 : Fin (rx ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (rx 0)⟩
  let y0 : Fin (ry ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, NeZero.pos (ry 0)⟩
  have hrx0' : rx ⟨0, Nat.zero_lt_succ d⟩ = 1 := hrx0
  have hry0' : ry ⟨0, Nat.zero_lt_succ d⟩ = 1 := hry0
  rw [Matrix.mul_apply, Finset.sum_eq_single x0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y0]
    · have h00 : ttInnerPrefix X Y 0 (Nat.zero_le d) y0 x0 = 1 := rfl
      rw [h00, mul_one, Matrix.conjTranspose_apply]; dsimp only [x0, y0]
      rw [← TTDecomposition.eval_def, ← TTDecomposition.eval_def]
    · exact fun α _ hne ↦ False.elim (hne (Fin.ext (by have := α.2; omega)))
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ y0))
  · exact fun β _ hne ↦ False.elim (hne (Fin.ext (by have := β.2; omega)))
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ x0))
/-- Conjugate symmetry `ttInnerSeq Y X = star (ttInnerSeq X Y)` for unit left boundary ranks. -/
theorem ttInnerSeq_symm {d : ℕ} {n : Fin d → ℕ} {rx ry : Fin (d + 1) → ℕ} [NeZero (rx 0)] [NeZero
    (rx (Fin.last d))] [NeZero (ry 0)] [NeZero (ry (Fin.last d))] (X : TTDecomposition d n rx ℂ) (Y
    : TTDecomposition d n ry ℂ) (hrx0 : rx 0 = 1) (hry0 : ry 0 = 1) : ttInnerSeq Y X = star
    (ttInnerSeq X Y) := by
  rw [ttInnerSeq_eq_sum_conj_mul Y X hry0 hrx0, ttInnerSeq_eq_sum_conj_mul X Y hrx0 hry0, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]
/-- Entries of `Vᴴ * V` coincide with sequential TT inner products `ttInnerSeq`. -/
theorem TTFactorMatrix.gramMatrix_apply_eq_ttInnerSeq {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {b : Fin r →
    Fin (d + 1) → ℕ} [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))] (F : TTFactorMatrix d n
    r b) (hb0 : ∀ j, b j 0 = 1) (j₁ j₂ : Fin r) : ((F.toFactorMatrix)ᴴ * F.toFactorMatrix) j₁ j₂ =
    ttInnerSeq (F.cols j₂) (F.cols j₁) := by
  rw [ttInnerSeq_eq_sum_conj_mul (F.cols j₂) (F.cols j₁) (hb0 j₂) (hb0 j₁), Matrix.mul_apply]; rfl

/-! ### 3. Matrix Product Operators (`TensorTrain.TTOperator`) Extensions -/

/-- Total scalar degrees of freedom `∑ k, b_k * n_k * n_k * b_{k + 1}` of an MPO decomposition. -/
def mpoStorageCount (d : ℕ) (n : Fin d → ℕ) (b : Fin (d + 1) → ℕ) : ℕ :=
  ∑ k : Fin d, b k.castSucc * n k * n k * b k.succ

/-- Definitional expansion of `mpoStorageCount`. -/
theorem mpoStorageCount_def (d : ℕ) (n : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    mpoStorageCount d n b = ∑ k : Fin d, b k.castSucc * n k * n k * b k.succ := by rfl

section TTOperatorExtensions

private def fixedCol {d : ℕ} {n : Fin d → ℕ} {b : Fin (d + 1) → ℕ} {R : Type*}
    (H : TTOperator d n n b R) (j : MultiIndex n) : TTDecomposition d n b R where
  cores k α ik β := H.cores k α ik (j k) β

private lemma eval_apply_eq_fixedCol {d : ℕ} {n : Fin d → ℕ} {b : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (H : TTOperator d n n b R) (i j : MultiIndex n) :
    H.eval i j = (fixedCol H j).eval i := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ d),
      H.prefixMat k hk i j = (fixedCol H j).prefixMat k hk i := by
    intro k hk
    induction k with
    | zero => rw [TTOperator.prefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih =>
      rw [TTOperator.prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk)]
      congr 1; ext α β
      rw [TTOperator.slice_apply, TTDecomposition.slice_apply]
      rfl
  rw [TTOperator.eval_def, TTDecomposition.eval_def, hpref d le_rfl]

/-- Full bond-chain sum expansion of `TensorTrain.TTOperator.eval` when `b 0 = 1` and
`b (Fin.last d) = 1`. -/
theorem ttOperator_eval_eq_sum_bondChain {d : ℕ} {n : Fin d → ℕ} {b : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (H : TTOperator d n n b R) (hb0 : b 0 = 1) (hbd : b (Fin.last d) = 1)
    (i j : MultiIndex n) :
    H.eval i j = ∑ γ : (k : Fin (d + 1)) → Fin (b k),
      ∏ k : Fin d, H.cores k (γ k.castSucc) (i k) (j k) (γ k.succ) := by
  rw [eval_apply_eq_fixedCol]
  exact ttEval_eq_sum_bondChain (fixedCol H j) hb0 hbd i

/-- Rank-one separable MPO representing `A_0 ⊗ ⋯ ⊗ A_{d - 1}` as a `TensorTrain.TTOperator` with
unit bond dimensions. -/
def ttOperatorOfSiteOps {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (ops : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R) :
    TTOperator d n n (fun _ ↦ 1) R where
  cores k _ ik jk _ := ops k ik jk

/-- Core entry formula for `ttOperatorOfSiteOps`. -/
@[simp, grind =] theorem cores_ttOperatorOfSiteOps {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    (ops : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (k : Fin d) (α : Fin 1) (ik jk : Fin (n k)) (β : Fin 1) :
    (ttOperatorOfSiteOps ops).cores k α ik jk β = ops k ik jk := by rfl

/-- Evaluating `ttOperatorOfSiteOps ops` yields `∏ k, ops k (i k) (j k)`. -/
@[grind =] theorem eval_ttOperatorOfSiteOps {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (ops : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) R)
    (i j : MultiIndex n) :
    (ttOperatorOfSiteOps ops).eval i j = ∏ k : Fin d, ops k (i k) (j k) := by
  rw [eval_apply_eq_fixedCol]
  have hcol : fixedCol (ttOperatorOfSiteOps ops) j =
      TTDecomposition.ofOuterProd (fun k ik ↦ ops k ik (j k)) := by
    ext k α ik β; simp [fixedCol, ttOperatorOfSiteOps]
  rw [hcol, TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]

/-- Matrix-vector identity `(H.applyTT X).eval = Matrix.of H.eval *ᵥ X.eval` on
`TensorTrain.TTOperator`. -/
theorem ttOperator_eval_applyTT_mulVec {d : ℕ} {m n : Fin d → ℕ}
    {bH bX : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (bH 0)] [NeZero (bH (Fin.last d))] [NeZero (bX 0)] [NeZero (bX (Fin.last d))]
    (H : TTOperator d m n bH R) (X : TTDecomposition d n bX R) :
    (H.applyTT X).eval = Matrix.of H.eval *ᵥ X.eval := by
  ext i
  rw [H.eval_applyTT]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- Matrix-multiplication identity `Matrix.of (H₁.comp H₂).eval = Matrix.of H₁.eval * Matrix.of
H₂.eval` on `TensorTrain.TTOperator`. -/
theorem ttOperator_eval_comp_matrix {d : ℕ} {k m n : Fin d → ℕ}
    {b₁ b₂ : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (b₁ 0)] [NeZero (b₁ (Fin.last d))] [NeZero (b₂ 0)] [NeZero (b₂ (Fin.last d))]
    (H₁ : TTOperator d k m b₁ R) (H₂ : TTOperator d m n b₂ R) :
    Matrix.of (H₁.comp H₂).eval = Matrix.of H₁.eval * Matrix.of H₂.eval := by
  ext i l
  rw [Matrix.of_apply, TTOperator.eval_comp, Matrix.mul_apply]
  simp only [Matrix.of_apply]

end TTOperatorExtensions

/-! ### 4. Single-Site Jump Action, Mixed-Canonical Form, and Shared-Core Contractions -/

section SingleSiteJump

/-- Full matrix `I^{⊗ p} ⊗ A ⊗ I^{⊗ (d-1-p)}` acting as `A` on site `p` and `1` on `q ≠ p`. -/
def singleSiteMatrix {R : Type*} [Zero R] {d : ℕ} (n : Fin d → ℕ) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) : Matrix (MultiIndex n) (MultiIndex n) R :=
  Matrix.of fun i j ↦ if ∀ q ≠ p, i q = j q then A (i p) (j p) else 0
/-- Definitional expansion of `singleSiteMatrix`. -/
theorem singleSiteMatrix_def {R : Type*} [Zero R] {d : ℕ} (n : Fin d → ℕ) (p : Fin d)
    (A : Matrix (Fin (n p)) (Fin (n p)) R) : singleSiteMatrix n p A =
      Matrix.of fun i j ↦ if ∀ q ≠ p, i q = j q then A (i p) (j p) else 0 := by rfl
/-- Entrywise evaluation of `singleSiteMatrix`. -/
@[simp, grind =] theorem singleSiteMatrix_apply {R : Type*} [Zero R] {d : ℕ} (n : Fin d → ℕ)
    (p : Fin d) (A : Matrix (Fin (n p)) (Fin (n p)) R) (i j : MultiIndex n) :
    singleSiteMatrix n p A i j = if ∀ q ≠ p, i q = j q then A (i p) (j p) else 0 := by rfl
/-- Conjugate transpose of `singleSiteMatrix` acts via `Aᴴ` on subsystem `p`. -/
@[simp, grind =] theorem singleSiteMatrix_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {d : ℕ} (n : Fin d → ℕ) (p : Fin d) (A : Matrix (Fin (n p)) (Fin (n p)) R) : (singleSiteMatrix
    n p A)ᴴ = singleSiteMatrix n p Aᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, singleSiteMatrix_apply]
  by_cases h : ∀ q ≠ p, i q = j q
  · have h' : ∀ q ≠ p, j q = i q := fun q hq ↦ (h q hq).symm
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h'),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · have h' : ¬ ∀ q ≠ p, j q = i q := fun h' ↦ h fun q hq ↦ (h' q hq).symm
    rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h' hp),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp), star_zero]
/-- Matrix-vector action of `singleSiteMatrix n p A` coincides with `Matrix.modeEndo p A`. -/
theorem singleSiteMatrix_mulVec {R : Type*} [CommSemiring R] {d : ℕ} (n : Fin d → ℕ) (p : Fin d) (A
    : Matrix (Fin (n p)) (Fin (n p)) R) (v : MultiIndex n → R) : singleSiteMatrix n p A *ᵥ v =
    Matrix.modeEndo p A v := by
  ext i
  rw [Matrix.mulVec, dotProduct, Matrix.modeEndo_apply,
    ← (Equiv.piSplitAt p (fun q ↦ Fin (n q))).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (fun q : {q : Fin d // q ≠ p} ↦ i q.1)]
  · have hup : (Equiv.piSplitAt p (fun q ↦ Fin (n q))).symm (s, fun q ↦ i q.1) =
        Function.update i p s := by
      ext q; by_cases hq : q = p; · subst hq; simp
      · simp [Equiv.piSplitAt, hq]
    have hall : ∀ q ≠ p, i q = Function.update i p s q := fun q hq ↦ by simp [hq]
    rw [hup, singleSiteMatrix_apply, Function.update_self,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hall)]
  · intro rest _ hne; obtain ⟨⟨q, hqp⟩, hqi⟩ := Function.ne_iff.mp hne
    have hnot : ¬ (∀ r ≠ p, i r = (Equiv.piSplitAt p (fun r ↦ Fin (n r))).symm (s, rest) r) :=
      fun hall ↦ hqi (by simpa [Equiv.piSplitAt, hqp] using (hall q hqp).symm)
    rw [singleSiteMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
/-- Single-core action `X.mapCore p A` evaluates to `singleSiteMatrix n p A *ᵥ X.eval`. -/
theorem eval_mapCore_eq_singleSiteMatrix_mulVec {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d →
    ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))] (X : TTDecomposition d n r R)
    (p : Fin d) (A : Matrix (Fin (n p)) (Fin (n p)) R) : (X.mapCore p A).eval = singleSiteMatrix n
    p A *ᵥ X.eval := by
  rw [X.eval_mapCore p A, singleSiteMatrix_mulVec]
/-- Multiplying two single-site matrices on site `p` multiplies their site matrices. -/
theorem singleSiteMatrix_mul_same {R : Type*} [CommSemiring R] {d : ℕ} (n : Fin d → ℕ) (p : Fin d)
    (A B : Matrix (Fin (n p)) (Fin (n p)) R) : singleSiteMatrix n p A * singleSiteMatrix n p B =
    singleSiteMatrix n p (A * B) := by
  ext i j
  have hv : (singleSiteMatrix n p A * singleSiteMatrix n p B) *ᵥ Pi.single j 1 =
      singleSiteMatrix n p (A * B) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, singleSiteMatrix_mulVec, singleSiteMatrix_mulVec,
      Matrix.modeEndo_modeEndo_same, singleSiteMatrix_mulVec]
  simpa [Matrix.mulVec_single] using congr_fun hv i
/-- Single-site matrices supported on distinct subsystems `p ≠ q` commute. -/
theorem commute_singleSiteMatrix_of_ne {R : Type*} [CommSemiring R] {d : ℕ} (n : Fin d → ℕ) {p q :
    Fin d} (hpq : p ≠ q) (A : Matrix (Fin (n p)) (Fin (n p)) R) (B : Matrix (Fin (n q)) (Fin (n q))
    R) : Commute (singleSiteMatrix n p A) (singleSiteMatrix n q B) := by
  rw [commute_iff_eq]; ext i j
  have hv : (singleSiteMatrix n p A * singleSiteMatrix n q B) *ᵥ Pi.single j 1 =
      (singleSiteMatrix n q B * singleSiteMatrix n p A) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, singleSiteMatrix_mulVec,
      singleSiteMatrix_mulVec, Matrix.modeEndo_modeEndo_comm hpq, ← singleSiteMatrix_mulVec,
      ← singleSiteMatrix_mulVec]
  simpa [Matrix.mulVec_single] using congr_fun hv i
/-- Block TT factor matrix `[L_0 V, …, L_{P-1} V]` of width `P * r` for `P` single-site jumps. -/
def jumpFactorBlock {d P r : ℕ} {n : Fin d → ℕ} {b : Fin r → Fin (d + 1) → ℕ} (site : Fin P → Fin
    d) (op : (m : Fin P) → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (F : TTFactorMatrix d n
    r b) : TTFactorMatrix d n (P * r) (fun mj ↦ b (finProdFinEquiv.symm mj).2) where
  cols mj := (F.cols (finProdFinEquiv.symm mj).2).mapCore
    (site (finProdFinEquiv.symm mj).1) (op (finProdFinEquiv.symm mj).1)
/-- Definitional expansion of `jumpFactorBlock`. -/
theorem jumpFactorBlock_def {d P r : ℕ} {n : Fin d → ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    (site : Fin P → Fin d) (op : (m : Fin P) → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ)
    (F : TTFactorMatrix d n r b) : jumpFactorBlock site op F =
      ⟨fun mj ↦ (F.cols (finProdFinEquiv.symm mj).2).mapCore
        (site (finProdFinEquiv.symm mj).1) (op (finProdFinEquiv.symm mj).1)⟩ := by rfl
/-- Evaluating column `(m, j)` of `jumpFactorBlock` gives `(L_m * F.toFactorMatrix) i j`. -/
@[grind =] theorem toFactorMatrix_jumpFactorBlock_finProdFinEquiv {d P r : ℕ} {n : Fin d → ℕ}
    {b : Fin r → Fin (d + 1) → ℕ} [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))] (site :
    Fin P → Fin d) (op : (m : Fin P) → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (F :
    TTFactorMatrix d n r b) (i : MultiIndex n) (m : Fin P) (j : Fin r) : (jumpFactorBlock site op
    F).toFactorMatrix i (finProdFinEquiv (m, j)) = (singleSiteMatrix n (site m) (op m) *
    F.toFactorMatrix) i j := by
  rw [TTFactorMatrix.toFactorMatrix_apply]
  change ((F.cols (finProdFinEquiv.symm (finProdFinEquiv (m, j))).2).mapCore
    (site (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1)
    (op (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1)).eval i = _
  rw [eval_mapCore_eq_singleSiteMatrix_mulVec]
  change (singleSiteMatrix n (site (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1)
    (op (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1) * F.toFactorMatrix) i
    (finProdFinEquiv.symm (finProdFinEquiv (m, j))).2 = _
  rw [finProdFinEquiv.symm_apply_apply]
/-- Kraus sum identity `W * Wᴴ = ∑ m, L_m * F.toDensityMatrix * L_mᴴ` for `jumpFactorBlock`. -/
theorem jumpFactorBlock_mul_conjTranspose {d P r : ℕ} {n : Fin d → ℕ} {b : Fin r → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))] (site : Fin P → Fin d) (op : (m : Fin P)
    → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (F : TTFactorMatrix d n r b) :
    (jumpFactorBlock site op F).toFactorMatrix * ((jumpFactorBlock site op F).toFactorMatrix)ᴴ = ∑
    m : Fin P, singleSiteMatrix n (site m) (op m) * F.toDensityMatrix * (singleSiteMatrix n (site
    m) (op m))ᴴ := by
  ext i i'
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hassoc : singleSiteMatrix n (site m) (op m) * F.toDensityMatrix *
        (singleSiteMatrix n (site m) (op m))ᴴ =
      (singleSiteMatrix n (site m) (op m) * F.toFactorMatrix) *
        (singleSiteMatrix n (site m) (op m) * F.toFactorMatrix)ᴴ := by
    rw [TTFactorMatrix.toDensityMatrix_def, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      toFactorMatrix_jumpFactorBlock_finProdFinEquiv,
      toFactorMatrix_jumpFactorBlock_finProdFinEquiv]

end SingleSiteJump

section MixedCanonicalAndSharedContractions
variable {d : ℕ} {n : Fin d → ℕ}
/-- Left-orthogonality condition `∑ s, (X.slice k s)ᴴ * X.slice k s = 1` on TT core `k`. -/
def IsLeftOrthoCore {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (k : Fin d) : Prop := ∑ s : Fin (n k), (X.slice k s)ᴴ * X.slice k s = 1
/-- Definitional expansion of `IsLeftOrthoCore`. -/
theorem isLeftOrthoCore_def {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (k : Fin d) : IsLeftOrthoCore X k ↔ ∑ s : Fin (n k), (X.slice k s)ᴴ * X.slice k s = 1 :=
  Iff.rfl
/-- Simplification equivalence for `IsLeftOrthoCore`. -/
@[simp, grind =] theorem isLeftOrthoCore_iff {b : Fin (d + 1) → ℕ} {X : TTDecomposition d n b ℂ} {k
    : Fin d} : IsLeftOrthoCore X k ↔ ∑ s : Fin (n k), (X.slice k s)ᴴ * X.slice k s = 1 := Iff.rfl
/-- Left-orthogonal cores map the identity overlap matrix `1` to `1` under `ttTransferStep`. -/
theorem ttTransferStep_self_eq_one_of_isLeftOrthoCore {b : Fin (d + 1) → ℕ}
    {X : TTDecomposition d n b ℂ} {k : Fin d} (h : IsLeftOrthoCore X k) :
    ttTransferStep (X.slice k) (X.slice k) 1 = 1 := by simpa [ttTransferStep] using h
/-- Right-orthogonality condition `∑ s, X.slice k s * (X.slice k s)ᴴ = 1` on TT core `k`. -/
def IsRightOrthoCore {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (k : Fin d) : Prop := ∑ s : Fin (n k), X.slice k s * (X.slice k s)ᴴ = 1
/-- Definitional expansion of `IsRightOrthoCore`. -/
theorem isRightOrthoCore_def {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (k : Fin d) : IsRightOrthoCore X k ↔ ∑ s : Fin (n k), X.slice k s * (X.slice k s)ᴴ = 1 :=
  Iff.rfl
/-- Simplification equivalence for `IsRightOrthoCore`. -/
@[simp, grind =] theorem isRightOrthoCore_iff {b : Fin (d + 1) → ℕ} {X : TTDecomposition d n b ℂ}
    {k : Fin d} : IsRightOrthoCore X k ↔ ∑ s : Fin (n k), X.slice k s * (X.slice k s)ᴴ = 1 :=
    Iff.rfl
/-- Mixed-canonical form at center `c`: unit boundary bonds, left-ortho `< c`, right-ortho `> c`. -/
def IsMixedCanonical {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (c : Fin d) : Prop :=
  b 0 = 1 ∧ b (Fin.last d) = 1 ∧
    (∀ k : Fin d, k < c → IsLeftOrthoCore X k) ∧ (∀ k : Fin d, c < k → IsRightOrthoCore X k)
/-- Definitional expansion of `IsMixedCanonical`. -/
theorem isMixedCanonical_def {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ) (c : Fin d) :
    IsMixedCanonical X c ↔ b 0 = 1 ∧ b (Fin.last d) = 1 ∧ (∀ k : Fin d, k < c → IsLeftOrthoCore X
    k) ∧ (∀ k : Fin d, c < k → IsRightOrthoCore X k) := Iff.rfl
/-- Simplification equivalence for `IsMixedCanonical`. -/
@[simp, grind =] theorem isMixedCanonical_iff {b : Fin (d + 1) → ℕ} {X : TTDecomposition d n b ℂ}
    {c : Fin d} : IsMixedCanonical X c ↔ b 0 = 1 ∧ b (Fin.last d) = 1 ∧ (∀ k : Fin d, k < c →
    IsLeftOrthoCore X k) ∧ (∀ k : Fin d, c < k → IsRightOrthoCore X k) := Iff.rfl
/-- Bond-dimension profile `(1, 2, 2, 1)` on `3` sites (`Fin 4 → ℕ`). -/
abbrev witnessBond3 (k : Fin 4) : ℕ := if k.1 = 0 ∨ k.1 = 3 then 1 else 2
/-- Non-degenerate 3-qubit GHZ TT with interior bond ranks `2` (`witnessBond3`) at center `1`. -/
def witnessMixedCanonicalFinThree : TTDecomposition 3 (fun _ ↦ 2) witnessBond3 ℂ where
  cores k α s β := match k with
    | ⟨0, _⟩ => if s.1 = β.1 then 1 else 0
    | ⟨1, _⟩ => if α.1 = s.1 ∧ s.1 = β.1 then 1 else 0
    | ⟨2, _⟩ => if α.1 = s.1 then 1 else 0
/-- `witnessMixedCanonicalFinThree` satisfies `IsMixedCanonical` at every site `c : Fin 3`. -/
theorem isMixedCanonical_witnessMixedCanonicalFinThree_all (c : Fin 3) : IsMixedCanonical
    witnessMixedCanonicalFinThree c := by
  have hL0 : IsLeftOrthoCore witnessMixedCanonicalFinThree 0 := by
    rw [isLeftOrthoCore_iff, Fin.sum_univ_two]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TTDecomposition.slice_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [witnessMixedCanonicalFinThree, witnessBond3]
  have hL1 : IsLeftOrthoCore witnessMixedCanonicalFinThree 1 := by
    rw [isLeftOrthoCore_iff, Fin.sum_univ_two]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TTDecomposition.slice_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [witnessMixedCanonicalFinThree, witnessBond3, Fin.sum_univ_two]
  have hR1 : IsRightOrthoCore witnessMixedCanonicalFinThree 1 := by
    rw [isRightOrthoCore_iff, Fin.sum_univ_two]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TTDecomposition.slice_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [witnessMixedCanonicalFinThree, witnessBond3, Fin.sum_univ_two]
  have hR2 : IsRightOrthoCore witnessMixedCanonicalFinThree 2 := by
    rw [isRightOrthoCore_iff, Fin.sum_univ_two]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      TTDecomposition.slice_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [witnessMixedCanonicalFinThree, witnessBond3]
  refine ⟨rfl, rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · fin_cases k; · exact hL0
    · exact hL1
    · exact False.elim (by change 2 < c.1 at hk; have := c.2; omega)
  · fin_cases k; · exact False.elim (by change c.1 < 0 at hk; omega)
    · exact hR1
    · exact hR2
/-- `witnessMixedCanonicalFinThree` is mixed-canonical at center `1 : Fin 3` and nonzero. -/
theorem isMixedCanonical_witnessMixedCanonicalFinThree : IsMixedCanonical
    witnessMixedCanonicalFinThree 1 ∧ witnessMixedCanonicalFinThree.eval ≠ 0 := by
  refine ⟨isMixedCanonical_witnessMixedCanonicalFinThree_all 1, fun h0 ↦ ?_⟩
  have hval : witnessMixedCanonicalFinThree.eval (fun _ ↦ 0) = 1 := by
    rw [TTDecomposition.eval_def]
    simp only [TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply,
      TTDecomposition.slice_apply, witnessMixedCanonicalFinThree]
    simp [witnessBond3, Fin.sum_univ_two]
  rw [h0] at hval; exact one_ne_zero hval.symm
/-- Right-to-left transfer-matrix suffix contraction across sites `k, …, d - 1` of `X` and `Y`. -/
def ttInnerSuffix {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (rx ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (ry ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ :=
  if hlt : k < d then
    ∑ s : Fin (n ⟨k, hlt⟩),
      X.slice ⟨k, hlt⟩ s * ttInnerSuffix X Y (k + 1) hlt * (Y.slice ⟨k, hlt⟩ s)ᴴ
  else Matrix.of fun α β ↦ if α.1 = 0 ∧ β.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega
/-- Boundary value `k = d` of `ttInnerSuffix`. -/
@[simp, grind =] theorem ttInnerSuffix_last {rx ry : Fin (d + 1) → ℕ} (X : TTDecomposition d n rx
    ℂ) (Y : TTDecomposition d n ry ℂ) : ttInnerSuffix X Y d le_rfl = Matrix.of fun α β ↦ if α.1 = 0
    ∧ β.1 = 0 then 1 else 0 := by
  rw [ttInnerSuffix]; simp
/-- Backward step equation of `ttInnerSuffix` for `k < d`. -/
theorem ttInnerSuffix_eq_sum {rx ry : Fin (d + 1) → ℕ} (X : TTDecomposition d n rx ℂ) (Y :
    TTDecomposition d n ry ℂ) (k : ℕ) (hk : k < d) : ttInnerSuffix X Y k hk.le = ∑ s : Fin (n ⟨k,
    hk⟩), X.slice ⟨k, hk⟩ s * ttInnerSuffix X Y (k + 1) hk * (Y.slice ⟨k, hk⟩ s)ᴴ := by
  rw [ttInnerSuffix]; simp [hk]
private lemma ttInnerPrefix_eq_of_slice_eq {rx ry : Fin (d + 1) → ℕ} {X₁ X₂ : TTDecomposition d n
    rx ℂ} {Y₁ Y₂ : TTDecomposition d n ry ℂ} (k : ℕ) (hk : k ≤ d) (hX : ∀ m : Fin d, m.1 < k →
    X₁.slice m = X₂.slice m) (hY : ∀ m : Fin d, m.1 < k → Y₁.slice m = Y₂.slice m) : ttInnerPrefix
    X₁ Y₁ k hk = ttInnerPrefix X₂ Y₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ttInnerPrefix_succ, ttInnerPrefix_succ,
      ih (Nat.le_of_succ_le hk) (fun m hm ↦ hX m (Nat.lt_succ_of_lt hm))
        (fun m hm ↦ hY m (Nat.lt_succ_of_lt hm)),
      hX ⟨k, hk⟩ (Nat.lt_succ_self k), hY ⟨k, hk⟩ (Nat.lt_succ_self k)]
private lemma ttInnerSuffix_eq_of_slice_eq {rx ry : Fin (d + 1) → ℕ} {X₁ X₂ : TTDecomposition d n
    rx ℂ} {Y₁ Y₂ : TTDecomposition d n ry ℂ} (k : ℕ) (hk : k ≤ d) (hX : ∀ m : Fin d, k ≤ m.1 →
    X₁.slice m = X₂.slice m) (hY : ∀ m : Fin d, k ≤ m.1 → Y₁.slice m = Y₂.slice m) : ttInnerSuffix
    X₁ Y₁ k hk = ttInnerSuffix X₂ Y₂ k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero => have hkd : k = d := by omega
            subst k; simp
  | succ m ih =>
    have hlt : k < d := by omega
    rw [ttInnerSuffix_eq_sum X₁ Y₁ k hlt, ttInnerSuffix_eq_sum X₂ Y₂ k hlt,
      ih (k + 1) hlt (fun q hq ↦ hX q (Nat.le_of_succ_le hq))
        (fun q hq ↦ hY q (Nat.le_of_succ_le hq)) (by omega),
      hX ⟨k, hlt⟩ le_rfl, hY ⟨k, hlt⟩ le_rfl]
private lemma ttInnerPrefix_self_eq_one {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ) (hb0 :
    b 0 = 1) (k : ℕ) (hk : k ≤ d) (hL : ∀ m : Fin d, m.1 < k → IsLeftOrthoCore X m) : ttInnerPrefix
    X X k hk = 1 := by
  induction k with
  | zero =>
    ext α β; have hb0' : b ⟨0, Nat.zero_lt_succ d⟩ = 1 := hb0
    have hα : α.1 = 0 := by have := α.2; omega
    have hβ : β.1 = 0 := by have := β.2; omega
    have hαβ : α = β := Fin.ext (hα.trans hβ.symm)
    rw [hαβ, Matrix.one_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)]
    change (if β.1 = 0 ∧ β.1 = 0 then (1 : ℂ) else 0) = 1; simp [hβ]
  | succ k ih =>
    change ttTransferStep (X.slice ⟨k, hk⟩) (X.slice ⟨k, hk⟩)
      (ttInnerPrefix X X k (Nat.le_of_succ_le hk)) = 1
    rw [ih (Nat.le_of_succ_le hk) (fun m hm ↦ hL m (Nat.lt_succ_of_lt hm))]
    exact ttTransferStep_self_eq_one_of_isLeftOrthoCore (hL ⟨k, hk⟩ (Nat.lt_succ_self k))
private lemma ttInnerSuffix_self_eq_one {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ) (hbd :
    b (Fin.last d) = 1) (k : ℕ) (hk : k ≤ d) (hR : ∀ m : Fin d, k ≤ m.1 → IsRightOrthoCore X m) :
    ttInnerSuffix X X k hk = 1 := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst k; ext α β; have hbd' : b ⟨d, Nat.lt_succ_self d⟩ = 1 := hbd
    have hα : α.1 = 0 := by have := α.2; omega
    have hβ : β.1 = 0 := by have := β.2; omega
    have hαβ : α = β := Fin.ext (hα.trans hβ.symm)
    rw [hαβ, ttInnerSuffix_last, Matrix.one_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)]
    change (if β.1 = 0 ∧ β.1 = 0 then (1 : ℂ) else 0) = 1; simp [hβ]
  | succ m ih =>
    have hlt : k < d := by omega
    rw [ttInnerSuffix_eq_sum X X k hlt,
      ih (k + 1) hlt (fun q hq ↦ hR q (Nat.le_of_succ_le hq)) (by omega)]
    simpa using hR ⟨k, hlt⟩ le_rfl
/-- Split contraction identity `ttInnerSeq X Y = \mathrm{tr}(P_k * Q_k)` for unit right bonds. -/
theorem ttInnerSeq_eq_trace_prefix_mul_suffix {rx ry : Fin (d + 1) → ℕ} [NeZero (rx (Fin.last d))]
    [NeZero (ry (Fin.last d))] (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ) (hrxd
    : rx (Fin.last d) = 1) (hryd : ry (Fin.last d) = 1) (k : ℕ) (hk : k ≤ d) : ttInnerSeq X Y =
    (ttInnerPrefix X Y k hk * ttInnerSuffix X Y k hk).trace := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst k
    have hrxd' : rx ⟨d, Nat.lt_succ_self d⟩ = 1 := hrxd
    have hryd' : ry ⟨d, Nat.lt_succ_self d⟩ = 1 := hryd
    let x0 : Fin (rx ⟨d, Nat.lt_succ_self d⟩) := ⟨0, NeZero.pos (rx (Fin.last d))⟩
    let y0 : Fin (ry ⟨d, Nat.lt_succ_self d⟩) := ⟨0, NeZero.pos (ry (Fin.last d))⟩
    rw [Matrix.trace, Finset.sum_eq_single y0
      (fun α _ hne ↦ False.elim (hne (Fin.ext (by have := α.2; omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x0
      (fun β _ hne ↦ False.elim (hne (Fin.ext (by have := β.2; omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [ttInnerSeq_def, x0, y0]
  | succ m ih =>
    have hlt : k < d := by omega
    rw [ih (k + 1) hlt (by omega), ttInnerPrefix_succ, ttInnerSuffix_eq_sum X Y k hlt,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc (((Y.slice ⟨k, hlt⟩ s)ᴴ * ttInnerPrefix X Y k hlt.le * X.slice ⟨k, hlt⟩ s) *
          ttInnerSuffix X Y (k + 1) hlt).trace
      _ = ((Y.slice ⟨k, hlt⟩ s)ᴴ * (ttInnerPrefix X Y k hlt.le * X.slice ⟨k, hlt⟩ s *
            ttInnerSuffix X Y (k + 1) hlt)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ttInnerPrefix X Y k hlt.le * X.slice ⟨k, hlt⟩ s *
            ttInnerSuffix X Y (k + 1) hlt) * (Y.slice ⟨k, hlt⟩ s)ᴴ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (ttInnerPrefix X Y k hlt.le * (X.slice ⟨k, hlt⟩ s * ttInnerSuffix X Y (k + 1) hlt *
            (Y.slice ⟨k, hlt⟩ s)ᴴ)).trace := by simp only [Matrix.mul_assoc]
/-- Squared norm of a mixed-canonical TT equals the center-core squared Frobenius norm. -/
theorem norm_sq_eval_eq_center_core_of_isMixedCanonical {b : Fin (d + 1) → ℕ} [NeZero (b 0)]
    [NeZero (b (Fin.last d))] (X : TTDecomposition d n b ℂ) {c : Fin d} (hX : IsMixedCanonical X c)
    : ∑ i : MultiIndex n, ‖X.eval i‖ ^ 2 = ∑ α : Fin (b c.castSucc), ∑ s : Fin (n c), ∑ β : Fin (b
    c.succ), ‖X.cores c α s β‖ ^ 2 := by
  obtain ⟨hb0, hbd, hL, hR⟩ := hX
  have hseq := ttInnerSeq_eq_sum_conj_mul X X hb0 hb0
  have htr := ttInnerSeq_eq_trace_prefix_mul_suffix X X hbd hbd (c.1 + 1) c.2
  rw [ttInnerSuffix_self_eq_one X hbd (c.1 + 1) c.2 (fun m hm ↦ hR m (Fin.lt_def.mpr hm)),
    Matrix.mul_one, ttInnerPrefix_succ,
    ttInnerPrefix_self_eq_one X hb0 c.1 c.2.le (fun m hm ↦ hL m (Fin.lt_def.mpr hm))] at htr
  simp only [Matrix.mul_one] at htr
  have h1 : (∑ i : MultiIndex n, ((‖X.eval i‖ ^ 2 : ℝ) : ℂ)) =
      ∑ α : Fin (b c.castSucc), ∑ s : Fin (n c), ∑ β : Fin (b c.succ),
        ((‖X.cores c α s β‖ ^ 2 : ℝ) : ℂ) := by
    calc (∑ i : MultiIndex n, ((‖X.eval i‖ ^ 2 : ℝ) : ℂ))
      _ = ttInnerSeq X X := by
          rw [hseq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = (∑ s : Fin (n c), (X.slice c s)ᴴ * X.slice c s).trace := htr
      _ = ∑ α : Fin (b c.castSucc), ∑ s : Fin (n c), ∑ β : Fin (b c.succ),
            ((‖X.cores c α s β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.trace_sum]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            TTDecomposition.slice_apply]
          simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (b ⟨c.1 + 1, _⟩)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun β _ ↦ ?_
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h1
/-- Local transfer-matrix propagation across sites `a, …, m - 1` starting from `P` at bond `a`. -/
def ttLocalTransfer {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (a m : ℕ) (ham : a ≤ m) (hm : m ≤ d)
    (P : Matrix (Fin (ry ⟨a, Nat.lt_succ_of_le (ham.trans hm)⟩))
      (Fin (rx ⟨a, Nat.lt_succ_of_le (ham.trans hm)⟩)) ℂ) :
    Matrix (Fin (ry ⟨m, Nat.lt_succ_of_le hm⟩)) (Fin (rx ⟨m, Nat.lt_succ_of_le hm⟩)) ℂ :=
  if hlt : a < m then
    ttLocalTransfer X Y (a + 1) m hlt hm
      (ttTransferStep (X.slice ⟨a, Nat.lt_of_lt_of_le hlt hm⟩)
        (Y.slice ⟨a, Nat.lt_of_lt_of_le hlt hm⟩) P)
  else Matrix.of fun α β ↦
      P (Fin.cast (congr_arg ry (Fin.ext (by dsimp; omega))) α)
        (Fin.cast (congr_arg rx (Fin.ext (by dsimp; omega))) β)
termination_by m - a
decreasing_by omega
/-- Zero-step base equation `a = m` of `ttLocalTransfer`. -/
@[simp, grind =] theorem ttLocalTransfer_self {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (m : ℕ) (hm : m ≤ d)
    (P : Matrix (Fin (ry ⟨m, Nat.lt_succ_of_le hm⟩)) (Fin (rx ⟨m, Nat.lt_succ_of_le hm⟩)) ℂ) :
    ttLocalTransfer X Y m m le_rfl hm P = P := by rw [ttLocalTransfer]; ext α β; simp
/-- Forward step equation of `ttLocalTransfer` for `a < m`. -/
theorem ttLocalTransfer_step {rx ry : Fin (d + 1) → ℕ}
    (X : TTDecomposition d n rx ℂ) (Y : TTDecomposition d n ry ℂ)
    (a m : ℕ) (hlt : a < m) (hm : m ≤ d)
    (P : Matrix (Fin (ry ⟨a, Nat.lt_succ_of_le (hlt.le.trans hm)⟩))
      (Fin (rx ⟨a, Nat.lt_succ_of_le (hlt.le.trans hm)⟩)) ℂ) :
    ttLocalTransfer X Y a m hlt.le hm P = ttLocalTransfer X Y (a + 1) m hlt hm
      (ttTransferStep (X.slice ⟨a, Nat.lt_of_lt_of_le hlt hm⟩)
        (Y.slice ⟨a, Nat.lt_of_lt_of_le hlt hm⟩) P) := by rw [ttLocalTransfer]; simp [hlt]
private lemma ttInnerPrefix_eq_ttLocalTransfer {rx ry : Fin (d + 1) → ℕ} (X : TTDecomposition d n
    rx ℂ) (Y : TTDecomposition d n ry ℂ) (a m : ℕ) (ham : a ≤ m) (hm : m ≤ d) : ttInnerPrefix X Y m
    hm = ttLocalTransfer X Y a m ham hm (ttInnerPrefix X Y a (ham.trans hm)) := by
  generalize hn : m - a = len
  induction len generalizing a with
  | zero => have ham' : a = m := by omega
            subst a; simp
  | succ len ih =>
    have hlt : a < m := by omega
    rw [ttLocalTransfer_step X Y a m hlt hm]; exact ih (a + 1) hlt (by omega)
/-- For mixed-canonical `X` at `c` (`j ≤ c ≤ k`), `ttInnerSeq` localizes to sites `j, …, k`. -/
theorem ttInnerSeq_mapCore_eq_localTransfer {b : Fin (d + 1) → ℕ} [NeZero (b (Fin.last d))]
    (X : TTDecomposition d n b ℂ) {c j k : Fin d} (hX : IsMixedCanonical X c) (hjc : j ≤ c)
    (hck : c ≤ k) (Lj : Matrix (Fin (n j)) (Fin (n j)) ℂ) (Lk : Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ttInnerSeq (X.mapCore j Lj) (X.mapCore k Lk) = (ttLocalTransfer (X.mapCore j Lj)
      (X.mapCore k Lk) j.1 (k.1 + 1)
      (Nat.le_succ_of_le (Fin.le_def.mp (hjc.trans hck))) k.2 1).trace := by
  obtain ⟨hb0, hbd, hL, hR⟩ := hX
  have hjk : j.1 ≤ k.1 := Fin.le_def.mp (hjc.trans hck)
  rw [ttInnerSeq_eq_trace_prefix_mul_suffix _ _ hbd hbd (k.1 + 1) k.2]
  have hsuf : ttInnerSuffix (X.mapCore j Lj) (X.mapCore k Lk) (k.1 + 1) k.2 = 1 := by
    rw [ttInnerSuffix_eq_of_slice_eq (X₂ := X) (Y₂ := X) (k.1 + 1) k.2
      (fun m hm ↦ by ext s α β; rw [X.slice_mapCore_ne (by intro h; subst h; omega)])
      (fun m hm ↦ by ext s α β; rw [X.slice_mapCore_ne (by intro h; subst h; omega)])]
    exact ttInnerSuffix_self_eq_one X hbd (k.1 + 1) k.2 fun m hm ↦
      hR m (lt_of_le_of_lt hck (Fin.lt_def.mpr hm))
  have hpref : ttInnerPrefix (X.mapCore j Lj) (X.mapCore k Lk) j.1 j.2.le = 1 := by
    rw [ttInnerPrefix_eq_of_slice_eq (X₂ := X) (Y₂ := X) j.1 j.2.le
      (fun m hm ↦ by ext s α β; rw [X.slice_mapCore_ne (by intro h; subst h; omega)])
      (fun m hm ↦ by ext s α β; rw [X.slice_mapCore_ne (by intro h; subst h; omega)])]
    exact ttInnerPrefix_self_eq_one X hb0 j.1 j.2.le fun m hm ↦
      hL m (lt_of_lt_of_le (Fin.lt_def.mpr hm) hjc)
  rw [hsuf, Matrix.mul_one,
    ttInnerPrefix_eq_ttLocalTransfer _ _ j.1 (k.1 + 1) (Nat.le_succ_of_le hjk) k.2, hpref]
/-- Partial overlap matrix `P_{j, k}` contracting cores `0, …, k` of `X.mapCore j Lj` and `X`. -/
def sharedPartialOverlap {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (j : Fin d) (Lj : Matrix (Fin (n j)) (Fin (n j)) ℂ) (k : Fin d) :
    Matrix (Fin (b ⟨k.1 + 1, Nat.lt_succ_of_le k.2⟩))
      (Fin (b ⟨k.1 + 1, Nat.lt_succ_of_le k.2⟩)) ℂ :=
  ttInnerPrefix (X.mapCore j Lj) X (k.1 + 1) k.2
/-- Definitional expansion of `sharedPartialOverlap`. -/
theorem sharedPartialOverlap_def {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (j : Fin d) (Lj : Matrix (Fin (n j)) (Fin (n j)) ℂ) (k : Fin d) :
    sharedPartialOverlap X j Lj k = ttInnerPrefix (X.mapCore j Lj) X (k.1 + 1) k.2 := by rfl
/-- One-step overlap recurrence advancing `sharedPartialOverlap` from `k` to `k + 1` (`j ≤ k`). -/
theorem sharedPartialOverlap_succ_of_le {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ) {j k :
    Fin d} (hjk : j ≤ k) (Lj : Matrix (Fin (n j)) (Fin (n j)) ℂ) (hk1 : k.1 + 1 < d) :
    sharedPartialOverlap X j Lj ⟨k.1 + 1, hk1⟩ = ttTransferStep (X.slice ⟨k.1 + 1, hk1⟩) (X.slice
    ⟨k.1 + 1, hk1⟩) (sharedPartialOverlap X j Lj k) := by
  have hne : (⟨k.1 + 1, hk1⟩ : Fin d) ≠ j := by
    intro h; have hv : k.1 + 1 = j.1 := congr_arg Fin.val h; have := Fin.le_def.mp hjk; omega
  have hs : (X.mapCore j Lj).slice ⟨k.1 + 1, hk1⟩ = X.slice ⟨k.1 + 1, hk1⟩ :=
    funext fun s ↦ X.slice_mapCore_ne hne Lj s
  change ttTransferStep ((X.mapCore j Lj).slice ⟨k.1 + 1, hk1⟩) (X.slice ⟨k.1 + 1, hk1⟩)
    (sharedPartialOverlap X j Lj k) = _
  rw [hs]
/-- For `j ≤ k` and `k' = k + 1`, `ttInnerSeq` is extracted by contracting `P_{j, k}` at `k'`. -/
theorem ttInnerSeq_mapCore_eq_trace_sharedPartialOverlap {b : Fin (d + 1) → ℕ} [NeZero (b (Fin.last
    d))] (X : TTDecomposition d n b ℂ) (hbd : b (Fin.last d) = 1) {j k : Fin d} (hjk : j ≤ k) (hk1
    : k.1 + 1 < d) (hR : ∀ m : Fin d, (⟨k.1 + 1, hk1⟩ : Fin d) < m → IsRightOrthoCore X m) (Lj :
    Matrix (Fin (n j)) (Fin (n j)) ℂ) (Lk : Matrix (Fin (n ⟨k.1 + 1, hk1⟩)) (Fin (n ⟨k.1 + 1,
    hk1⟩)) ℂ) : ttInnerSeq (X.mapCore j Lj) (X.mapCore ⟨k.1 + 1, hk1⟩ Lk) = (ttTransferStep
    (X.slice ⟨k.1 + 1, hk1⟩) ((X.mapCore ⟨k.1 + 1, hk1⟩ Lk).slice ⟨k.1 + 1, hk1⟩)
    (sharedPartialOverlap X j Lj k)).trace := by
  let k' : Fin d := ⟨k.1 + 1, hk1⟩
  have hne : k' ≠ j := by
    intro h; have hv : k.1 + 1 = j.1 := congr_arg Fin.val h; have := Fin.le_def.mp hjk; omega
  rw [ttInnerSeq_eq_trace_prefix_mul_suffix _ _ hbd hbd (k.1 + 2) hk1]
  have hsuf : ttInnerSuffix (X.mapCore j Lj) (X.mapCore k' Lk) (k.1 + 2) hk1 = 1 := by
    rw [ttInnerSuffix_eq_of_slice_eq (X₂ := X) (Y₂ := X) (k.1 + 2) hk1 (fun m hm ↦ by
        ext s α β; rw [X.slice_mapCore_ne (by intro h; subst h; have := Fin.le_def.mp hjk; omega)])
      (fun m hm ↦ by ext s α β; rw [X.slice_mapCore_ne (by
          intro h; have hv : m.1 = k.1 + 1 := congr_arg Fin.val h; omega)])]
    exact ttInnerSuffix_self_eq_one X hbd (k.1 + 2) hk1 fun m hm ↦ hR m (Fin.lt_def.mpr hm)
  have hpref : ttInnerPrefix (X.mapCore j Lj) (X.mapCore k' Lk) (k.1 + 1) k.2 =
      sharedPartialOverlap X j Lj k :=
    ttInnerPrefix_eq_of_slice_eq (k.1 + 1) k.2 (fun _ _ ↦ rfl) fun m hm ↦ by
      ext s α β; rw [X.slice_mapCore_ne (by
        intro h; have hv : m.1 = k.1 + 1 := congr_arg Fin.val h; omega)]
  have hsj : (X.mapCore j Lj).slice k' = X.slice k' := funext fun s ↦ X.slice_mapCore_ne hne Lj s
  rw [hsuf, Matrix.mul_one]
  change (ttTransferStep ((X.mapCore j Lj).slice k') ((X.mapCore k' Lk).slice k')
    (ttInnerPrefix (X.mapCore j Lj) (X.mapCore k' Lk) (k.1 + 1) k.2)).trace = _
  rw [hsj, hpref]
/-- Core triples `(U, C, V)` of a `d`-site TT canonicalization sweep with unit boundary bonds. -/
structure CanonicalSweepData (d : ℕ) (n : Fin d → ℕ) (b : Fin (d + 1) → ℕ) where
  /-- Left-canonicalized cores `U_k`. -/
  U : (k : Fin d) → Fin (b k.castSucc) → Fin (n k) → Fin (b k.succ) → ℂ
  /-- Orthogonality-center cores `C_k`. -/
  C : (k : Fin d) → Fin (b k.castSucc) → Fin (n k) → Fin (b k.succ) → ℂ
  /-- Right-canonicalized cores `V_k`. -/
  V : (k : Fin d) → Fin (b k.castSucc) → Fin (n k) → Fin (b k.succ) → ℂ
  /-- Unit left boundary bond dimension `b 0 = 1`. -/
  hb0 : b 0 = 1
  /-- Unit right boundary bond dimension `b (Fin.last d) = 1`. -/
  hbd : b (Fin.last d) = 1

namespace CanonicalSweepData

/-- The `k`-th sweep TT with cores `U_m` (`m < k`), `C_k` (`m = k`), and `V_m` (`m > k`). -/
def sweepTT {b : Fin (d + 1) → ℕ} (S : CanonicalSweepData d n b) (k : Fin d) : TTDecomposition d n
    b ℂ where
  cores m := if m < k then S.U m else if m = k then S.C m else S.V m
/-- Canonical sweep data `U = C = V = X.cores` associated to any TT with unit boundary bonds. -/
def ofTT {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ)
    (hb0 : b 0 = 1) (hbd : b (Fin.last d) = 1) : CanonicalSweepData d n b :=
  ⟨X.cores, X.cores, X.cores, hb0, hbd⟩
/-- Every sweep TT of `CanonicalSweepData.ofTT X` coincides with `X`. -/
@[simp, grind =] theorem sweepTT_ofTT {b : Fin (d + 1) → ℕ} (X : TTDecomposition d n b ℂ) (hb0 : b
    0 = 1) (hbd : b (Fin.last d) = 1) (k : Fin d) : (ofTT X hb0 hbd).sweepTT k = X := by
  ext m α s β; simp only [sweepTT, ofTT]; split_ifs <;> rfl

end CanonicalSweepData

/-- Gauge-compatibility predicate: `(S.sweepTT k).eval = v` for every site `k : Fin d`. -/
def IsGaugeCompatibleSweep {b : Fin (d + 1) → ℕ} (S : CanonicalSweepData d n b)
    (v : MultiIndex n → ℂ) : Prop :=
  ∀ k : Fin d, @TTDecomposition.eval d n b ℂ _
    ⟨by rw [S.hb0]; exact one_ne_zero⟩ ⟨by rw [S.hbd]; exact one_ne_zero⟩ (S.sweepTT k) = v
/-- Definitional expansion of `IsGaugeCompatibleSweep`. -/
theorem isGaugeCompatibleSweep_def {b : Fin (d + 1) → ℕ} [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (S : CanonicalSweepData d n b) (v : MultiIndex n → ℂ) : IsGaugeCompatibleSweep S v ↔ ∀ k : Fin
    d, (S.sweepTT k).eval = v := Iff.rfl
/-- Simplification equivalence for `IsGaugeCompatibleSweep`. -/
@[simp, grind =] theorem isGaugeCompatibleSweep_iff {b : Fin (d + 1) → ℕ} [NeZero (b 0)] [NeZero (b
    (Fin.last d))] {S : CanonicalSweepData d n b} {v : MultiIndex n → ℂ} : IsGaugeCompatibleSweep S
    v ↔ ∀ k : Fin d, (S.sweepTT k).eval = v := Iff.rfl
/-- Every TT with unit boundary bonds satisfies `IsGaugeCompatibleSweep` via `ofTT`. -/
theorem isGaugeCompatibleSweep_ofTT {b : Fin (d + 1) → ℕ} [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (X : TTDecomposition d n b ℂ) (hb0 : b 0 = 1) (hbd : b (Fin.last d) = 1) :
    IsGaugeCompatibleSweep (CanonicalSweepData.ofTT X hb0 hbd) X.eval :=
  fun k ↦ by rw [CanonicalSweepData.sweepTT_ofTT]
/-- Non-degenerate 3-site mixed-canonical gauge-compatible sweep witness with nonzero eval. -/
theorem exists_mixedCanonical_gaugeCompatibleSweep_finThree :
    let S := CanonicalSweepData.ofTT witnessMixedCanonicalFinThree (by decide) (by decide)
    IsGaugeCompatibleSweep S witnessMixedCanonicalFinThree.eval ∧
      (∀ k : Fin 3, IsMixedCanonical (S.sweepTT k) k) ∧
      witnessMixedCanonicalFinThree.eval ≠ 0 :=
  ⟨isGaugeCompatibleSweep_ofTT witnessMixedCanonicalFinThree (by decide) (by decide),
   fun k ↦ (congr_arg (IsMixedCanonical · k)
     (CanonicalSweepData.sweepTT_ofTT witnessMixedCanonicalFinThree _ _ k)).mpr
       (isMixedCanonical_witnessMixedCanonicalFinThree_all k),
   isMixedCanonical_witnessMixedCanonicalFinThree.2⟩
/-- Bond profile `1` at `k = 0, d` and `2 * b k` at interior bonds `0 < k < d`. -/
def doubleInteriorRank (b : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = d then 1 else 2 * b k
/-- Left boundary bond dimension of `doubleInteriorRank` is `1`. -/
@[simp, grind =] theorem doubleInteriorRank_zero (b : Fin (d + 1) → ℕ) :
    doubleInteriorRank b 0 = 1 := by simp [doubleInteriorRank]
/-- Right boundary bond dimension of `doubleInteriorRank` is `1`. -/
@[simp, grind =] theorem doubleInteriorRank_last (b : Fin (d + 1) → ℕ) :
    doubleInteriorRank b (Fin.last d) = 1 := by simp [doubleInteriorRank]
/-- Interior bond dimensions of `doubleInteriorRank` equal `2 * b k` for `0 < k < d`. -/
theorem doubleInteriorRank_interior (b : Fin (d + 1) → ℕ) {k : Fin (d + 1)} (hk0 : 0 < k.1) (hkd :
    k.1 < d) : doubleInteriorRank b k = 2 * b k := by
  simp [doubleInteriorRank, Nat.ne_of_gt hk0, Nat.ne_of_lt hkd]
instance instNeZeroDoubleInteriorRankZero (b : Fin (d + 1) → ℕ) :
    NeZero (doubleInteriorRank b 0) := ⟨by simp⟩
instance instNeZeroDoubleInteriorRankLast (b : Fin (d + 1) → ℕ) :
    NeZero (doubleInteriorRank b (Fin.last d)) := ⟨by simp⟩
private def sharedJumpCore {P : ℕ} {b : Fin (d + 1) → ℕ}
    (S : CanonicalSweepData d n b) (site : Fin P → Fin d)
    (op : (m : Fin P) → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (c : Fin P → ℂ)
    (k : Fin d) (α : Fin (b k.castSucc)) (s : Fin (n k)) (β : Fin (b k.succ)) : ℂ :=
  ∑ m : Fin P, if h : site m = k then
    c m * ∑ ℓ : Fin (n k),
      op m (Fin.cast (congr_arg n h.symm) s) (Fin.cast (congr_arg n h.symm) ℓ) * S.C k α ℓ β
  else 0
/-- Shared-core TT linear combination for `∑ m, c_m (L_m v)` with interior ranks `2 * b k`. -/
def sharedCoreLinComb {P : ℕ} {b : Fin (d + 1) → ℕ} (S : CanonicalSweepData d n b) (site : Fin P →
    Fin d) (op : (m : Fin P) → Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (c : Fin P → ℂ) (hd
    : 2 ≤ d) : TTDecomposition d n (doubleInteriorRank b) ℂ where
  cores k α s β :=
    if hk0 : k.1 = 0 then
      let α₀ : Fin (b k.castSucc) :=
        ⟨0, by have h : k.castSucc = 0 := Fin.ext hk0; rw [h, S.hb0]; omega⟩
      if hβ : β.1 < b k.succ then sharedJumpCore S site op c k α₀ s ⟨β.1, hβ⟩
      else S.U k α₀ s ⟨β.1 - b k.succ, by
        have := doubleInteriorRank_interior b (k := k.succ) (by simp [hk0]) (by simp [hk0]; omega)
        have := β.2; omega⟩
    else if hkd : k.1 + 1 = d then
      let β₀ : Fin (b k.succ) :=
        ⟨0, by have h : k.succ = Fin.last d := Fin.ext hkd; rw [h, S.hbd]; omega⟩
      if hα : α.1 < b k.castSucc then S.V k ⟨α.1, hα⟩ s β₀
      else sharedJumpCore S site op c k ⟨α.1 - b k.castSucc, by
        have := doubleInteriorRank_interior b (k := k.castSucc) (Nat.pos_of_ne_zero hk0) k.2
        have := α.2; omega⟩ s β₀
    else
      if hα : α.1 < b k.castSucc then
        if hβ : β.1 < b k.succ then S.V k ⟨α.1, hα⟩ s ⟨β.1, hβ⟩ else 0
      else
        let α' : Fin (b k.castSucc) := ⟨α.1 - b k.castSucc, by
          have := doubleInteriorRank_interior b (k := k.castSucc) (Nat.pos_of_ne_zero hk0) k.2
          have := α.2; omega⟩
        if hβ : β.1 < b k.succ then sharedJumpCore S site op c k α' s ⟨β.1, hβ⟩
        else S.U k α' s ⟨β.1 - b k.succ, by
          have := doubleInteriorRank_interior b (k := k.succ) (by simp) (by simp; omega)
          have := β.2; omega⟩
/-- Evaluating `sharedCoreLinComb` yields `∑ m, c m • (singleSiteMatrix n (site m) (op m) *ᵥ v)`. -/
theorem eval_sharedCoreLinComb {P : ℕ} {b : Fin (d + 1) → ℕ} (S : CanonicalSweepData d n b) {v :
    MultiIndex n → ℂ} (hS : IsGaugeCompatibleSweep S v) (site : Fin P → Fin d) (op : (m : Fin P) →
    Matrix (Fin (n (site m))) (Fin (n (site m))) ℂ) (c : Fin P → ℂ) (hd : 2 ≤ d) :
    (sharedCoreLinComb S site op c hd).eval = ∑ m : Fin P, c m • (singleSiteMatrix n (site m) (op
    m) *ᵥ v) := by
  obtain ⟨d', rfl⟩ : ∃ d', d' + 2 = d := ⟨d - 2, by omega⟩
  have hb0_inst : NeZero (b 0) := ⟨by rw [S.hb0]; exact one_ne_zero⟩
  have hbd_inst : NeZero (b (Fin.last (d' + 2))) := ⟨by rw [S.hbd]; exact one_ne_zero⟩
  let Y := sharedCoreLinComb S site op c hd
  let T (m : Fin P) : TTDecomposition (d' + 2) n b ℂ :=
    (S.sweepTT (site m)).mapCore (site m) (op m)
  let UTT : TTDecomposition (d' + 2) n b ℂ := ⟨S.U⟩
  let y0 : Fin (doubleInteriorRank b ⟨0, Nat.zero_lt_succ (d' + 2)⟩) :=
    ⟨0, NeZero.pos (doubleInteriorRank b 0)⟩
  let yd : Fin (doubleInteriorRank b ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩) :=
    ⟨0, NeZero.pos (doubleInteriorRank b (Fin.last (d' + 2)))⟩
  let b0 : Fin (b ⟨0, Nat.zero_lt_succ (d' + 2)⟩) := ⟨0, NeZero.pos (b 0)⟩
  let bd : Fin (b ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩) := ⟨0, NeZero.pos (b (Fin.last (d' + 2)))⟩
  have hT_pref (m : Fin P) (k : ℕ) (hk : k ≤ d' + 2) (hkm : k ≤ (site m).1) (i : MultiIndex n) :
      (T m).prefixMat k hk i = UTT.prefixMat k hk i := by
    induction k with
    | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih =>
      have hlt_m : (⟨k, hk⟩ : Fin (d' + 2)) < site m := Fin.lt_def.mpr hkm
      have hs : (T m).slice ⟨k, hk⟩ (i ⟨k, hk⟩) = UTT.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by
        ext α β; rw [(S.sweepTT (site m)).slice_mapCore_ne (ne_of_lt hlt_m)]
        simp [CanonicalSweepData.sweepTT, UTT, hlt_m]
      rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkm), hs]
  have hT_gt (m : Fin P) (q : Fin (d' + 2)) (hq : site m < q) (α s β) :
      (T m).slice q s α β = S.V q α s β := by
    rw [(S.sweepTT (site m)).slice_mapCore_ne (ne_of_gt hq)]
    simp [CanonicalSweepData.sweepTT, not_lt_of_gt hq, ne_of_gt hq]
  have hW (q : Fin (d' + 2)) (α s β) : sharedJumpCore S site op c q α s β =
      ∑ m : Fin P, if site m = q then c m * (T m).slice q s α β else 0 := by
    rw [sharedJumpCore]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : site m = q
    · subst h; simp only [↓reduceDIte, ↓reduceIte]; congr 1
      rw [show (T m).slice (site m) s =
          ((S.sweepTT (site m)).mapCore (site m) (op m)).slice (site m) s from rfl,
        TTDecomposition.slice_mapCore_same, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [Matrix.smul_apply, CanonicalSweepData.sweepTT]
    · simp [h]
  have step_sum (k : ℕ) (hk : k < d' + 2) (i : MultiIndex n) (P_cond : Fin P → Prop)
      [DecidablePred P_cond] (β : Fin (b ⟨k + 1, Nat.lt_succ_of_le hk⟩))
      (F : Fin (b ⟨k, Nat.lt_succ_of_le hk.le⟩) → Fin P → ℂ)
      (hF : ∀ m, P_cond m → ∀ z,
        F z m = c m * ((T m).prefixMat k hk.le i b0 z * (T m).slice ⟨k, hk⟩ (i ⟨k, hk⟩) z β))
      (hF0 : ∀ m, ¬ P_cond m → ∀ z, F z m = 0) :
      (∑ z, ∑ m : Fin P, F z m) =
        ∑ m : Fin P, if P_cond m then c m * (T m).prefixMat (k + 1) hk i b0 β else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : P_cond m
    · simp only [hm, ↓reduceIte]
      conv_rhs => rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ hF m hm z
    · simp [hm, hF0 m hm]
  let eBond (k : ℕ) (hk0 : 0 < k) (hkd : k < d' + 2) :
      Fin (b ⟨k, Nat.lt_succ_of_le hkd.le⟩) ⊕ Fin (b ⟨k, Nat.lt_succ_of_le hkd.le⟩) ≃
        Fin (doubleInteriorRank b ⟨k, Nat.lt_succ_of_le hkd.le⟩) :=
    finSumFinEquiv.trans (finCongr (by
      rw [doubleInteriorRank_interior b (k := ⟨k, Nat.lt_succ_of_le hkd.le⟩) hk0 hkd]; omega))
  have hinv (k : ℕ) (hk0 : 0 < k) (hkd : k < d' + 2) (i : MultiIndex n) :
      (∀ x, Y.prefixMat k hkd.le i y0 (eBond k hk0 hkd (Sum.inl x)) =
        ∑ m : Fin P, if (site m).1 < k then c m * (T m).prefixMat k hkd.le i b0 x else 0) ∧
      (∀ y, Y.prefixMat k hkd.le i y0 (eBond k hk0 hkd (Sum.inr y)) =
        UTT.prefixMat k hkd.le i b0 y) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0' : k = 0
      · subst hk0'; have hzlt : 0 < d' + 2 := Nat.zero_lt_succ (d' + 1)
        refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
        · rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
            TTDecomposition.slice_apply]
          have hinl : (eBond 1 (by omega) hkd (Sum.inl x)).1 = x.1 := rfl
          have hcore : Y.cores ⟨0, hzlt⟩ y0 (i ⟨0, hzlt⟩) (eBond 1 (by omega) hkd (Sum.inl x)) =
              sharedJumpCore S site op c ⟨0, hzlt⟩ b0 (i ⟨0, hzlt⟩) x := by
            dsimp only [Y, sharedCoreLinComb]; simp only [↓reduceDIte]; split_ifs with h1; · rfl
            · exact False.elim (h1 (by
                change (eBond 1 (by omega) hkd (Sum.inl x)).1 < _; rw [hinl]; exact x.2))
          rw [hcore, hW]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : site m = ⟨0, hzlt⟩
          · have hm1 : (site m).1 < 1 := by simp [hm]
            rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hm), eq_comm,
              ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hm1), TTDecomposition.prefixMat_succ,
              TTDecomposition.prefixMat_zero, Matrix.one_mul]
          · have hm1 : ¬ (site m).1 < 1 := fun h ↦ hm (Fin.ext (by dsimp; omega))
            rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hm hp), eq_comm,
              ite_eq_right_iff.mpr fun hp ↦ False.elim (hm1 hp)]
        · rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
            TTDecomposition.slice_apply, TTDecomposition.prefixMat_succ,
            TTDecomposition.prefixMat_zero, Matrix.one_mul, TTDecomposition.slice_apply]
          have hinr : (eBond 1 (by omega) hkd (Sum.inr y)).1 =
              b ⟨1, Nat.lt_succ_of_le hkd.le⟩ + y.1 := rfl
          dsimp only [Y, sharedCoreLinComb, UTT]; simp only [↓reduceDIte]; split_ifs with h1
          · exfalso; have : (eBond 1 (by omega) hkd (Sum.inr y)).1 <
                b ⟨1, Nat.lt_succ_of_le hkd.le⟩ := h1; omega
          · congr 1; exact Fin.ext (by
              change (eBond 1 (by omega) hkd (Sum.inr y)).1 -
                b ⟨1, Nat.lt_succ_of_le hkd.le⟩ = y.1; omega)
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0'; have hklt : k < d' + 2 := by omega
        have hk_nd : k ≠ d' + 1 := by omega
        obtain ⟨ihL, ihR⟩ := ih hkpos hklt; refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
        · rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
            ← (eBond k hkpos hklt).sum_comp, Fintype.sum_sum_type]
          have hslV (z) : Y.slice ⟨k, hklt⟩ (i ⟨k, hklt⟩) (eBond k hkpos hklt (Sum.inl z))
              (eBond (k + 1) (by omega) hkd (Sum.inl x)) = S.V ⟨k, hklt⟩ z (i ⟨k, hklt⟩) x := by
            rw [TTDecomposition.slice_apply]
            simp [Y, sharedCoreLinComb, hk0', hk_nd, eBond, z.2, x.2]
          have hslW (w) : Y.slice ⟨k, hklt⟩ (i ⟨k, hklt⟩) (eBond k hkpos hklt (Sum.inr w))
              (eBond (k + 1) (by omega) hkd (Sum.inl x)) =
              sharedJumpCore S site op c ⟨k, hklt⟩ w (i ⟨k, hklt⟩) x := by
            rw [TTDecomposition.slice_apply]; simp [Y, sharedCoreLinComb, hk0', hk_nd, eBond, x.2]
          simp_rw [ihL, hslV, Finset.sum_mul, ihR, hslW, hW, Finset.mul_sum]
          rw [step_sum k hklt i (fun m ↦ (site m).1 < k) x
              (fun z m ↦ (if (site m).1 < k then c m * (T m).prefixMat k hklt.le i b0 z else 0) *
                S.V ⟨k, hklt⟩ z (i ⟨k, hklt⟩) x) (fun m hm z ↦ by
                simp only [hm, ↓reduceIte, ← hT_gt m ⟨k, hklt⟩ (Fin.lt_def.mpr hm), mul_assoc])
              (fun m hm z ↦ by simp [hm]), step_sum k hklt i (fun m ↦ site m = ⟨k, hklt⟩) x
              (fun w m ↦ UTT.prefixMat k hklt.le i b0 w *
                (if site m = ⟨k, hklt⟩ then c m * (T m).slice ⟨k, hklt⟩ (i ⟨k, hklt⟩) w x else 0))
              (fun m hm w ↦ by
                simp only [hm, ↓reduceIte, ← hT_pref m k hklt.le (by rw [hm]) i]; ring)
              (fun m hm w ↦ by simp [hm]), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hlt_m : (site m).1 < k
          · have hne_m : site m ≠ ⟨k, hklt⟩ := fun h ↦ by rw [h] at hlt_m; dsimp at hlt_m; omega
            simp [hlt_m, hne_m, Nat.lt_succ_of_lt hlt_m]
          · by_cases heq_m : site m = ⟨k, hklt⟩; · simp [heq_m]
            · have hnot1 : ¬ (site m).1 < k + 1 := fun h ↦ heq_m (Fin.ext (by dsimp; omega))
              simp [hlt_m, heq_m, hnot1]
        · rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
            ← (eBond k hkpos hklt).sum_comp, Fintype.sum_sum_type]
          have htop : (∑ z, Y.prefixMat k hklt.le i y0 (eBond k hkpos hklt (Sum.inl z)) *
              Y.slice ⟨k, hklt⟩ (i ⟨k, hklt⟩) (eBond k hkpos hklt (Sum.inl z))
                (eBond (k + 1) (by omega) hkd (Sum.inr y))) = 0 :=
            Finset.sum_eq_zero fun z _ ↦ by
              rw [TTDecomposition.slice_apply]; simp [Y, sharedCoreLinComb, hk0', hk_nd, eBond, z.2]
          rw [htop, zero_add, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [ihR w, TTDecomposition.slice_apply, TTDecomposition.slice_apply]
          simp [Y, sharedCoreLinComb, UTT, hk0', hk_nd, eBond]
  ext i; have hkpos : 0 < d' + 1 := Nat.succ_pos d'
  have hklt : d' + 1 < d' + 2 := Nat.lt_succ_self (d' + 1)
  obtain ⟨hL, hR⟩ := hinv (d' + 1) hkpos hklt i
  rw [TTDecomposition.eval_def]; change Y.prefixMat (d' + 2) le_rfl i y0 yd = _
  rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
    ← (eBond (d' + 1) hkpos hklt).sum_comp, Fintype.sum_sum_type]
  have hslV (z) : Y.slice ⟨d' + 1, hklt⟩ (i ⟨d' + 1, hklt⟩)
      (eBond (d' + 1) hkpos hklt (Sum.inl z)) yd =
      S.V ⟨d' + 1, hklt⟩ z (i ⟨d' + 1, hklt⟩) bd := by
    rw [TTDecomposition.slice_apply]; simp [Y, sharedCoreLinComb, eBond, bd, z.2]
  have hslW (w) : Y.slice ⟨d' + 1, hklt⟩ (i ⟨d' + 1, hklt⟩)
      (eBond (d' + 1) hkpos hklt (Sum.inr w)) yd =
      sharedJumpCore S site op c ⟨d' + 1, hklt⟩ w (i ⟨d' + 1, hklt⟩) bd := by
    rw [TTDecomposition.slice_apply]; simp [Y, sharedCoreLinComb, eBond, bd]
  simp_rw [hL, hslV, Finset.sum_mul, hR, hslW, hW, Finset.mul_sum]
  rw [step_sum (d' + 1) hklt i (fun m ↦ (site m).1 < d' + 1) bd
      (fun z m ↦ (if (site m).1 < d' + 1 then
          c m * (T m).prefixMat (d' + 1) hklt.le i b0 z else 0) *
        S.V ⟨d' + 1, hklt⟩ z (i ⟨d' + 1, hklt⟩) bd) (fun m hm z ↦ by
        simp only [hm, ↓reduceIte, ← hT_gt m ⟨d' + 1, hklt⟩ (Fin.lt_def.mpr hm), mul_assoc])
      (fun m hm z ↦ by simp [hm]), step_sum (d' + 1) hklt i (fun m ↦ site m = ⟨d' + 1, hklt⟩) bd
      (fun w m ↦ UTT.prefixMat (d' + 1) hklt.le i b0 w * (if site m = ⟨d' + 1, hklt⟩ then
        c m * (T m).slice ⟨d' + 1, hklt⟩ (i ⟨d' + 1, hklt⟩) w bd else 0)) (fun m hm w ↦ by
        simp only [hm, ↓reduceIte, ← hT_pref m (d' + 1) hklt.le (by rw [hm]) i]; ring)
      (fun m hm w ↦ by simp [hm]), ← Finset.sum_add_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hTev : (T m).prefixMat (d' + 2) hklt i b0 bd =
      (singleSiteMatrix n (site m) (op m) *ᵥ v) i := by
    rw [show (T m).prefixMat (d' + 2) hklt i b0 bd = (T m).eval i from
        (TTDecomposition.eval_def (T m) i).symm,
      congr_fun (eval_mapCore_eq_singleSiteMatrix_mulVec (S.sweepTT (site m)) (site m) (op m)) i,
      hS (site m)]
  by_cases hm : (site m).1 < d' + 1
  · have hne : site m ≠ ⟨d' + 1, hklt⟩ := fun h ↦ by rw [h] at hm; dsimp at hm; omega
    simp [hm, hne, hTev]
  · have heq : site m = ⟨d' + 1, hklt⟩ := Fin.ext (by have := (site m).2; dsimp; omega)
    simp [heq, hTev]

end MixedCanonicalAndSharedContractions
end Papers.arxiv_2605_01494
