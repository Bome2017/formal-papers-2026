module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.SchurComplement
import Mathlib.Probability.Moments.Covariance

/-!
# Multivariate Correlation Penalty and Conditional Ordering

Formalizes the three-way partition `(s, r, o)` extension of Linear Operator Causality Analysis
(LOCA) and conditional Granger causality from Cattafesta, Dawson, and Srivastava
(`arXiv:2610.32867v1`), Section "Generalizing to N-dimensional systems" and Appendix D
(`\label{si:ndim}`), under standard Lean axioms.

## Main declarations

- `partitionEquiv`: canonical equivalence `(s ⊕ (r ⊕ o)) ≃ n` for a three-way partition of `n`.
- `condSourceCov`, `condSourceCov2p`: Schur-complement conditional source covariances
  `Σ_{s|(r,o)}` and `Σ_{s|r}`, equivalence with `Matrix.gaussianCondCov`, and block expansion
  `\label{si:eq:sigma_s_given_ro}`.
- `restrictedCoeff`: biased restricted coefficient `A_{rz} + A_{rs} Σ_{sz} Σ_z⁻¹` with normal
  equations and MSPE optimality (`\label{eq:Atilde_rz}`, `\label{si:ares}`).
- `orthSource`, `covMatrix_map_orthSource`, `covMatrix_map_restricted_residual`: orthogonal
  source component `x_s^*` and restricted error covariance `\label{si:eq:Sigma_tilde}`.
- `groupGranger`, `groupPenalty`, `groupLoca_sub_groupGranger`,
  `groupGranger_eq_groupLoca_mul_one_sub_penalty`: trace Granger causality, bias, and `N`-dim
  correlation penalty (`\label{eq:Granger-N-dim-F}`, `\label{eq:bias}`,
  `\label{eq:penalty_Ndim}`).
- `condSourceCov2p_sub_condSourceCov_eq`, `groupGranger_three_le_two`,
  `groupGranger_two_le_groupLoca`: iterative Schur-complement identity and monotonic ordering
  `F^{GC}_{3p} ≤ F^{GC}_{2p} ≤ F^{op}` (`\label{eq:ordering}`,
  `\label{si:two_partition_reduction}`).
- `groupGranger_finOne_isEmpty_eq_scalarLoca_mul_one_sub_pearsonCorr_sq`,
  `groupPenalty_finOne_source_eq_multipleR2`: scalar bivariate and 3-partition reductions
  (`\label{si:scalar_reduction}`).
- `exists_threePartition_strict_ordering_witness`, `exists_unobserved_state_counterexample`:
  strict full-state witness and unobserved-state counterexample (`\label{si:full_state}`).

## Source correspondence

- `main.tex` lines 143–180 (`\label{eq:Atilde_rz}`–`\label{eq:ordering}`).
- `main.tex` lines 359–445 (`\label{si:ndim}`–`\label{si:full_state}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2610_32867

section ThreeWayPartition

/-- Canonical block equivalence `(s ⊕ (r ⊕ o)) ≃ n` induced by three pairwise disjoint `Finset`s
`s`, `r`, `o` covering `Finset.univ`. -/
def partitionEquiv {n : Type*} [Fintype n] [DecidableEq n] (s r o : Finset n)
    (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) : (s ⊕ (r ⊕ o)) ≃ n where
  toFun
    | Sum.inl i => i.1
    | Sum.inr (Sum.inl i) => i.1
    | Sum.inr (Sum.inr i) => i.1
  invFun i :=
    if hs : i ∈ s then Sum.inl ⟨i, hs⟩
    else if hr : i ∈ r then Sum.inr (Sum.inl ⟨i, hr⟩)
    else Sum.inr (Sum.inr ⟨i, by
      have hi : i ∈ s ∪ r ∪ o := hcover.symm ▸ Finset.mem_univ i
      simp only [Finset.mem_union] at hi
      tauto⟩)
  left_inv x := by
    rcases x with i | (i | i)
    · simp [i.2]
    · have his : i.1 ∉ s := Finset.disjoint_right.mp hsr i.2
      simp [his, i.2]
    · have his : i.1 ∉ s := Finset.disjoint_right.mp hso i.2
      have hir : i.1 ∉ r := Finset.disjoint_right.mp hro i.2
      simp [his, hir]
  right_inv i := by
    dsimp
    split_ifs <;> rfl

/-- Evaluation of `partitionEquiv` on the source block `Sum.inl`. -/
@[simp]
theorem partitionEquiv_inl {n : Type*} [Fintype n] [DecidableEq n] {s r o : Finset n}
    (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) (i : s) :
    partitionEquiv s r o hsr hso hro hcover (Sum.inl i) = i.1 := by
  rw [partitionEquiv.eq_1]
  rfl

/-- Evaluation of `partitionEquiv` on the receiver block `Sum.inr ∘ Sum.inl`. -/
@[simp]
theorem partitionEquiv_inr_inl {n : Type*} [Fintype n] [DecidableEq n] {s r o : Finset n}
    (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) (i : r) :
    partitionEquiv s r o hsr hso hro hcover (Sum.inr (Sum.inl i)) = i.1 := by
  rw [partitionEquiv.eq_1]
  rfl

/-- Evaluation of `partitionEquiv` on the conditioning block `Sum.inr ∘ Sum.inr`. -/
@[simp]
theorem partitionEquiv_inr_inr {n : Type*} [Fintype n] [DecidableEq n] {s r o : Finset n}
    (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) (i : o) :
    partitionEquiv s r o hsr hso hro hcover (Sum.inr (Sum.inr i)) = i.1 := by
  rw [partitionEquiv.eq_1]
  rfl

/-- Positive semidefiniteness transfers faithfully across `partitionEquiv`. -/
theorem posSemidef_submatrix_partitionEquiv_iff {n : Type*} [Fintype n] [DecidableEq n]
    {s r o : Finset n} (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) (S : Matrix n n ℝ) :
    let e := partitionEquiv s r o hsr hso hro hcover
    (S.submatrix e e).PosSemidef ↔ S.PosSemidef :=
  Matrix.posSemidef_submatrix_equiv _

/-- Positive definiteness transfers faithfully across `partitionEquiv`. -/
theorem posDef_submatrix_partitionEquiv_iff {n : Type*} [Fintype n] [DecidableEq n]
    {s r o : Finset n} (hsr : Disjoint s r) (hso : Disjoint s o) (hro : Disjoint r o)
    (hcover : s ∪ r ∪ o = Finset.univ) (S : Matrix n n ℝ) :
    let e := partitionEquiv s r o hsr hso hro hcover
    (S.submatrix e e).PosDef ↔ S.PosDef := by
  intro e
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
  have heq : (S.submatrix e e).submatrix e.symm e.symm = S := by
    ext i j
    simp
  rw [← heq]
  exact h.submatrix e.symm.injective

end ThreeWayPartition

section ConditionalCovariance

/-- Conditional source covariance `Σ_{s|(r,o)} = Σ_s - Σ_{sz} Σ_z⁻¹ Σ_{sz}ᵀ` in the canonical
three-way block index `s ⊕ (r ⊕ o)`, defined as a Schur complement. -/
def condSourceCov {s r o : Type*} [Fintype r] [Fintype o] [DecidableEq r] [DecidableEq o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) : Matrix s s ℝ :=
  Matrix.schurComplement (S.submatrix Sum.inl Sum.inl)
    (S.submatrix Sum.inl Sum.inr) (S.submatrix Sum.inr Sum.inr)

/-- Definitional unfolding of `condSourceCov`. -/
theorem condSourceCov_def {s r o : Type*} [Fintype r] [Fintype o] [DecidableEq r] [DecidableEq o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) :
    condSourceCov S = Matrix.schurComplement (S.submatrix Sum.inl Sum.inl)
      (S.submatrix Sum.inl Sum.inr) (S.submatrix Sum.inr Sum.inr) := by
  rw [condSourceCov.eq_1]

/-- Entrywise evaluation of `condSourceCov`. -/
@[simp]
theorem condSourceCov_apply {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) (i j : s) :
    condSourceCov S i j = S (Sum.inl i) (Sum.inl j) -
      (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        (S.submatrix Sum.inl Sum.inr)ᵀ) i j := by
  rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose]
  rfl

/-- For a symmetric covariance matrix with positive-definite retained block `Σ_z`,
`condSourceCov S` coincides with `Matrix.gaussianCondCov S`. -/
theorem condSourceCov_eq_gaussianCondCov {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    condSourceCov S = S.gaussianCondCov := by
  have h21 : (S.submatrix Sum.inl Sum.inr)ᵀ = S.submatrix Sum.inr Sum.inl := by
    ext i j
    exact (hS.apply (Sum.inl j) (Sum.inr i)).symm
  rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, h21,
    Matrix.gaussianCondCov_of_posDef hZ]

/-- Symmetry of `condSourceCov S` when `S` is symmetric. -/
theorem isSymm_condSourceCov {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) :
    (condSourceCov S).IsSymm := by
  rw [condSourceCov_def]
  exact Matrix.isSymm_schurComplement (hS.submatrix Sum.inl) _ (hS.submatrix Sum.inr)

private theorem fromBlocks_submatrix_eq {s r o : Type*}
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm) :
    Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inr)ᴴ (S.submatrix Sum.inr Sum.inr) = S := by
  have h21 : (S.submatrix Sum.inl Sum.inr)ᴴ = S.submatrix Sum.inr Sum.inl := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.submatrix_apply] using
      (hS.apply (Sum.inl j) (Sum.inr i)).symm
  rw [h21]
  ext (i | i) (j | j) <;> rfl

/-- Positive semidefiniteness of `condSourceCov S` when `S` is positive semidefinite and `Σ_z` is
positive definite. -/
theorem posSemidef_condSourceCov {s r o : Type*} [Finite s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.PosSemidef) (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    (condSourceCov S).PosSemidef := by
  rw [condSourceCov_def]
  have hblk : (Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inr)ᴴ (S.submatrix Sum.inr Sum.inr)).PosSemidef := by
    rwa [fromBlocks_submatrix_eq hS.isHermitian.isSymm]
  exact Matrix.posSemidef_schurComplement_of_fromBlocks hblk hZ

/-- Positive definiteness of `condSourceCov S` when `S` is positive definite. -/
theorem posDef_condSourceCov {s r o : Type*} [Finite s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.PosDef) :
    (condSourceCov S).PosDef := by
  rw [condSourceCov_def]
  have hblk : (Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inr)ᴴ (S.submatrix Sum.inr Sum.inr)).PosDef := by
    rwa [fromBlocks_submatrix_eq hS.isHermitian.isSymm]
  exact Matrix.posDef_schurComplement_of_fromBlocks hblk

/-- Explicit block expansion (`\label{si:eq:sigma_s_given_ro}`) of `condSourceCov`:
`Σ_{s|(r,o)} = Σ_s - [Σ_{sr} Σ_{so}] [Σ_{rr} Σ_{ro}; Σ_{or} Σ_{oo}]⁻¹ [Σ_{rs}; Σ_{os}]`. -/
theorem condSourceCov_eq_block {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) :
    condSourceCov S = S.submatrix Sum.inl Sum.inl -
      Matrix.fromCols (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
        (S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)) *
      (Matrix.fromBlocks
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
        (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
        (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)))⁻¹ *
      Matrix.fromRows (S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
        (S.submatrix (Sum.inr ∘ Sum.inr) Sum.inl) := by
  rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose]
  have hSZ : S.submatrix Sum.inl Sum.inr =
      Matrix.fromCols (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
        (S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)) := by
    ext i (j | j) <;> rfl
  have hZ : S.submatrix Sum.inr Sum.inr = Matrix.fromBlocks
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
      (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
      (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)) := by
    ext (i | i) (j | j) <;> rfl
  have hZS : (S.submatrix Sum.inl Sum.inr)ᵀ =
      Matrix.fromRows (S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
        (S.submatrix (Sum.inr ∘ Sum.inr) Sum.inl) := by
    ext (i | i) j
    · simpa [Matrix.transpose_apply] using (hS.apply (Sum.inl j) (Sum.inr (Sum.inl i))).symm
    · simpa [Matrix.transpose_apply] using (hS.apply (Sum.inl j) (Sum.inr (Sum.inr i))).symm
  rw [hZS, hSZ, hZ]

end ConditionalCovariance

section RestrictedModel

/-- Restricted VAR(1) coefficient matrix (`\label{eq:Atilde_rz}`):
`Ã_{rz} = A_{rz} + A_{rs} Σ_{sz} Σ_z⁻¹`. -/
def restrictedCoeff {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o]
    (A_rz : Matrix r (r ⊕ o) ℝ) (A_rs : Matrix r s ℝ)
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ) :
    Matrix r (r ⊕ o) ℝ :=
  A_rz + A_rs * covSZ * covZ⁻¹

/-- Definitional unfolding of `restrictedCoeff`. -/
theorem restrictedCoeff_def {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o]
    (A_rz : Matrix r (r ⊕ o) ℝ) (A_rs : Matrix r s ℝ)
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ) :
    restrictedCoeff A_rz A_rs covSZ covZ = A_rz + A_rs * covSZ * covZ⁻¹ := by
  rw [restrictedCoeff.eq_1]

/-- Entrywise evaluation of `restrictedCoeff`. -/
@[simp]
theorem restrictedCoeff_apply {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o]
    (A_rz : Matrix r (r ⊕ o) ℝ) (A_rs : Matrix r s ℝ)
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ)
    (i : r) (k : r ⊕ o) :
    restrictedCoeff A_rz A_rs covSZ covZ i k =
      A_rz i k + (A_rs * covSZ * covZ⁻¹) i k := by
  rw [restrictedCoeff_def, Matrix.add_apply]

private theorem memLp_fst_sumEquivProd {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype r] [Fintype o] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) 2 P :=
  hX.continuousLinearMap_comp (𝕜 := ℝ)
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ s) (EuclideanSpace ℝ (r ⊕ o))).comp
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := s) (κ := r ⊕ o)).toContinuousLinearMap)

private theorem memLp_snd_sumEquivProd {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype r] [Fintype o] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) 2 P :=
  hX.continuousLinearMap_comp (𝕜 := ℝ)
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ s) (EuclideanSpace ℝ (r ⊕ o))).comp
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := s) (κ := r ⊕ o)).toContinuousLinearMap)

private theorem memLp_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 P) (i : ι) :
    MemLp (fun ω ↦ Y ω i) 2 P := by
  simpa [EuclideanSpace.coe_proj] using
    hY.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private theorem integral_mul_eq_cov_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hf0 : ∫ ω, f ω ∂P = 0) (hg0 : ∫ ω, g ω ∂P = 0) :
    ∫ ω, f ω * g ω ∂P = cov[f, g; P] := by
  rw [covariance_eq_sub hf hg, hf0, hg0]
  simp

private theorem submatrix_inr_inr_covMatrix {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype r] [Fintype o] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} (hX : MemLp X 2 P) :
    (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr =
      TauCeti.covMatrix (P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)) := by
  have hZ := memLp_snd_sumEquivProd hX
  ext i j
  rw [Matrix.submatrix_apply, covMatrix_map_apply hX, covMatrix_map_apply hZ]
  rfl

private theorem toEuclideanLin_add {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_sub {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_mul {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem integral_sum_mul_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : α → ℝ)
    {f : α → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ l, MemLp (f l) 2 P) (hg : MemLp g 2 P)
    (hf0 : ∀ l, ∫ ω, f l ω ∂P = 0) (hg0 : ∫ ω, g ω ∂P = 0) :
    ∫ ω, (∑ l : α, c l * (f l ω * g ω)) ∂P = ∑ l : α, c l * cov[f l, g; P] := by
  have hint : ∀ l : α, Integrable (fun ω ↦ c l * (f l ω * g ω)) P :=
    fun l ↦ ((hf l).integrable_mul hg).const_mul _
  rw [integral_finsetSum _ fun l _ ↦ hint l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_mul_eq_cov_of_mean_zero (hf l) hg (hf0 l) hg0]

private theorem unrestricted_normal_prod_eq {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hX_mean : ∀ j, ∫ ω, X ω j ∂P = 0)
    (hε : MemLp ε_r 2 P) (hε_mean : ∀ i, ∫ ω, ε_r ω i ∂P = 0)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (B : Matrix r (r ⊕ o) ℝ) (i : r) (k : r ⊕ o) :
    ∫ ω, (X_r_next ω i - B.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 i) *
        (EuclideanSpace.sumEquivProd (X ω)).2 k ∂P =
      ((A_rz - B) * (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr +
        A_rs * (TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr) i k := by
  let X_s : Ω → EuclideanSpace ℝ s := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1
  let Z : Ω → EuclideanSpace ℝ (r ⊕ o) := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2
  have hXs_c := fun j ↦ memLp_coord (memLp_fst_sumEquivProd hX) j
  have hZ_c := fun l ↦ memLp_coord (memLp_snd_sumEquivProd hX) l
  have hε_c := fun j ↦ memLp_coord hε j
  have hae : (fun ω ↦ (X_r_next ω i - B.toEuclideanLin (Z ω) i) * Z ω k) =ᵐ[P]
      (fun ω ↦ ((∑ l : r ⊕ o, (A_rz - B) i l * (Z ω l * Z ω k)) +
        (∑ j : s, A_rs i j * (X_s ω j * Z ω k))) + ε_r ω i * Z ω k) := by
    filter_upwards [hmodel] with ω hω
    simp only [hω, X_s, Z, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, add_mul, sub_mul, Finset.sum_mul]
    rw [add_sub_right_comm, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae]
  have hi1 : Integrable (fun ω ↦ ∑ l : r ⊕ o, (A_rz - B) i l * (Z ω l * Z ω k)) P :=
    integrable_finsetSum _ fun l _ ↦ ((hZ_c l).integrable_mul (hZ_c k)).const_mul _
  have hi2 : Integrable (fun ω ↦ ∑ j : s, A_rs i j * (X_s ω j * Z ω k)) P :=
    integrable_finsetSum _ fun j _ ↦ ((hXs_c j).integrable_mul (hZ_c k)).const_mul _
  have hi12 : Integrable (fun ω ↦
      (∑ l : r ⊕ o, (A_rz - B) i l * (Z ω l * Z ω k)) +
      (∑ j : s, A_rs i j * (X_s ω j * Z ω k))) P := hi1.add hi2
  have hi3 : Integrable (fun ω ↦ ε_r ω i * Z ω k) P := (hε_c i).integrable_mul (hZ_c k)
  rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have ht1 := integral_sum_mul_eq (fun l ↦ (A_rz - B) i l) (f := fun l ω ↦ Z ω l)
    (g := fun ω ↦ Z ω k) hZ_c (hZ_c k) (fun l ↦ hX_mean (Sum.inr l)) (hX_mean (Sum.inr k))
  have ht2 := integral_sum_mul_eq (fun j ↦ A_rs i j) (f := fun j ω ↦ X_s ω j)
    (g := fun ω ↦ Z ω k) hXs_c (hZ_c k) (fun j ↦ hX_mean (Sum.inl j)) (hX_mean (Sum.inr k))
  have ht3 : ∫ ω, ε_r ω i * Z ω k ∂P = 0 := by
    rw [integral_mul_eq_cov_of_mean_zero (hε_c i) (hZ_c k) (hε_mean i) (hX_mean (Sum.inr k))]
    exact huncorr i (Sum.inr k)
  have hC : ∀ l : r ⊕ o, cov[fun ω ↦ Z ω l, fun ω ↦ Z ω k; P] =
      (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr l k :=
    fun l ↦ (covMatrix_map_apply hX (Sum.inr l) (Sum.inr k)).symm
  have hCS : ∀ j : s, cov[fun ω ↦ X_s ω j, fun ω ↦ Z ω k; P] =
      (TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr j k :=
    fun j ↦ (covMatrix_map_apply hX (Sum.inl j) (Sum.inr k)).symm
  simp_rw [hC] at ht1; simp_rw [hCS] at ht2
  rw [ht1, ht2, ht3, add_zero, Matrix.add_apply]
  rfl

/-- Normal equations (`\label{si:ares}`): for zero-mean square-integrable variables satisfying
`X_r_next = A_{rz} Z + A_{rs} X_s + ε_r` a.e. with `ε_r` uncorrelated with `X` and `Σ_z` positive
definite, a regression matrix `B` makes `X_r_next - B Z` orthogonal to `Z` iff
`B = restrictedCoeff A_rz A_rs covSZ covZ`. -/
theorem normal_equations_iff {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hX_mean : ∀ j, ∫ ω, X ω j ∂P = 0)
    (hε : MemLp ε_r 2 P) (hε_mean : ∀ i, ∫ ω, ε_r ω i ∂P = 0)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef)
    (B : Matrix r (r ⊕ o) ℝ) :
    (∀ (i : r) (k : r ⊕ o),
        ∫ ω, (X_r_next ω i - B.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 i) *
          (EuclideanSpace.sumEquivProd (X ω)).2 k ∂P = 0) ↔
      B = restrictedCoeff A_rz A_rs ((TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr)
        ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr) := by
  let covSZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr
  let covZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr
  have hdet : IsUnit covZ.det := hcovZ.det_pos.ne'.isUnit
  have hinv : covZ⁻¹ * covZ = 1 := Matrix.nonsing_inv_mul covZ hdet
  have hmul : covZ * covZ⁻¹ = 1 := Matrix.mul_nonsing_inv covZ hdet
  simp_rw [unrestricted_normal_prod_eq hX hX_mean hε hε_mean huncorr hmodel B]
  refine ⟨fun h ↦ ?_, fun hB i k ↦ ?_⟩
  · have h1 : (A_rz + A_rs * covSZ * covZ⁻¹ - B) * covZ = 0 := by
      calc (A_rz + A_rs * covSZ * covZ⁻¹ - B) * covZ
          = (A_rz - B) * covZ + A_rs * covSZ * (covZ⁻¹ * covZ) := by
            simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]; abel
        _ = (A_rz - B) * covZ + A_rs * covSZ := by rw [hinv, Matrix.mul_one]
        _ = 0 := Matrix.ext h
    have h2 := congrArg (· * covZ⁻¹) h1
    rw [Matrix.zero_mul, Matrix.mul_assoc, hmul, Matrix.mul_one] at h2
    rw [restrictedCoeff_def]
    exact (sub_eq_zero.mp h2).symm
  · subst hB
    have hsub : A_rz - restrictedCoeff A_rz A_rs covSZ covZ = -(A_rs * covSZ * covZ⁻¹) := by
      rw [restrictedCoeff_def]; abel
    have hm : (A_rz - restrictedCoeff A_rz A_rs covSZ covZ) * covZ + A_rs * covSZ = 0 := by
      rw [hsub, Matrix.neg_mul, Matrix.mul_assoc, hinv, Matrix.mul_one, neg_add_cancel]
    exact congrFun (congrFun hm i) k

/-- Explicit bias-variance MSPE decomposition (`\label{si:ares}`):
`𝔼‖X_{r,k+1} - B z_k‖² = 𝔼‖X_{r,k+1} - Ã_{rz} z_k‖² + tr((B - Ã_{rz}) Σ_z (B - Ã_{rz})ᵀ)`. -/
theorem mspe_bias_variance_eq {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hX_mean : ∀ j, ∫ ω, X ω j ∂P = 0)
    (hε : MemLp ε_r 2 P) (hε_mean : ∀ i, ∫ ω, ε_r ω i ∂P = 0)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef)
    (B : Matrix r (r ⊕ o) ℝ) :
    let covSZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr
    let covZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr
    let A_tilde := restrictedCoeff A_rz A_rs covSZ covZ
    ∫ ω, ‖X_r_next ω - B.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2‖ ^ 2 ∂P =
      ∫ ω, ‖X_r_next ω - A_tilde.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2‖ ^ 2 ∂P +
        ((B - A_tilde) * covZ * (B - A_tilde)ᵀ).trace := by
  intro covSZ covZ A_tilde
  let Z : Ω → EuclideanSpace ℝ (r ⊕ o) := fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2
  let U : Ω → EuclideanSpace ℝ r := fun ω ↦ X_r_next ω - A_tilde.toEuclideanLin (Z ω)
  let V : Ω → EuclideanSpace ℝ r := fun ω ↦ (A_tilde - B).toEuclideanLin (Z ω)
  have hZ := memLp_snd_sumEquivProd hX
  have hNext : MemLp X_r_next 2 P :=
    (((hZ.continuousLinearMap_comp (𝕜 := ℝ) A_rz.toEuclideanLin.toContinuousLinearMap).add
      ((memLp_fst_sumEquivProd hX).continuousLinearMap_comp (𝕜 := ℝ)
        A_rs.toEuclideanLin.toContinuousLinearMap)).add hε).ae_eq
      (by filter_upwards [hmodel] with ω hω; exact hω.symm)
  have hU : MemLp U 2 P :=
    hNext.sub (hZ.continuousLinearMap_comp (𝕜 := ℝ) A_tilde.toEuclideanLin.toContinuousLinearMap)
  have hV : MemLp V 2 P :=
    hZ.continuousLinearMap_comp (𝕜 := ℝ) (A_tilde - B).toEuclideanLin.toContinuousLinearMap
  have hpt_in : ∀ ω, ⟪U ω, V ω⟫ =
      ∑ i : r, ∑ k : r ⊕ o, (A_tilde - B) i k * (U ω i * Z ω k) := fun ω ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [V, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_ik : ∀ (i : r) (k : r ⊕ o),
      Integrable (fun ω ↦ (A_tilde - B) i k * (U ω i * Z ω k)) P :=
    fun i k ↦ ((memLp_coord hU i).integrable_mul (memLp_coord hZ k)).const_mul _
  have hintUV : Integrable (fun ω ↦ 2 * ⟪U ω, V ω⟫) P := by
    have h1 : Integrable (fun ω ↦ ⟪U ω, V ω⟫) P := by
      simp_rw [hpt_in]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k
    exact h1.const_mul 2
  have hnorm_pt : ∀ ω, ‖X_r_next ω - B.toEuclideanLin (Z ω)‖ ^ 2 =
      ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫ + ‖V ω‖ ^ 2 := fun ω ↦ by
    have hsplit : X_r_next ω - B.toEuclideanLin (Z ω) = U ω + V ω := by
      simp only [U, V, toEuclideanLin_sub]; abel
    rw [hsplit, norm_add_sq_real]
  have hcross : ∫ ω, 2 * ⟪U ω, V ω⟫ ∂P = 0 := by
    have hnorm :=
      (normal_equations_iff hX hX_mean hε hε_mean huncorr hmodel hcovZ A_tilde).mpr rfl
    rw [integral_const_mul]
    simp_rw [hpt_in]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k]
    have hz : ∑ i : r, ∫ ω, ∑ k : r ⊕ o, (A_tilde - B) i k * (U ω i * Z ω k) ∂P = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_finsetSum _ fun k _ ↦ hint_ik i k]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [integral_const_mul]
          change (A_tilde - B) i k *
            ∫ ω, (X_r_next ω i - A_tilde.toEuclideanLin (Z ω) i) * Z ω k ∂P = 0
          rw [hnorm i k, mul_zero]
    rw [hz, mul_zero]
  have hquad : ∫ ω, ‖V ω‖ ^ 2 ∂P = ((B - A_tilde) * covZ * (B - A_tilde)ᵀ).trace := by
    rw [integral_sq_norm_toEuclideanLin_eq_trace hZ (fun k ↦ hX_mean (Sum.inr k)) (A_tilde - B),
      ← submatrix_inr_inr_covMatrix hX]
    have hneg : A_tilde - B = -(B - A_tilde) := by abel
    have hsub_eq : (A_tilde - B) * covZ * (A_tilde - B)ᵀ =
        (B - A_tilde) * covZ * (B - A_tilde)ᵀ := by
      simp only [hneg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact congrArg Matrix.trace hsub_eq
  have hintU : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := hU.norm.integrable_sq
  have hintV : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := hV.norm.integrable_sq
  have hint12 : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫) P := hintU.add hintUV
  calc ∫ ω, ‖X_r_next ω - B.toEuclideanLin (Z ω)‖ ^ 2 ∂P
      = ∫ ω, (‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫) + ‖V ω‖ ^ 2 ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall hnorm_pt)
    _ = ∫ ω, ‖U ω‖ ^ 2 ∂P + ∫ ω, 2 * ⟪U ω, V ω⟫ ∂P + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
        rw [integral_add hint12 hintV, integral_add hintU hintUV]
    _ = ∫ ω, ‖U ω‖ ^ 2 ∂P + ((B - A_tilde) * covZ * (B - A_tilde)ᵀ).trace := by
        rw [hcross, add_zero, hquad]

/-- MSPE optimality (`\label{si:ares}`): `restrictedCoeff` minimizes
`𝔼‖X_{r,k+1} - B z_k‖²` over all coefficient matrices `B : Matrix r (r ⊕ o) ℝ`. -/
theorem isMinOn_mspe_restrictedCoeff {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hX_mean : ∀ j, ∫ ω, X ω j ∂P = 0)
    (hε : MemLp ε_r 2 P) (hε_mean : ∀ i, ∫ ω, ε_r ω i ∂P = 0)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef)
    (B : Matrix r (r ⊕ o) ℝ) :
    let covSZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inl Sum.inr
    let covZ := (TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr
    let A_tilde := restrictedCoeff A_rz A_rs covSZ covZ
    ∫ ω, ‖X_r_next ω - A_tilde.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2‖ ^ 2 ∂P ≤
      ∫ ω, ‖X_r_next ω - B.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2‖ ^ 2 ∂P := by
  intro covSZ covZ A_tilde
  rw [mspe_bias_variance_eq hX hX_mean hε hε_mean huncorr hmodel hcovZ B]
  exact le_add_of_nonneg_right (trace_mul_mul_transpose_nonneg (B - A_tilde) hcovZ.posSemidef)

end RestrictedModel

section OrthogonalResidual

/-- Orthogonalized source component (`\label{si:restricted_covariance}`):
`x_s^* = x_s - Σ_{sz} Σ_z⁻¹ z`. -/
def orthSource {s r o : Type*} [Fintype (r ⊕ o)] [DecidableEq (r ⊕ o)]
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ)
    (x_s : EuclideanSpace ℝ s) (z : EuclideanSpace ℝ (r ⊕ o)) : EuclideanSpace ℝ s :=
  x_s - (covSZ * covZ⁻¹).toEuclideanLin z

/-- Definitional unfolding of `orthSource`. -/
theorem orthSource_def {s r o : Type*} [Fintype (r ⊕ o)] [DecidableEq (r ⊕ o)]
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ)
    (x_s : EuclideanSpace ℝ s) (z : EuclideanSpace ℝ (r ⊕ o)) :
    orthSource covSZ covZ x_s z = x_s - (covSZ * covZ⁻¹).toEuclideanLin z := by
  rw [orthSource.eq_1]

/-- Entrywise evaluation of `orthSource`. -/
@[simp]
theorem orthSource_apply {s r o : Type*} [Fintype (r ⊕ o)] [DecidableEq (r ⊕ o)]
    (covSZ : Matrix s (r ⊕ o) ℝ) (covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ)
    (x_s : EuclideanSpace ℝ s) (z : EuclideanSpace ℝ (r ⊕ o)) (j : s) :
    orthSource covSZ covZ x_s z j = x_s j - ((covSZ * covZ⁻¹).toEuclideanLin z) j := by
  rw [orthSource_def]; rfl

/-- Restricted residual decomposition (`\label{si:restricted_covariance}`):
`X_{r,k+1} - Ã_{rz} z_k = A_{rs} x_{s,k}^* + ε_{r,k}` a.e. -/
theorem multivariate_restricted_residual_ae_eq {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {covSZ : Matrix s (r ⊕ o) ℝ} {covZ : Matrix (r ⊕ o) (r ⊕ o) ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω) :
    (fun ω ↦ X_r_next ω -
        (restrictedCoeff A_rz A_rs covSZ covZ).toEuclideanLin
          (EuclideanSpace.sumEquivProd (X ω)).2) =ᵐ[P]
      (fun ω ↦ A_rs.toEuclideanLin
          (orthSource covSZ covZ (EuclideanSpace.sumEquivProd (X ω)).1
            (EuclideanSpace.sumEquivProd (X ω)).2) + ε_r ω) := by
  filter_upwards [hmodel] with ω hω
  rw [hω, restrictedCoeff_def, orthSource_def, map_sub, toEuclideanLin_add, Matrix.mul_assoc,
    toEuclideanLin_mul]
  abel

private theorem covMatrix_map_toEuclideanLin {Ω m n : Type*} [MeasurableSpace Ω]
    [Finite m] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix m n ℝ)
    {Y : Ω → EuclideanSpace ℝ n} (hY : MemLp Y 2 P) :
    TauCeti.covMatrix (P.map (fun ω ↦ A.toEuclideanLin (Y ω))) =
      A * TauCeti.covMatrix (P.map Y) * Aᵀ := by
  classical
  let : Fintype m := Fintype.ofFinite m
  have hAY : MemLp (fun ω ↦ A.toEuclideanLin (Y ω)) 2 P :=
    hY.continuousLinearMap_comp (𝕜 := ℝ) A.toEuclideanLin.toContinuousLinearMap
  have hYc := fun k ↦ memLp_coord hY k
  ext i j
  rw [covMatrix_map_apply hAY i j]
  have hc : ∀ (r : m), (fun ω ↦ A.toEuclideanLin (Y ω) r) = fun ω ↦ ∑ k : n, A r k * Y ω k :=
    fun r ↦ by ext ω; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hc i, hc j, covariance_fun_sum_fun_sum (fun k ↦ (hYc k).const_mul _)
    (fun l ↦ (hYc l).const_mul _)]
  have hi : ∀ k l : n, cov[fun ω ↦ A i k * Y ω k, fun ω ↦ A j l * Y ω l; P] =
      A i k * TauCeti.covMatrix (P.map Y) k l * A j l := fun k l ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right, covMatrix_map_apply hY k l]; ring
  simp_rw [hi]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

private theorem covMatrix_map_add_of_uncorr {Ω m : Type*} [MeasurableSpace Ω]
    [Fintype m] {P : Measure Ω} [IsFiniteMeasure P]
    {Y ε : Ω → EuclideanSpace ℝ m} (hY : MemLp Y 2 P) (hε : MemLp ε 2 P)
    (huncorr : ∀ i j : m, cov[fun ω ↦ Y ω i, fun ω ↦ ε ω j; P] = 0) :
    TauCeti.covMatrix (P.map (fun ω ↦ Y ω + ε ω)) =
      TauCeti.covMatrix (P.map Y) + TauCeti.covMatrix (P.map ε) := by
  have hYε : MemLp (fun ω ↦ Y ω + ε ω) 2 P := hY.add hε
  ext i j
  rw [covMatrix_map_apply hYε i j, Matrix.add_apply, covMatrix_map_apply hY i j,
    covMatrix_map_apply hε i j]
  change cov[(fun ω ↦ Y ω i) + (fun ω ↦ ε ω i),
      (fun ω ↦ Y ω j) + (fun ω ↦ ε ω j); P] = _
  rw [covariance_add_left (memLp_coord hY i) (memLp_coord hε i)
      ((memLp_coord hY j).add (memLp_coord hε j)),
    covariance_add_right (memLp_coord hY i) (memLp_coord hY j) (memLp_coord hε j),
    covariance_add_right (memLp_coord hε i) (memLp_coord hY j) (memLp_coord hε j),
    huncorr i j, covariance_comm (fun ω ↦ ε ω i), huncorr j i, add_zero, zero_add]

private theorem fromCols_orthSource_toEuclideanLin {s r o : Type*}
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    (M : Matrix s (r ⊕ o) ℝ) (x : EuclideanSpace ℝ (s ⊕ (r ⊕ o))) :
    (Matrix.fromCols (1 : Matrix s s ℝ) (-M)).toEuclideanLin x =
      (EuclideanSpace.sumEquivProd x).1 - M.toEuclideanLin (EuclideanSpace.sumEquivProd x).2 := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.fromCols_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rfl

/-- Covariance matrix of the orthogonalized source residual `x_s^*` equals `condSourceCov S`
(`\label{si:restricted_covariance}`). -/
theorem covMatrix_map_orthSource {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} (hX : MemLp X 2 P)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map X)
    let covSZ := S.submatrix Sum.inl Sum.inr
    let covZ := S.submatrix Sum.inr Sum.inr
    TauCeti.covMatrix (P.map (fun ω ↦ orthSource covSZ covZ
      (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2)) =
      condSourceCov S := by
  classical
  intro S covSZ covZ
  let M := covSZ * covZ⁻¹
  let R : Matrix s (s ⊕ (r ⊕ o)) ℝ := Matrix.fromCols 1 (-M)
  have hfun : (fun ω ↦ orthSource covSZ covZ
      (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2) =
      fun ω ↦ R.toEuclideanLin (X ω) := by
    ext ω i; rw [orthSource_def, fromCols_orthSource_toEuclideanLin]
  rw [hfun, covMatrix_map_toEuclideanLin R hX]
  have hblk : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) covSZ covSZᵀ covZ = S := by
    have h := fromBlocks_submatrix_eq (TauCeti.isHermitian_covMatrix (P.map X)).isSymm
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hMZ : M * covZ = covSZ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul covZ hcovZ.det_pos.ne'.isUnit, Matrix.mul_one]
  calc R * S * Rᵀ
      = Matrix.fromCols 1 (-M) *
          Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) covSZ covSZᵀ covZ *
          (Matrix.fromCols (1 : Matrix s s ℝ) (-M))ᵀ := by rw [hblk]
    _ = (S.submatrix Sum.inl Sum.inl - M * covSZᵀ) * 1 + (covSZ - M * covZ) * (-M)ᵀ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = S.submatrix Sum.inl Sum.inl - covSZ * covZ⁻¹ * covSZᵀ := by
        rw [hMZ, sub_self, Matrix.zero_mul, add_zero, Matrix.mul_one]
    _ = condSourceCov S := by rw [condSourceCov_def, Matrix.schurComplement_eq_sub_transpose]

/-- Restricted error covariance (`\label{eq:Sigma_tilde_main}`, `\label{si:eq:Sigma_tilde}`):
`Σ_{ε̃_r} = A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ + Σ_{ε_r}`. -/
theorem covMatrix_map_restricted_residual {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hε : MemLp ε_r 2 P)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map X)
    let covSZ := S.submatrix Sum.inl Sum.inr
    let covZ := S.submatrix Sum.inr Sum.inr
    let A_tilde := restrictedCoeff A_rz A_rs covSZ covZ
    TauCeti.covMatrix (P.map (fun ω ↦
        X_r_next ω - A_tilde.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2)) =
      A_rs * condSourceCov S * A_rsᵀ + TauCeti.covMatrix (P.map ε_r) := by
  intro S covSZ covZ A_tilde
  let R : Matrix s (s ⊕ (r ⊕ o)) ℝ := Matrix.fromCols 1 (-(covSZ * covZ⁻¹))
  let X_star : Ω → EuclideanSpace ℝ s := fun ω ↦ orthSource covSZ covZ
    (EuclideanSpace.sumEquivProd (X ω)).1 (EuclideanSpace.sumEquivProd (X ω)).2
  have hXstar_eq : X_star = fun ω ↦ R.toEuclideanLin (X ω) := by
    ext ω i; dsimp only [X_star]; rw [orthSource_def, fromCols_orthSource_toEuclideanLin]
  have hXstar : MemLp X_star 2 P :=
    hXstar_eq ▸ hX.continuousLinearMap_comp (𝕜 := ℝ) R.toEuclideanLin.toContinuousLinearMap
  have hAXstar : MemLp (fun ω ↦ A_rs.toEuclideanLin (X_star ω)) 2 P :=
    hXstar.continuousLinearMap_comp (𝕜 := ℝ) A_rs.toEuclideanLin.toContinuousLinearMap
  have huncorr_AX : ∀ (i j : r),
      cov[fun ω ↦ A_rs.toEuclideanLin (X_star ω) i, fun ω ↦ ε_r ω j; P] = 0 := fun i j ↦ by
    have hci : (fun ω ↦ A_rs.toEuclideanLin (X_star ω) i) =
        fun ω ↦ ∑ k : s ⊕ (r ⊕ o), (A_rs * R) i k * X ω k := by
      ext ω; rw [hXstar_eq, ← toEuclideanLin_mul]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hci, covariance_fun_sum_left (fun k ↦ (memLp_coord hX k).const_mul _) (memLp_coord hε j)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [covariance_const_mul_left, covariance_comm, huncorr j k, mul_zero]
  rw [Measure.map_congr (multivariate_restricted_residual_ae_eq hmodel),
    covMatrix_map_add_of_uncorr hAXstar hε huncorr_AX,
    covMatrix_map_toEuclideanLin A_rs hXstar, covMatrix_map_orthSource hX hcovZ]

end OrthogonalResidual

section TraceGrangerAndLoewnerOrdering

/-- Trace-based conditional Granger causality measure (`\label{eq:Granger-N-dim-F}`):
`F^{GC}_{s → r | o} = tr(A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ) / tr(Σ_{ε_r})`. -/
def groupGranger {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) : ℝ :=
  (A_rs * covS_cond * A_rsᵀ).trace / covEpsR.trace

/-- Definitional unfolding of `groupGranger`. -/
theorem groupGranger_def {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) :
    groupGranger A_rs covS_cond covEpsR =
      (A_rs * covS_cond * A_rsᵀ).trace / covEpsR.trace := by
  rw [groupGranger.eq_1]

/-- Nonnegativity of `groupGranger` when `covS_cond` is positive semidefinite and
`0 ≤ tr(covEpsR)`. -/
theorem groupGranger_nonneg {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) {covS_cond : Matrix s s ℝ} (hcov : covS_cond.PosSemidef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    0 ≤ groupGranger A_rs covS_cond covEpsR :=
  div_nonneg (trace_mul_mul_transpose_nonneg A_rs hcov) hε

/-- Multivariate correlation penalty (`\label{eq:penalty_Ndim}`):
`𝒫_{s → r | o} = tr(A_{rs} (Σ_s - Σ_{s|(r,o)}) A_{rs}ᵀ) / tr(A_{rs} Σ_s A_{rs}ᵀ)`. -/
def groupPenalty {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) : ℝ :=
  (A_rs * (covS - covS_cond) * A_rsᵀ).trace / (A_rs * covS * A_rsᵀ).trace

/-- Definitional unfolding of `groupPenalty`. -/
theorem groupPenalty_def {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) :
    groupPenalty A_rs covS covS_cond =
      (A_rs * (covS - covS_cond) * A_rsᵀ).trace / (A_rs * covS * A_rsᵀ).trace := by
  rw [groupPenalty.eq_1]

/-- Nonnegativity of `groupPenalty` when `covS_cond ≤ covS` and `covS` is positive
semidefinite. -/
theorem groupPenalty_nonneg {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) {covS covS_cond : Matrix s s ℝ}
    (hle : covS_cond ≤ covS) (hcovS : covS.PosSemidef) :
    0 ≤ groupPenalty A_rs covS covS_cond := by
  rw [groupPenalty_def]
  exact div_nonneg (trace_mul_mul_transpose_nonneg A_rs (Matrix.le_iff.mp hle))
    (trace_mul_mul_transpose_nonneg A_rs hcovS)

/-- Upper bound `groupPenalty ≤ 1` when `covS_cond` and `covS` are positive semidefinite. -/
theorem groupPenalty_le_one {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) {covS covS_cond : Matrix s s ℝ}
    (hcond : covS_cond.PosSemidef) (hcovS : covS.PosSemidef) :
    groupPenalty A_rs covS covS_cond ≤ 1 := by
  rw [groupPenalty_def]
  have hden := trace_mul_mul_transpose_nonneg A_rs hcovS
  have hdiff : (A_rs * covS * A_rsᵀ).trace - (A_rs * (covS - covS_cond) * A_rsᵀ).trace =
      (A_rs * covS_cond * A_rsᵀ).trace := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_cancel]
  have hle : (A_rs * (covS - covS_cond) * A_rsᵀ).trace ≤ (A_rs * covS * A_rsᵀ).trace := by
    linarith [trace_mul_mul_transpose_nonneg A_rs hcond]
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr hle

/-- Algebraic variance-increment ratio (`\label{eq:Granger-N-dim-F}`):
`((tr(A_{rs} Σ_{s|(r,o)} A_{rs}ᵀ + Σ_{ε_r}) - tr(Σ_{ε_r})) / tr(Σ_{ε_r})) = F^{GC}`. -/
theorem groupGranger_eq_restricted_ratio {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) :
    ((A_rs * covS_cond * A_rsᵀ + covEpsR).trace - covEpsR.trace) / covEpsR.trace =
      groupGranger A_rs covS_cond covEpsR := by
  rw [groupGranger_def, Matrix.trace_add, add_sub_cancel_right]

/-- Stochastic restricted residual ratio (`\label{eq:Granger-N-dim-F}`): under the VAR(1)
model, `(tr(Σ_{ε̃_r}) - tr(Σ_{ε_r})) / tr(Σ_{ε_r}) = F^{GC}_{s → r | o}`. -/
theorem groupGranger_eq_restricted_residual_ratio {Ω s r o : Type*} [MeasurableSpace Ω]
    [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype o] [DecidableEq o]
    {P : Measure Ω} [IsProbabilityMeasure P] {A_rz : Matrix r (r ⊕ o) ℝ} {A_rs : Matrix r s ℝ}
    {X : Ω → EuclideanSpace ℝ (s ⊕ (r ⊕ o))} {X_r_next ε_r : Ω → EuclideanSpace ℝ r}
    (hX : MemLp X 2 P) (hε : MemLp ε_r 2 P)
    (huncorr : ∀ (i : r) (j : s ⊕ (r ⊕ o)), cov[fun ω ↦ ε_r ω i, fun ω ↦ X ω j; P] = 0)
    (hmodel : ∀ᵐ ω ∂P,
      X_r_next ω = A_rz.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2 +
        A_rs.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).1 + ε_r ω)
    (hcovZ : ((TauCeti.covMatrix (P.map X)).submatrix Sum.inr Sum.inr).PosDef) :
    let S := TauCeti.covMatrix (P.map X)
    let covSZ := S.submatrix Sum.inl Sum.inr
    let covZ := S.submatrix Sum.inr Sum.inr
    let A_tilde := restrictedCoeff A_rz A_rs covSZ covZ
    let covEpsTilde := TauCeti.covMatrix (P.map (fun ω ↦
      X_r_next ω - A_tilde.toEuclideanLin (EuclideanSpace.sumEquivProd (X ω)).2))
    let covEps := TauCeti.covMatrix (P.map ε_r)
    (covEpsTilde.trace - covEps.trace) / covEps.trace =
      groupGranger A_rs (condSourceCov S) covEps := by
  intro S covSZ covZ A_tilde covEpsTilde covEps
  have hcov : covEpsTilde = A_rs * condSourceCov S * A_rsᵀ + covEps :=
    covMatrix_map_restricted_residual hX hε huncorr hmodel hcovZ
  rw [hcov, groupGranger_eq_restricted_ratio]

/-- Exact bias formula (`\label{eq:bias}`):
`F^{op}_{s → r} - F^{GC}_{s → r | o} = tr(A_{rs} Σ_{sz} Σ_z⁻¹ Σ_{sz}ᵀ A_{rs}ᵀ) / tr(Σ_{ε_r})`. -/
theorem groupLoca_sub_groupGranger {s r o : Type*} [Fintype s] [Fintype r]
    [Fintype o] [DecidableEq r] [DecidableEq o]
    (A_rs : Matrix r s ℝ) (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ)
    (covEpsR : Matrix r r ℝ) :
    let covS := S.submatrix Sum.inl Sum.inl
    let covSZ := S.submatrix Sum.inl Sum.inr
    let covZ := S.submatrix Sum.inr Sum.inr
    groupLoca A_rs covS covEpsR - groupGranger A_rs (condSourceCov S) covEpsR =
      (A_rs * (covSZ * covZ⁻¹ * covSZᵀ) * A_rsᵀ).trace / covEpsR.trace := by
  intro covS covSZ covZ
  rw [groupLoca_def, groupGranger_def, ← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]

/-- Nonnegativity of the LOCA-Granger gap (`\label{eq:bias}`) when `Σ_z` is positive definite
and `0 ≤ tr(Σ_{ε_r})`. -/
theorem groupLoca_sub_groupGranger_nonneg {s r o : Type*} [Fintype s] [Fintype r]
    [Fintype o] [DecidableEq r] [DecidableEq o]
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    0 ≤ groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR -
      groupGranger A_rs (condSourceCov S) covEpsR := by
  rw [groupLoca_sub_groupGranger]
  have hpsd : (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
      (S.submatrix Sum.inl Sum.inr)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hZ.inv.posSemidef.mul_mul_conjTranspose_same (S.submatrix Sum.inl Sum.inr)
  exact div_nonneg (trace_mul_mul_transpose_nonneg A_rs hpsd) hε

/-- Operator causality upper-bounds conditional Granger causality (`\label{eq:bias}`):
`F^{GC}_{s → r | o} ≤ F^{op}_{s → r}`. -/
theorem groupGranger_le_groupLoca {s r o : Type*} [Fintype s] [Fintype r]
    [Fintype o] [DecidableEq r] [DecidableEq o]
    (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    groupGranger A_rs (condSourceCov S) covEpsR ≤
      groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR :=
  sub_nonneg.mp (groupLoca_sub_groupGranger_nonneg A_rs hZ hε)

/-- Multivariate penalty identity (`\label{eq:penalty_Ndim}`):
`F^{GC}_{s → r | o} = F^{op}_{s → r} (1 - 𝒫_{s → r | o})` whenever
`0 < tr(A_{rs} Σ_s A_{rs}ᵀ)`. -/
theorem groupGranger_eq_groupLoca_mul_one_sub_penalty {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ)
    (htr : 0 < (A_rs * covS * A_rsᵀ).trace) :
    groupGranger A_rs covS_cond covEpsR =
      groupLoca A_rs covS covEpsR * (1 - groupPenalty A_rs covS covS_cond) := by
  rw [groupGranger_def, groupLoca_def, groupPenalty_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_sub]
  have hne : (A_rs * covS * A_rsᵀ).trace ≠ 0 := htr.ne'
  field_simp; ring

/-- Two-partition conditional source covariance `Σ_{s|r} = Σ_s - Σ_{sr} Σ_{rr}⁻¹ Σ_{sr}ᵀ`
(`\label{si:two_partition_reduction}`). -/
def condSourceCov2p {s r o : Type*} [Fintype r] [DecidableEq r]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) : Matrix s s ℝ :=
  Matrix.schurComplement (S.submatrix Sum.inl Sum.inl)
    (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
    (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))

/-- Definitional unfolding of `condSourceCov2p`. -/
theorem condSourceCov2p_def {s r o : Type*} [Fintype r] [DecidableEq r]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) :
    condSourceCov2p S = Matrix.schurComplement (S.submatrix Sum.inl Sum.inl)
      (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) := by
  rw [condSourceCov2p.eq_1]

/-- Entrywise evaluation of `condSourceCov2p`. -/
@[simp]
theorem condSourceCov2p_apply {s r o : Type*} [Fintype r] [DecidableEq r]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) (i j : s) :
    condSourceCov2p S i j = S (Sum.inl i) (Sum.inl j) -
      (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl) *
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))⁻¹ *
        (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))ᵀ) i j := by
  rw [condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose]; rfl

/-- When `o` is empty, `condSourceCov` reduces to `condSourceCov2p`
(`\label{si:two_partition_reduction}`). -/
theorem condSourceCov_eq_condSourceCov2p_of_isEmpty {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] [IsEmpty o]
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) :
    condSourceCov S = condSourceCov2p S := by
  let e : (r ⊕ o) ≃ r := Equiv.sumEmpty r o
  have hZ : S.submatrix Sum.inr Sum.inr =
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).submatrix e e := by
    ext (i | i) (j | j) <;> first | rfl | exact isEmptyElim i | exact isEmptyElim j
  have hZ_inv : (S.submatrix Sum.inr Sum.inr)⁻¹ =
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))⁻¹.submatrix e e := by
    rw [hZ, Matrix.inv_submatrix_equiv]
  rw [condSourceCov_def, condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose,
    Matrix.schurComplement_eq_sub_transpose, hZ_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, e, Equiv.sumEmpty_apply_inl]
  rfl

/-- Iterative Schur complement identity (`\label{si:two_partition_reduction}`): `Σ_{s|r} -
`Σ_{s|(r,o)} = (Σ_{so} - Σ_{sr} Σ_{rr}⁻¹ Σ_{ro}) Σ_{o|r}⁻¹ (Σ_{os} - Σ_{or} Σ_{rr}⁻¹ Σ_{rs})`. -/
theorem condSourceCov2p_sub_condSourceCov_eq {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    let S_sr := S.submatrix Sum.inl (Sum.inr ∘ Sum.inl)
    let S_so := S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
    let S_rr := S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    let S_ro := S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    let S_or := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
    let S_oo := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
    let S_rs := S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
    let S_os := S.submatrix (Sum.inr ∘ Sum.inr) Sum.inl
    let S_o_r := Matrix.schurComplement S_oo S_or S_rr
    condSourceCov2p S - condSourceCov S =
      (S_so - S_sr * S_rr⁻¹ * S_ro) * S_o_r⁻¹ * (S_os - S_or * S_rr⁻¹ * S_rs) := by
  intro S_sr S_so S_rr S_ro S_or S_oo S_rs S_os S_o_r
  have hro : S_orᵀ = S_ro := by ext i j; exact (hS.apply _ _).symm
  have hrs : S_srᵀ = S_rs := by ext i j; exact (hS.apply _ _).symm
  have hZ_blk : Matrix.fromBlocks S_rr S_ro S_or S_oo = S.submatrix Sum.inr Sum.inr := by
    ext (i | i) (j | j) <;> rfl
  let : Invertible S_rr :=
    Matrix.invertibleOfIsUnitDet S_rr (hZ.submatrix Sum.inl_injective).det_pos.ne'.isUnit
  let : Invertible (Matrix.fromBlocks S_rr S_ro S_or S_oo) :=
    Matrix.invertibleOfIsUnitDet _ (hZ_blk ▸ hZ).det_pos.ne'.isUnit
  let : Invertible (S_oo - S_or * ⅟S_rr * S_ro) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible S_rr S_ro S_or S_oo
  have hS_or_inv : ⅟(S_oo - S_or * ⅟S_rr * S_ro) = S_o_r⁻¹ := by
    rw [Matrix.invOf_eq_nonsing_inv (S_oo - S_or * ⅟S_rr * S_ro),
      Matrix.invOf_eq_nonsing_inv S_rr]
    simp only [S_o_r, Matrix.schurComplement_eq_sub_transpose, hro]
  have hblk_inv : (Matrix.fromBlocks S_rr S_ro S_or S_oo)⁻¹ =
      Matrix.fromBlocks (S_rr⁻¹ + S_rr⁻¹ * S_ro * S_o_r⁻¹ * S_or * S_rr⁻¹)
        (-(S_rr⁻¹ * S_ro * S_o_r⁻¹)) (-(S_o_r⁻¹ * S_or * S_rr⁻¹)) S_o_r⁻¹ := by
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq, hS_or_inv,
      Matrix.invOf_eq_nonsing_inv S_rr]
  rw [condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose, hrs,
    condSourceCov_eq_block hS]
  change S.submatrix Sum.inl Sum.inl - S_sr * S_rr⁻¹ * S_rs -
      (S.submatrix Sum.inl Sum.inl -
        Matrix.fromCols S_sr S_so * (Matrix.fromBlocks S_rr S_ro S_or S_oo)⁻¹ *
          Matrix.fromRows S_rs S_os) =
      (S_so - S_sr * S_rr⁻¹ * S_ro) * S_o_r⁻¹ * (S_os - S_or * S_rr⁻¹ * S_rs)
  rw [hblk_inv, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

private theorem schurComplement_o_given_r_posDef {s r o : Type*} [Fintype r] [Finite o]
    [DecidableEq r] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    (Matrix.schurComplement (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
      (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
      (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))).PosDef := by
  classical
  let : Fintype o := Fintype.ofFinite o
  have hro : (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))ᴴ =
      S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.submatrix_apply,
      Function.comp_apply]; exact (hS.apply _ _).symm
  have hswap : (S.submatrix Sum.inr Sum.inr).submatrix (Equiv.sumComm o r) (Equiv.sumComm o r) =
      Matrix.fromBlocks (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
        (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
        (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))ᴴ
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) := by
    rw [hro]; ext (i | i) (j | j) <;> rfl
  exact Matrix.posDef_schurComplement_of_fromBlocks
    (hswap ▸ hZ.submatrix (Equiv.sumComm o r).injective)

/-- Loewner ordering (`\label{si:two_partition_reduction}`):
`Σ_{s|(r,o)} ≤ Σ_{s|r}`. -/
theorem condSourceCov_le_condSourceCov2p {s r o : Type*} [Finite s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hS : S.IsSymm) (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    condSourceCov S ≤ condSourceCov2p S := by
  rw [Matrix.le_iff, condSourceCov2p_sub_condSourceCov_eq hS hZ]
  let S_sr := S.submatrix Sum.inl (Sum.inr ∘ Sum.inl)
  let S_so := S.submatrix Sum.inl (Sum.inr ∘ Sum.inr)
  let S_rr := S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let S_ro := S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
  let S_or := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
  let S_rs := S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
  let S_os := S.submatrix (Sum.inr ∘ Sum.inr) Sum.inl
  have hM : (S_so - S_sr * S_rr⁻¹ * S_ro)ᴴ = S_os - S_or * S_rr⁻¹ * S_rs := by
    have h1 : S_soᵀ = S_os := by ext i j; exact (hS.apply _ _).symm
    have h2 : S_srᵀ = S_rs := by ext i j; exact (hS.apply _ _).symm
    have h3 : S_roᵀ = S_or := by ext i j; exact (hS.apply _ _).symm
    have h4 : S_rrᵀ = S_rr := (hS.submatrix (Sum.inr ∘ Sum.inl)).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, h2, h3, h4, Matrix.mul_assoc]
  rw [← hM]
  exact (schurComplement_o_given_r_posDef hS hZ).inv.posSemidef.mul_mul_conjTranspose_same _

/-- Loewner ordering (`\label{si:two_partition_reduction}`):
`Σ_{s|r} ≤ Σ_s`. -/
theorem condSourceCov2p_le_covS {s r o : Type*} [Finite s] [Fintype r] [DecidableEq r]
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hR : (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).PosDef) :
    condSourceCov2p S ≤ S.submatrix Sum.inl Sum.inl := by
  rw [Matrix.le_iff, condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.inv.posSemidef.mul_mul_conjTranspose_same (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))

/-- Monotonic conditioning inequality (`\label{eq:ordering}`):
`F^{GC}_{3p} ≤ F^{GC}_{2p}`. -/
theorem groupGranger_three_le_two {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] (A_rs : Matrix r s ℝ)
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    groupGranger A_rs (condSourceCov S) covEpsR ≤
      groupGranger A_rs (condSourceCov2p S) covEpsR := by
  refine sub_nonneg.mp ?_
  rw [groupGranger_def, groupGranger_def, ← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  exact div_nonneg (trace_mul_mul_transpose_nonneg A_rs
    (Matrix.le_iff.mp (condSourceCov_le_condSourceCov2p hS hZ))) hε

/-- Monotonic conditioning inequality (`\label{eq:ordering}`):
`F^{GC}_{2p} ≤ F^{op}`. -/
theorem groupGranger_two_le_groupLoca {s r o : Type*} [Fintype s] [Fintype r]
    [DecidableEq r] (A_rs : Matrix r s ℝ) {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ}
    (hR : (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).PosDef)
    {covEpsR : Matrix r r ℝ} (hε : 0 ≤ covEpsR.trace) :
    groupGranger A_rs (condSourceCov2p S) covEpsR ≤
      groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR := by
  refine sub_nonneg.mp ?_
  rw [groupLoca_def, groupGranger_def, ← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  exact div_nonneg (trace_mul_mul_transpose_nonneg A_rs
    (Matrix.le_iff.mp (condSourceCov2p_le_covS hR))) hε

/-- Monotonicity of the correlation penalty (`\label{eq:ordering}`): `𝒫_{2p} ≤ 𝒫_{3p}`. -/
theorem groupPenalty_two_le_three {s r o : Type*} [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] (A_rs : Matrix r s ℝ)
    {S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ} (hS : S.IsSymm)
    (hcovS : (S.submatrix Sum.inl Sum.inl).PosSemidef)
    (hZ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov2p S) ≤
      groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) := by
  rw [groupPenalty_def, groupPenalty_def]
  refine div_le_div_of_nonneg_right (sub_nonneg.mp ?_) (trace_mul_mul_transpose_nonneg A_rs hcovS)
  rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, sub_sub_sub_cancel_left]
  exact trace_mul_mul_transpose_nonneg A_rs
    (Matrix.le_iff.mp (condSourceCov_le_condSourceCov2p hS hZ))

private theorem inv_finOne_apply (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h : M 0 0 = 0
  · have hM : M = 0 := by ext i j; fin_cases i; fin_cases j; exact h
    simp [hM]
  · have hmul : M * Matrix.of (fun _ _ : Fin 1 ↦ (M 0 0)⁻¹) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]

/-- Scalar bivariate reduction (`\label{si:scalar_reduction}`): for `Fin 1` source and receiver
and empty conditioning block `o`, `F^{GC}_{3p} = F^{op} (1 - ρ²)`. -/
theorem groupGranger_finOne_isEmpty_eq_scalarLoca_mul_one_sub_pearsonCorr_sq {Ω o : Type*}
    [MeasurableSpace Ω] [Fintype o] [DecidableEq o] [IsEmpty o]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ o))} (hX : MemLp X 2 P)
    (A_rs covEpsR : Matrix (Fin 1) (Fin 1) ℝ) :
    let S := TauCeti.covMatrix (P.map X)
    let x_s := fun ω ↦ X ω (Sum.inl 0)
    let x_r := fun ω ↦ X ω (Sum.inr (Sum.inl 0))
    groupGranger A_rs (condSourceCov S) covEpsR =
      scalarLoca (A_rs 0 0) Var[x_s; P] (covEpsR 0 0) * (1 - pearsonCorr x_s x_r P ^ 2) := by
  intro S x_s x_r
  have hs := memLp_coord hX (Sum.inl 0)
  have hr := memLp_coord hX (Sum.inr (Sum.inl 0))
  have hss : S (Sum.inl 0) (Sum.inl 0) = Var[x_s; P] := by
    dsimp only [S]; rw [covMatrix_map_apply hX, covariance_self hs.aemeasurable]
  have hrr : S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = Var[x_r; P] := by
    dsimp only [S]; rw [covMatrix_map_apply hX, covariance_self hr.aemeasurable]
  have hsr : S (Sum.inl 0) (Sum.inr (Sum.inl 0)) = cov[x_s, x_r; P] := covMatrix_map_apply hX _ _
  rw [condSourceCov_eq_condSourceCov2p_of_isEmpty, groupGranger_def, scalarLoca_def,
    pearsonCorr_def]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, condSourceCov2p_apply,
    Matrix.submatrix_apply, Function.comp_apply, inv_finOne_apply, hss, hrr, hsr]
  have hcs : cov[x_s, x_r; P] ^ 2 ≤ Var[x_s; P] * Var[x_r; P] :=
    covariance_sq_le_variance_mul hs hr
  by_cases hvr : Var[x_r; P] = 0
  · have hc0 : cov[x_s, x_r; P] = 0 := by
      rw [hvr, mul_zero] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    simp [hvr, hc0]; ring
  · by_cases hvs : Var[x_s; P] = 0
    · have hc0 : cov[x_s, x_r; P] = 0 := by
        rw [hvs, zero_mul] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      simp [hvs, hc0]
    · have hvr_pos : 0 < Var[x_r; P] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvr)
      have hvs_pos : 0 < Var[x_s; P] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvs)
      rw [div_pow, mul_pow, Real.sq_sqrt hvs_pos.le, Real.sq_sqrt hvr_pos.le]
      field_simp

/-- Scalar bivariate penalty (`\label{si:scalar_reduction}`): when `o` is empty, `A_{rs} 0 0 ≠ 0`,
and `0 < Var[x_s; P]`, the penalty reduces to `ρ²`. -/
theorem groupPenalty_finOne_isEmpty_eq_pearsonCorr_sq {Ω o : Type*}
    [MeasurableSpace Ω] [Fintype o] [DecidableEq o] [IsEmpty o]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ o))} (hX : MemLp X 2 P)
    {A_rs : Matrix (Fin 1) (Fin 1) ℝ} (hA : A_rs 0 0 ≠ 0)
    (hVs : 0 < Var[fun ω ↦ X ω (Sum.inl 0); P]) :
    let S := TauCeti.covMatrix (P.map X)
    let x_s := fun ω ↦ X ω (Sum.inl 0)
    let x_r := fun ω ↦ X ω (Sum.inr (Sum.inl 0))
    groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) =
      pearsonCorr x_s x_r P ^ 2 := by
  intro S x_s x_r
  have hss : S (Sum.inl 0) (Sum.inl 0) = Var[x_s; P] := by
    dsimp only [S]; rw [covMatrix_map_apply hX, covariance_self (memLp_coord hX _).aemeasurable]
  have htr : 0 < (A_rs * S.submatrix Sum.inl Sum.inl * A_rsᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hss]
    calc (0 : ℝ) < A_rs 0 0 ^ 2 * Var[x_s; P] := mul_pos (sq_pos_of_ne_zero hA) hVs
      _ = A_rs 0 0 * Var[x_s; P] * A_rs 0 0 := by ring
  have h1 := groupGranger_eq_groupLoca_mul_one_sub_penalty A_rs (S.submatrix Sum.inl Sum.inl)
    (condSourceCov S) (1 : Matrix (Fin 1) (Fin 1) ℝ) htr
  have h2 := groupGranger_finOne_isEmpty_eq_scalarLoca_mul_one_sub_pearsonCorr_sq hX A_rs 1
  have hloca_eq : groupLoca A_rs (S.submatrix Sum.inl Sum.inl) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      scalarLoca (A_rs 0 0) Var[x_s; P] 1 := by
    rw [groupLoca_finOne_eq_scalarLoca, Matrix.submatrix_apply, hss]; rfl
  have hloca_ne : scalarLoca (A_rs 0 0) Var[x_s; P] 1 ≠ 0 := by
    rw [scalarLoca_def, div_one]; exact mul_ne_zero (pow_ne_zero 2 hA) hVs.ne'
  rw [hloca_eq] at h1
  have hcancel : 1 - groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) =
      1 - pearsonCorr x_s x_r P ^ 2 :=
    mul_left_cancel₀ hloca_ne (h1.symm.trans (by simpa using h2))
  linarith

/-- Scalar three-partition multiple-`R²` penalty (`\label{si:scalar_reduction}`): for a scalar
source and receiver with general conditioning block `o`, `𝒫_{3p} = 1 - Σ_{s|(r,o)} / Σ_s`. -/
theorem groupPenalty_finOne_source_eq_multipleR2 {o : Type*} [Fintype o] [DecidableEq o]
    {A_rs : Matrix (Fin 1) (Fin 1) ℝ} (hA : A_rs 0 0 ≠ 0)
    {S : Matrix (Fin 1 ⊕ (Fin 1 ⊕ o)) (Fin 1 ⊕ (Fin 1 ⊕ o)) ℝ}
    (hS0 : S (Sum.inl 0) (Sum.inl 0) ≠ 0) :
    groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) =
      1 - condSourceCov S 0 0 / S (Sum.inl 0) (Sum.inl 0) := by
  rw [groupPenalty_def]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  field_simp

end TraceGrangerAndLoewnerOrdering

section WitnessesAndCounterexample

private def sym3 (ss sr so rr ro oo : ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl 0, Sum.inl 0 => ss
    | Sum.inl 0, Sum.inr (Sum.inl 0) => sr | Sum.inr (Sum.inl 0), Sum.inl 0 => sr
    | Sum.inl 0, Sum.inr (Sum.inr 0) => so | Sum.inr (Sum.inr 0), Sum.inl 0 => so
    | Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 0) => rr
    | Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0) => ro
    | Sum.inr (Sum.inr 0), Sum.inr (Sum.inl 0) => ro
    | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0) => oo

private theorem sym3_zero_ro_posDef {ss sr so rr oo : ℝ}
    (hrr : 0 < rr) (hoo : 0 < oo) (hschur : sr ^ 2 / rr + so ^ 2 / oo < ss) :
    (sym3 ss sr so rr 0 oo).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;> simp [sym3]
  · let xs := x (Sum.inl 0)
    let xr := x (Sum.inr (Sum.inl 0))
    let xo := x (Sum.inr (Sum.inr 0))
    have hne : xs ≠ 0 ∨ xr ≠ 0 ∨ xo ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by
        rcases i with i | (i | i) <;> fin_cases i <;> simp [xs, xr, xo, h])
    have hquad : star x ⬝ᵥ ((sym3 ss sr so rr 0 oo) *ᵥ x) =
        rr * (xr + sr / rr * xs) ^ 2 + oo * (xo + so / oo * xs) ^ 2 +
          (ss - sr ^ 2 / rr - so ^ 2 / oo) * xs ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sym3, Matrix.of_apply,
        xs, xr, xo]
      field_simp; ring
    rw [hquad]
    have ht1 : 0 ≤ rr * (xr + sr / rr * xs) ^ 2 := mul_nonneg hrr.le (sq_nonneg _)
    have ht2 : 0 ≤ oo * (xo + so / oo * xs) ^ 2 := mul_nonneg hoo.le (sq_nonneg _)
    have ht3 : 0 ≤ (ss - sr ^ 2 / rr - so ^ 2 / oo) * xs ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hpos_c : 0 < ss - sr ^ 2 / rr - so ^ 2 / oo := by linarith
    rcases hne with h1 | h2 | h3
    · linarith [mul_pos hpos_c (sq_pos_of_ne_zero h1)]
    · by_cases hxs : xs = 0
      · have : 0 < rr * (xr + sr / rr * xs) ^ 2 := by
          rw [hxs, mul_zero, add_zero]; exact mul_pos hrr (sq_pos_of_ne_zero h2)
        linarith
      · linarith [mul_pos hpos_c (sq_pos_of_ne_zero hxs)]
    · by_cases hxs : xs = 0
      · have : 0 < oo * (xo + so / oo * xs) ^ 2 := by
          rw [hxs, mul_zero, add_zero]; exact mul_pos hoo (sq_pos_of_ne_zero h3)
        linarith
      · linarith [mul_pos hpos_c (sq_pos_of_ne_zero hxs)]

private theorem isSchurStable_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hsq : A * A = 0) : A.IsSchurStable := by
  have hP : (1 + Aᵀ * A).PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same Aᵀ)
  have hstein : Matrix.steinLinearMap A (1 + Aᵀ * A) = 1 := by
    have hsq_t : Aᵀ * Aᵀ = 0 := by rw [← Matrix.transpose_mul, hsq, Matrix.transpose_zero]
    rw [Matrix.steinLinearMap_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    have hkill : Aᵀ * (Aᵀ * A) * A = 0 := by
      calc Aᵀ * (Aᵀ * A) * A = (Aᵀ * Aᵀ) * (A * A) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsq_t, hsq, Matrix.zero_mul]
    rw [hkill, add_zero, add_sub_cancel_right]
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨1 + Aᵀ * A, 1, hP, Matrix.PosDef.one, hstein⟩

private theorem eq_steinSeries_of_sq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} (hsq : A * A = 0) (hQ : Q.PosDef) :
    let S := Matrix.steinSeries Aᵀ Q
    A.IsSchurStable ∧ S.PosDef ∧ S = A * S * Aᵀ + Q ∧ S = Q + A * Q * Aᵀ := by
  intro S
  have hA := isSchurStable_of_sq_eq_zero hsq
  have hsq_t : Aᵀ * Aᵀ = 0 := by rw [← Matrix.transpose_mul, hsq, Matrix.transpose_zero]
  have hstein : Matrix.steinLinearMap Aᵀ (Q + A * Q * Aᵀ) = Q := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul]
    have hkill : A * (A * Q * Aᵀ) * Aᵀ = 0 := by
      calc A * (A * Q * Aᵀ) * Aᵀ = (A * A) * Q * (Aᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsq, Matrix.zero_mul, Matrix.zero_mul]
    rw [hkill, add_zero, add_sub_cancel_right]
  have hlyap : S = A * S * Aᵀ + Q := by
    have h1 := hA.transpose.steinLinearMap_steinSeries Q
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h1; exact eq_add_of_sub_eq' h1
  exact ⟨hA, hA.transpose.posDef_steinSeries hQ, hlyap,
    (hA.transpose.eq_steinSeries_of_steinLinearMap_eq hstein).symm⟩

private def witness1A : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of fun i j ↦ match i, j with | Sum.inr (Sum.inl 0), Sum.inl 0 => 1 / 2 | _, _ => 0

private def witness2A : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inr (Sum.inl 0), Sum.inl 0 => 1 / 4
    | Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0) => 1 | _, _ => 0

/-- Non-vacuous 3-state VAR(1) witness on `Fin 1 ⊕ (Fin 1 ⊕ Fin 1)` exhibiting strict monotonic
ordering `0 < F^{GC}_{3p} < F^{GC}_{2p} < F^{op}` (`\label{eq:ordering}`). -/
theorem exists_threePartition_strict_ordering_witness :
    ∃ (A Q : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ),
      let S := Matrix.steinSeries Aᵀ Q
      let A_rs := A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
      let Q_rr := Q.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
      A.IsSchurStable ∧ Q.PosDef ∧ S.PosDef ∧ S = A * S * Aᵀ + Q ∧
        0 < groupGranger A_rs (condSourceCov S) Q_rr ∧
        groupGranger A_rs (condSourceCov S) Q_rr <
          groupGranger A_rs (condSourceCov2p S) Q_rr ∧
        groupGranger A_rs (condSourceCov2p S) Q_rr <
          groupLoca A_rs (S.submatrix Sum.inl Sum.inl) Q_rr := by
  let Q := sym3 3 1 1 2 0 2
  let S_exp := sym3 3 1 1 (11 / 4) 0 2
  have hAsq : witness1A * witness1A = 0 := by
    ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [witness1A, Matrix.mul_apply, Fintype.sum_sum_type]
  have hQ : Q.PosDef := sym3_zero_ro_posDef (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hA, hS_pd, hlyap, hS_eq⟩ := eq_steinSeries_of_sq_zero hAsq hQ
  have hS_exp : Matrix.steinSeries witness1Aᵀ Q = S_exp := by
    rw [hS_eq]
    ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, witness1A, Q, S_exp, sym3,
        Function.swap]
    norm_num
  have hZ_inv : (S_exp.submatrix Sum.inr Sum.inr)⁻¹ =
      Matrix.diagonal (fun k : Fin 1 ⊕ Fin 1 ↦ match k with
        | Sum.inl 0 => (4 / 11 : ℝ) | Sum.inr 0 => 1 / 2) := by
    refine Matrix.inv_eq_right_inv ?_
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, S_exp, sym3]
  have hR_inv : (S_exp.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))⁻¹ =
      Matrix.of ![![(4 / 11 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, S_exp, sym3]
  have hgc3 : groupGranger (witness1A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
      (condSourceCov (Matrix.steinSeries witness1Aᵀ Q))
      (Q.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) = 47 / 176 := by
    rw [hS_exp, groupGranger_def, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose,
      hZ_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, Fintype.sum_sum_type, Matrix.diagonal_apply,
      witness1A, Q, S_exp, sym3, Matrix.of_apply]
    norm_num
  have hgc2 : groupGranger (witness1A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
      (condSourceCov2p (Matrix.steinSeries witness1Aᵀ Q))
      (Q.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) = 29 / 88 := by
    rw [hS_exp, groupGranger_def, condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose,
      hR_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, witness1A, Q, S_exp, sym3, Matrix.of_apply]
    norm_num
  have hlca : groupLoca (witness1A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
      ((Matrix.steinSeries witness1Aᵀ Q).submatrix Sum.inl Sum.inl)
      (Q.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) = 3 / 8 := by
    rw [hS_exp, groupLoca_def]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Function.comp_apply, witness1A, Q, S_exp, sym3, Matrix.of_apply]
    norm_num
  refine ⟨witness1A, Q, hA, hQ, hS_pd, hlyap, ?_, ?_, ?_⟩
  · rw [hgc3]; norm_num
  · rw [hgc3, hgc2]; norm_num
  · rw [hgc2, hlca]; norm_num

/-- Unobserved-state counterexample (`\label{si:full_state}`): omitting a latent variable `o` and
refitting a reduced 2-state VAR(1) on `(s, r)` induces coefficient bias and residual inflation
such that `F^{op}_{s → r} < F^{GC,reduced}_{s → r}` (breaking the fully-observed monotonic
ordering). -/
theorem exists_unobserved_state_counterexample :
    ∃ (A Q : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ)
      (A_hat_sr : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (covEps_red : Matrix (Fin 1) (Fin 1) ℝ),
      let S := Matrix.steinSeries Aᵀ Q
      let A_rs := A.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
      let A_rr := A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
      let A_ro := A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
      let Q_rr := Q.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
      let S_sr := Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl)
        (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
        (S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
      let S_x_sr := Matrix.fromCols (S.submatrix Sum.inl Sum.inl)
        (S.submatrix Sum.inl (Sum.inr ∘ Sum.inl))
      let S_r_sr := Matrix.fromCols (S.submatrix (Sum.inr ∘ Sum.inl) Sum.inl)
        (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
      let S_o_sr := Matrix.fromCols (S.submatrix (Sum.inr ∘ Sum.inr) Sum.inl)
        (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
      let D := Matrix.fromCols (A_rs - A_hat_sr.submatrix id Sum.inl)
        (Matrix.fromCols (A_rr - A_hat_sr.submatrix id Sum.inr) A_ro)
      A.IsSchurStable ∧ Q.PosDef ∧ S.PosDef ∧ S = A * S * Aᵀ + Q ∧
        (A_rs * S_x_sr + A_rr * S_r_sr + A_ro * S_o_sr - A_hat_sr * S_sr = 0) ∧
        covEps_red = D * S * Dᵀ + Q_rr ∧
        groupLoca A_rs (S.submatrix Sum.inl Sum.inl) Q_rr <
          groupGranger (A_hat_sr.submatrix id Sum.inl) (condSourceCov2p S) covEps_red := by
  let Q := sym3 2 0 1 1 0 2
  let S_exp := sym3 2 0 1 (29 / 8) 0 2
  let A_hat_sr : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromCols (Matrix.of ![![(3 / 4 : ℝ)]]) (0 : Matrix (Fin 1) (Fin 1) ℝ)
  let covEps_red : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 2 : ℝ)]]
  have hAsq : witness2A * witness2A = 0 := by
    ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [witness2A, Matrix.mul_apply, Fintype.sum_sum_type]
  have hQ : Q.PosDef := sym3_zero_ro_posDef (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hA, hS_pd, hlyap, hS_eq⟩ := eq_steinSeries_of_sq_zero hAsq hQ
  have hS_exp : Matrix.steinSeries witness2Aᵀ Q = S_exp := by
    rw [hS_eq]
    ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, witness2A, Q, S_exp, sym3,
        Function.swap]
    norm_num
  have hR_inv : (S_exp.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))⁻¹ =
      Matrix.of ![![(8 / 29 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, S_exp, sym3]
  refine ⟨witness2A, Q, A_hat_sr, covEps_red, hA, hQ, hS_pd, hlyap, ?_, ?_, ?_⟩
  · rw [hS_exp]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, witness2A, S_exp, sym3,
        A_hat_sr]
    norm_num
  · rw [hS_exp]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      witness2A, Q, S_exp, sym3, A_hat_sr, covEps_red]
    norm_num
  · rw [hS_exp, groupLoca_def, groupGranger_def, condSourceCov2p_def,
      Matrix.schurComplement_eq_sub_transpose, hR_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, id_eq, witness2A, Q, S_exp, sym3, A_hat_sr,
      covEps_red, Matrix.fromCols_apply_inl, Matrix.of_apply]
    norm_num

end WitnessesAndCounterexample

end Papers.arxiv_2610_32867
