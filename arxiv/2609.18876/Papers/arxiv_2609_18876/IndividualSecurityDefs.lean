module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.RankBallPosterior
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
public import PaperLib.LinearAlgebra.RankEnumeration

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Individual Security Definitions and Total-Variation Reductions for Low-Rank Masking

This module formalizes Definitions 3 and 4, the subrank probability $\beta_{n,r}$, and the
total-variation and transposition reductions used in Theorem 3 (Section 2.4, "Approximate
Individual Security") of Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2609_18876.rowSubmatrix`, `Papers.arxiv_2609_18876.colSubmatrix`,
  `Papers.arxiv_2609_18876.transpose_rowSubmatrix`,
  `Papers.arxiv_2609_18876.transpose_colSubmatrix`:
  row and column submatrices indexed by a `Finset` and their transposition identities.
- `Papers.arxiv_2609_18876.projUploadJointPMF`, `Papers.arxiv_2609_18876.projUploadProdPMF`:
  joint distribution $P_{M_T, X}$ and marginal product distribution $P_{M_T} P_X$ of a projected
  input view $M_T = \mathrm{proj}(A)$ and masked upload $X = A + R$.
- `Papers.arxiv_2609_18876.SatisfiesIndividualSecurity`,
  `Papers.arxiv_2609_18876.SatisfiesRowIndividualSecurity`,
  `Papers.arxiv_2609_18876.SatisfiesColIndividualSecurity`,
  `Papers.arxiv_2609_18876.satisfiesIndividualSecurity_iff_indepFun`,
  `Papers.arxiv_2609_18876.satisfiesIndividualSecurity_iff_eq_prod`:
  Definition 3, requiring $I(M_T; X) = 0$, and its equivalences with
  probabilistic independence and equality of joint and product laws.
-  `Papers.arxiv_2609_18876.uploadProjTvDist`,
  `Papers.arxiv_2609_18876.uploadProjTvDist_eq_probTvDist`,
  `Papers.arxiv_2609_18876.SatisfiesApproxIndividualSecurity`,
  `Papers.arxiv_2609_18876.SatisfiesApproxRowIndividualSecurity`,
  `Papers.arxiv_2609_18876.SatisfiesApproxColIndividualSecurity`,
  `Papers.arxiv_2609_18876.satisfiesApproxIndividualSecurity_zero_iff`:
  Definition 4, requiring $d_{\mathrm{TV}}(P_{M_T, X},
  P_{M_T} P_X) \le \varepsilon$, agreement with `ProbabilityTheory.probTvDist`, and recovery of
  exact $T$-individual security at $\varepsilon = 0$.
-  `Papers.arxiv_2609_18876.lowRankBallSubrankProb`,
  `Papers.arxiv_2609_18876.lowRankBallSubrankProb_eq_measureReal`:
  subrank probability $\beta_{n,r} = V_n(r-1)/V_n(r)$ of a Low-Rank Ball mask having rank $< r$.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.4:
  -  `\label{def:individual}` (lines 159–161):
  `Papers.arxiv_2609_18876.SatisfiesIndividualSecurity`,
    `Papers.arxiv_2609_18876.SatisfiesRowIndividualSecurity`,
    `Papers.arxiv_2609_18876.SatisfiesColIndividualSecurity`,
    `Papers.arxiv_2609_18876.satisfiesIndividualSecurity_iff_indepFun`,
    `Papers.arxiv_2609_18876.satisfiesIndividualSecurity_iff_eq_prod`.
  - `\label{def:approx-individual}` (lines 165–168): `Papers.arxiv_2609_18876.uploadProjTvDist`,
    `Papers.arxiv_2609_18876.uploadProjTvDist_eq_probTvDist`,
    `Papers.arxiv_2609_18876.SatisfiesApproxIndividualSecurity`,
    `Papers.arxiv_2609_18876.SatisfiesApproxRowIndividualSecurity`,
    `Papers.arxiv_2609_18876.SatisfiesApproxColIndividualSecurity`,
    `Papers.arxiv_2609_18876.satisfiesApproxIndividualSecurity_zero_iff`.
  - `\label{thm:rows}` (lines 174–176, proof lines 236–247):
    `Papers.arxiv_2609_18876.lowRankBallSubrankProb`,
    `Papers.arxiv_2609_18876.lowRankBallSubrankProb_eq_measureReal`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Row and Column Submatrices -/

section Submatrices

/-- Submatrix of `A : Matrix (Fin m) (Fin n) F` formed by the rows indexed by
`T : Finset (Fin m)`. -/
def rowSubmatrix {m n : ℕ} {F : Type*} (T : Finset (Fin m))
    (A : Matrix (Fin m) (Fin n) F) : Matrix T (Fin n) F :=
  A.submatrix Subtype.val id

/-- Definitional unfolding of `rowSubmatrix`. -/
theorem rowSubmatrix_def {m n : ℕ} {F : Type*} (T : Finset (Fin m))
    (A : Matrix (Fin m) (Fin n) F) :
    rowSubmatrix T A = A.submatrix Subtype.val id := rfl

/-- Pointwise evaluation of `rowSubmatrix T A`. -/
@[simp, grind =]
theorem rowSubmatrix_apply {m n : ℕ} {F : Type*} (T : Finset (Fin m))
    (A : Matrix (Fin m) (Fin n) F) (i : T) (j : Fin n) :
    rowSubmatrix T A i j = A i.1 j := rfl

/-- Submatrix of `A : Matrix (Fin m) (Fin n) F` formed by the columns indexed by
`T : Finset (Fin n)`. -/
def colSubmatrix {m n : ℕ} {F : Type*} (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) T F :=
  A.submatrix id Subtype.val

/-- Definitional unfolding of `colSubmatrix`. -/
theorem colSubmatrix_def {m n : ℕ} {F : Type*} (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) F) :
    colSubmatrix T A = A.submatrix id Subtype.val := rfl

/-- Pointwise evaluation of `colSubmatrix T A`. -/
@[simp, grind =]
theorem colSubmatrix_apply {m n : ℕ} {F : Type*} (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : T) :
    colSubmatrix T A i j = A i j.1 := rfl

/-- Transposing `rowSubmatrix T A` yields `colSubmatrix T Aᵀ`. -/
@[simp]
theorem transpose_rowSubmatrix {m n : ℕ} {F : Type*} (T : Finset (Fin m))
    (A : Matrix (Fin m) (Fin n) F) :
    (rowSubmatrix T A)ᵀ = colSubmatrix T Aᵀ := rfl

/-- Transposing `colSubmatrix T A` yields `rowSubmatrix T Aᵀ`. -/
@[simp]
theorem transpose_colSubmatrix {m n : ℕ} {F : Type*} (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) F) :
    (colSubmatrix T A)ᵀ = rowSubmatrix T Aᵀ := rfl

/-- `rowSubmatrix T` commutes with matrix subtraction. -/
@[simp]
theorem rowSubmatrix_sub {m n : ℕ} {F : Type*} [Sub F] (T : Finset (Fin m))
    (A B : Matrix (Fin m) (Fin n) F) :
    rowSubmatrix T (A - B) = rowSubmatrix T A - rowSubmatrix T B := rfl

/-- `rowSubmatrix T` associates with matrix multiplication on the left. -/
@[simp]
theorem rowSubmatrix_mul {m k n : ℕ} {F : Type*} [Mul F] [AddCommMonoid F]
    (T : Finset (Fin m)) (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    rowSubmatrix T (A * B) = rowSubmatrix T A * B := by
  ext i j; simp [Matrix.mul_apply]

end Submatrices

/-! ### Section 2: Projected Upload Joint and Marginal Product Distributions -/

section ProjectedDistributions

/-- Joint probability mass function $P_{M_T, X}$ of the projected message $M_T = \mathrm{proj}(A)$
and the masked upload $X = A + R$ for independent $A \sim p_A$ and $R \sim p_R$. -/
noncomputable def projUploadJointPMF {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    PMF (M × Matrix (Fin m) (Fin n) F) :=
  (singleUploadJointPMF pA pR).map fun ax ↦ (proj ax.1, ax.2)

/-- Definitional unfolding of `projUploadJointPMF`. -/
theorem projUploadJointPMF_def {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    projUploadJointPMF proj pA pR =
      (singleUploadJointPMF pA pR).map fun ax ↦ (proj ax.1, ax.2) := rfl

/-- Pointwise evaluation of `projUploadJointPMF proj pA pR` at `(mT, x)`. -/
@[simp, grind =]
theorem projUploadJointPMF_apply {m n : ℕ} {F M : Type*} [AddCommGroup F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F))
    (mT : M) (x : Matrix (Fin m) (Fin n) F) :
    projUploadJointPMF proj pA pR (mT, x) =
      (by
        classical
        exact ∑' a : Matrix (Fin m) (Fin n) F,
          if proj a = mT then pA a * pR (x - a) else 0) := by
  classical
  rw [projUploadJointPMF_def, PMF.map_apply, _root_.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  by_cases ha : proj a = mT
  · rw [ite_eq_left ha, tsum_eq_single x]
    · simp [ha]
    · intro x' hx'; simp [show (mT, x) ≠ (proj a, x') from fun h ↦ hx' (Prod.mk.inj h).2.symm]
  · rw [ite_eq_right ha]
    exact (tsum_congr fun x' ↦ by
      simp [show (mT, x) ≠ (proj a, x') from fun h ↦ ha (Prod.mk.inj h).1.symm]).trans tsum_zero

/-- Marginal product probability mass function $P_{M_T} P_X$ of the projected message
$M_T = \mathrm{proj}(A)$ and the masked upload $X = A + R$. -/
noncomputable def projUploadProdPMF {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    PMF (M × Matrix (Fin m) (Fin n) F) :=
  (pA.map proj).bind fun mT ↦ ((singleUploadJointPMF pA pR).map Prod.snd).map fun x ↦ (mT, x)

/-- Definitional unfolding of `projUploadProdPMF`. -/
theorem projUploadProdPMF_def {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    projUploadProdPMF proj pA pR =
      (pA.map proj).bind fun mT ↦
        ((singleUploadJointPMF pA pR).map Prod.snd).map fun x ↦ (mT, x) := rfl

/-- Pointwise evaluation of `projUploadProdPMF proj pA pR` at `(mT, x)`. -/
@[simp, grind =]
theorem projUploadProdPMF_apply {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F))
    (mT : M) (x : Matrix (Fin m) (Fin n) F) :
    projUploadProdPMF proj pA pR (mT, x) =
      (pA.map proj) mT * ((singleUploadJointPMF pA pR).map Prod.snd) x := by
  classical
  rw [projUploadProdPMF_def, PMF.bind_apply, tsum_eq_single mT]
  · rw [PMF.map_apply (fun x' ↦ (mT, x')), tsum_eq_single x]
    · simp
    · intro x' hx'; simp [show (mT, x) ≠ (mT, x') from fun h ↦ hx' (Prod.mk.inj h).2.symm]
  · intro mT' hmT'
    rw [PMF.map_apply (fun x' ↦ (mT', x')), mul_eq_zero]
    right; exact (tsum_congr fun x' ↦ by
      simp [show (mT, x) ≠ (mT', x') from fun h ↦ hmT' (Prod.mk.inj h).1.symm]).trans tsum_zero

private lemma map_fst_projUploadJointPMF {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    (projUploadJointPMF proj pA pR).map Prod.fst = pA.map proj := by
  have hfst : (singleUploadJointPMF pA pR).map Prod.fst = pA := by
    rw [singleUploadJointPMF_def, PMF.map_bind]
    have hconst : (fun a ↦ (pR.map fun rMat ↦ (a, a + rMat)).map Prod.fst) = PMF.pure := by
      funext a; rw [PMF.map_comp]; exact PMF.map_const _ a
    rw [hconst, PMF.bind_pure]
  have hcomp : (projUploadJointPMF proj pA pR).map Prod.fst =
      (singleUploadJointPMF pA pR).map (fun ax ↦ proj ax.1) := by
    rw [projUploadJointPMF_def, PMF.map_comp]; rfl
  rw [hcomp]
  change PMF.map (proj ∘ Prod.fst) (singleUploadJointPMF pA pR) = PMF.map proj pA
  rw [← PMF.map_comp (p := singleUploadJointPMF pA pR) Prod.fst proj, hfst]

end ProjectedDistributions

/-! ### Section 3: Exact Individual Security (Definition 3) -/

section IndividualSecurity

/-- **Definition 3**: For a projection `proj` extracting the protected
message $M_T = \mathrm{proj}(A)$ from $A \sim p_A$ and independent mask $R \sim p_R$ with upload
$X = A + R$, the scheme satisfies $T$-individual security with respect to $X$ if
$I(\mathrm{proj}(A); X) = 0$. -/
def SatisfiesIndividualSecurity {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) : Prop :=
  @InformationTheory.mutualInfoRV _ _ _ ⊤ ⊤ ⊤ (fun ax ↦ proj ax.1) Prod.snd
    (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR)) = 0

/-- Definitional unfolding of `SatisfiesIndividualSecurity`. -/
theorem satisfiesIndividualSecurity_def {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    SatisfiesIndividualSecurity proj pA pR =
      (@InformationTheory.mutualInfoRV _ _ _ ⊤ ⊤ ⊤ (fun ax ↦ proj ax.1) Prod.snd
        (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR)) = 0) := rfl

/-- Characterization of `SatisfiesIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesIndividualSecurity_iff {m n : ℕ} {F M : Type*} [Add F]
    {proj : Matrix (Fin m) (Fin n) F → M}
    {pA pR : PMF (Matrix (Fin m) (Fin n) F)} :
    SatisfiesIndividualSecurity proj pA pR ↔
      @InformationTheory.mutualInfoRV _ _ _ ⊤ ⊤ ⊤ (fun ax ↦ proj ax.1) Prod.snd
        (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR)) = 0 := Iff.rfl

/-- Specialization of `SatisfiesIndividualSecurity` to the row submatrix `rowSubmatrix T`
indexed by `T : Finset (Fin n)`. -/
def SatisfiesRowIndividualSecurity (n : ℕ) (F : Type*) [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) : Prop :=
  SatisfiesIndividualSecurity (rowSubmatrix T) pA pR

/-- Definitional unfolding of `SatisfiesRowIndividualSecurity`. -/
theorem satisfiesRowIndividualSecurity_def (n : ℕ) (F : Type*) [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) :
    SatisfiesRowIndividualSecurity n F T pA pR =
      SatisfiesIndividualSecurity (rowSubmatrix T) pA pR := rfl

/-- Characterization of `SatisfiesRowIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesRowIndividualSecurity_iff (n : ℕ) (F : Type*) [Add F]
    {T : Finset (Fin n)} {pA pR : PMF (Matrix (Fin n) (Fin n) F)} :
    SatisfiesRowIndividualSecurity n F T pA pR ↔
      SatisfiesIndividualSecurity (rowSubmatrix T) pA pR := Iff.rfl

/-- Specialization of `SatisfiesIndividualSecurity` to the column submatrix `colSubmatrix T`
indexed by `T : Finset (Fin n)`. -/
def SatisfiesColIndividualSecurity (n : ℕ) (F : Type*) [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) : Prop :=
  SatisfiesIndividualSecurity (colSubmatrix T) pA pR

/-- Definitional unfolding of `SatisfiesColIndividualSecurity`. -/
theorem satisfiesColIndividualSecurity_def (n : ℕ) (F : Type*) [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) :
    SatisfiesColIndividualSecurity n F T pA pR =
      SatisfiesIndividualSecurity (colSubmatrix T) pA pR := rfl

/-- Characterization of `SatisfiesColIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesColIndividualSecurity_iff (n : ℕ) (F : Type*) [Add F]
    {T : Finset (Fin n)} {pA pR : PMF (Matrix (Fin n) (Fin n) F)} :
    SatisfiesColIndividualSecurity n F T pA pR ↔
      SatisfiesIndividualSecurity (colSubmatrix T) pA pR := Iff.rfl

/-- Equivalence between `SatisfiesIndividualSecurity` and probabilistic independence
`ProbabilityTheory.IndepFun` of `proj A` and `X = A + R`. -/
theorem satisfiesIndividualSecurity_iff_indepFun {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    SatisfiesIndividualSecurity proj pA pR ↔
      @ProbabilityTheory.IndepFun _ _ _ ⊤ ⊤ ⊤ (fun ax ↦ proj ax.1) Prod.snd
        (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR)) := by
  rw [satisfiesIndividualSecurity_iff]
  exact @InformationTheory.mutualInfoRV_eq_zero_iff_indepFun _ _ _ ⊤ ⊤ ⊤
    (fun ax ↦ proj ax.1) Prod.snd (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR))
    (@PMF.toMeasure.isProbabilityMeasure _ ⊤ (singleUploadJointPMF pA pR))
    (@Measurable.aemeasurable _ _ ⊤ ⊤ _ _ (fun _ _ ↦ trivial))
    (@Measurable.aemeasurable _ _ ⊤ ⊤ _ _ (fun _ _ ↦ trivial))

private lemma isFiniteMeasure_toMeasure {α : Type*} (mα : MeasurableSpace α) (p : PMF α) :
    @MeasureTheory.IsFiniteMeasure α mα (@PMF.toMeasure α mα p) :=
  ⟨by rw [@MeasureTheory.measure_univ α mα (@PMF.toMeasure α mα p)
    (@PMF.toMeasure.isProbabilityMeasure α mα p)]; exact ENNReal.one_lt_top⟩

private lemma toMeasure_bind_map_prod {α β : Type*} (p : PMF α) (q : PMF β) :
    @PMF.toMeasure (α × β) (@Prod.instMeasurableSpace α β ⊤ ⊤)
        (p.bind fun a ↦ q.map fun b ↦ (a, b)) =
      @MeasureTheory.Measure.prod α β ⊤ ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure β ⊤ q) := by
  classical
  refine (@MeasureTheory.Measure.prod_eq α β ⊤ ⊤
    (@PMF.toMeasure α ⊤ p) (@MeasureTheory.IsFiniteMeasure.toSigmaFinite α ⊤ _
      (isFiniteMeasure_toMeasure ⊤ p))
    (@PMF.toMeasure β ⊤ q) (@MeasureTheory.IsFiniteMeasure.toSigmaFinite β ⊤ _
      (isFiniteMeasure_toMeasure ⊤ q)) _ fun s t _ _ ↦ ?_).symm
  rw [@PMF.toMeasure_apply α ⊤ p s trivial, @PMF.toMeasure_apply β ⊤ q t trivial,
    @PMF.toMeasure_apply (α × β) (@Prod.instMeasurableSpace α β ⊤ ⊤) _ (s ×ˢ t)
      (MeasurableSet.prod trivial trivial)]
  have hpt : ∀ z : α × β,
      (s ×ˢ t).indicator (p.bind fun a ↦ q.map fun b ↦ (a, b)) z =
        s.indicator p z.1 * t.indicator q z.2 := by
    rintro ⟨a, b⟩
    have hval : (p.bind fun a' ↦ q.map fun b' ↦ (a', b')) (a, b) = p a * q b := by
      rw [PMF.bind_apply, tsum_eq_single a]
      · rw [PMF.map_apply (fun b' ↦ (a, b')), tsum_eq_single b]
        · simp
        · intro b' hb'; simp [show (a, b) ≠ (a, b') from fun h ↦ hb' (Prod.mk.inj h).2.symm]
      · intro a' ha'
        rw [PMF.map_apply (fun b' ↦ (a', b')), mul_eq_zero]
        right; exact (tsum_congr fun b' ↦ by
          simp [show (a, b) ≠ (a', b') from fun h ↦ ha' (Prod.mk.inj h).1.symm]).trans tsum_zero
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [Set.mem_prod, ha, hb, hval]
  simp_rw [hpt]
  rw [tsum_prod' (f := fun z : α × β ↦ s.indicator p z.1 * t.indicator q z.2)]
  simp_rw [ENNReal.tsum_mul_left, mul_comm (s.indicator p _) (∑' b : β, t.indicator q b),
    ENNReal.tsum_mul_left, mul_comm]

/-- Equivalence between `SatisfiesIndividualSecurity` and equality of the joint distribution
`projUploadJointPMF proj pA pR` with the marginal product distribution
`projUploadProdPMF proj pA pR`. -/
theorem satisfiesIndividualSecurity_iff_eq_prod {m n : ℕ} {F M : Type*} [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    SatisfiesIndividualSecurity proj pA pR ↔
      projUploadJointPMF proj pA pR = projUploadProdPMF proj pA pR := by
  rw [satisfiesIndividualSecurity_iff]
  let mProd : MeasurableSpace (M × Matrix (Fin m) (Fin n) F) :=
    @Prod.instMeasurableSpace M (Matrix (Fin m) (Fin n) F) ⊤ ⊤
  have hmap : @PMF.toMeasure (M × Matrix (Fin m) (Fin n) F) mProd
      (projUploadJointPMF proj pA pR) =
      @MeasureTheory.Measure.map _ _ ⊤ mProd (fun ω ↦ (proj ω.1, ω.2))
        (@PMF.toMeasure _ ⊤ (singleUploadJointPMF pA pR)) := by
    rw [projUploadJointPMF_def]
    symm
    exact @PMF.toMeasure_map _ _ (fun ω ↦ (proj ω.1, ω.2)) ⊤ mProd
      (singleUploadJointPMF pA pR) fun _ _ ↦ trivial
  have hfst : @PMF.toMeasure M ⊤ (pA.map proj) =
      @MeasureTheory.Measure.fst M (Matrix (Fin m) (Fin n) F) ⊤ ⊤
        (@PMF.toMeasure (M × Matrix (Fin m) (Fin n) F) mProd
          (projUploadJointPMF proj pA pR)) := by
    rw [← map_fst_projUploadJointPMF proj pA pR]
    symm
    exact @PMF.toMeasure_map _ _ Prod.fst mProd ⊤
      (projUploadJointPMF proj pA pR) (@measurable_fst M (Matrix (Fin m) (Fin n) F) ⊤ ⊤)
  have hsnd : @PMF.toMeasure (Matrix (Fin m) (Fin n) F) ⊤
      ((singleUploadJointPMF pA pR).map Prod.snd) =
      @MeasureTheory.Measure.snd M (Matrix (Fin m) (Fin n) F) ⊤ ⊤
        (@PMF.toMeasure (M × Matrix (Fin m) (Fin n) F) mProd
          (projUploadJointPMF proj pA pR)) := by
    have hsnd_eq : (projUploadJointPMF proj pA pR).map Prod.snd =
        (singleUploadJointPMF pA pR).map Prod.snd := by
      rw [projUploadJointPMF_def, PMF.map_comp]; rfl
    rw [← hsnd_eq]
    symm
    exact @PMF.toMeasure_map _ _ Prod.snd mProd ⊤
      (projUploadJointPMF proj pA pR) (@measurable_snd M (Matrix (Fin m) (Fin n) F) ⊤ ⊤)
  rw [@InformationTheory.mutualInfoRV_def _ _ _ ⊤ ⊤ ⊤, ← hmap,
    @InformationTheory.mutualInfo_eq_zero_iff _ _ ⊤ ⊤ _
      (@PMF.toMeasure.isProbabilityMeasure _ mProd (projUploadJointPMF proj pA pR)),
    ← hfst, ← hsnd, ← toMeasure_bind_map_prod, ← projUploadProdPMF_def,
    @PMF.toMeasure_inj _ mProd]

end IndividualSecurity

/-! ### Section 4: Approximate Individual Security (Definition 4) -/

section ApproxIndividualSecurity

/-- Total variation distance $d_{\mathrm{TV}}(P_{M_T, X}, P_{M_T} P_X) = \frac{1}{2} \sum_z
|P_{M_T, X}(z) - P_{M_T}(z_1) P_X(z_2)|$ between the joint distribution of `(proj A, A + R)`
and the product of its marginals. -/
noncomputable def uploadProjTvDist {m n : ℕ} {F M : Type*} [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : M × Matrix (Fin m) (Fin n) F,
    |(projUploadJointPMF proj pA pR z).toReal - (projUploadProdPMF proj pA pR z).toReal|

/-- Definitional unfolding of `uploadProjTvDist`. -/
theorem uploadProjTvDist_def {m n : ℕ} {F M : Type*} [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    uploadProjTvDist proj pA pR =
      (1 / 2 : ℝ) * ∑ z : M × Matrix (Fin m) (Fin n) F,
        |(projUploadJointPMF proj pA pR z).toReal - (projUploadProdPMF proj pA pR z).toReal| :=
  rfl

/-- `uploadProjTvDist` is always nonnegative. -/
theorem uploadProjTvDist_nonneg {m n : ℕ} {F M : Type*} [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    0 ≤ uploadProjTvDist proj pA pR := by
  rw [uploadProjTvDist_def]; positivity

/-- Agreement between `uploadProjTvDist` and `ProbabilityTheory.probTvDist` on `PMF.toMeasure`. -/
theorem uploadProjTvDist_eq_probTvDist {m n : ℕ} {F M : Type*} [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    uploadProjTvDist proj pA pR =
      @ProbabilityTheory.probTvDist _ ⊤
        (@PMF.toMeasure _ ⊤ (projUploadJointPMF proj pA pR))
        (@PMF.toMeasure _ ⊤ (projUploadProdPMF proj pA pR)) := by
  let mProd : MeasurableSpace (M × Matrix (Fin m) (Fin n) F) := ⊤
  have hsing : @MeasurableSingletonClass (M × Matrix (Fin m) (Fin n) F) mProd :=
    ⟨fun _ ↦ trivial⟩
  have htv := @InformationTheory.probTvDist_eq_half_sum_abs
    (M × Matrix (Fin m) (Fin n) F) inferInstance mProd hsing
    (@PMF.toMeasure _ mProd (projUploadJointPMF proj pA pR))
    (@PMF.toMeasure _ mProd (projUploadProdPMF proj pA pR))
    (isFiniteMeasure_toMeasure mProd (projUploadJointPMF proj pA pR))
    (isFiniteMeasure_toMeasure mProd (projUploadProdPMF proj pA pR))
  rw [uploadProjTvDist_def, htv]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun z _ ↦ by
    rw [@MeasureTheory.measureReal_def _ mProd, @MeasureTheory.measureReal_def _ mProd,
      @PMF.toMeasure_apply_singleton _ mProd _ z trivial,
      @PMF.toMeasure_apply_singleton _ mProd _ z trivial])

/-- **Definition 4**: For $\varepsilon \ge 0$, the scheme
satisfies $\varepsilon$-approximate $T$-individual security with respect to `proj` and $X = A + R$
if $d_{\mathrm{TV}}(P_{M_T, X}, P_{M_T} P_X) \le \varepsilon$. -/
def SatisfiesApproxIndividualSecurity {m n : ℕ} {F M : Type*} [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ uploadProjTvDist proj pA pR ≤ ε

/-- Definitional unfolding of `SatisfiesApproxIndividualSecurity`. -/
theorem satisfiesApproxIndividualSecurity_def {m n : ℕ} {F M : Type*}
    [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) (ε : ℝ) :
    SatisfiesApproxIndividualSecurity proj pA pR ε =
      (0 ≤ ε ∧ uploadProjTvDist proj pA pR ≤ ε) := rfl

/-- Characterization of `SatisfiesApproxIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesApproxIndividualSecurity_iff {m n : ℕ} {F M : Type*}
    [Fintype F] [Fintype M] [Add F]
    {proj : Matrix (Fin m) (Fin n) F → M}
    {pA pR : PMF (Matrix (Fin m) (Fin n) F)} {ε : ℝ} :
    SatisfiesApproxIndividualSecurity proj pA pR ε ↔
      0 ≤ ε ∧ uploadProjTvDist proj pA pR ≤ ε := Iff.rfl

/-- Specialization of `SatisfiesApproxIndividualSecurity` to the row submatrix `rowSubmatrix T`
indexed by `T : Finset (Fin n)`. -/
def SatisfiesApproxRowIndividualSecurity (n : ℕ) (F : Type*) [Fintype F] [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) (ε : ℝ) : Prop :=
  SatisfiesApproxIndividualSecurity (rowSubmatrix T) pA pR ε

/-- Definitional unfolding of `SatisfiesApproxRowIndividualSecurity`. -/
theorem satisfiesApproxRowIndividualSecurity_def (n : ℕ) (F : Type*) [Fintype F] [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) (ε : ℝ) :
    SatisfiesApproxRowIndividualSecurity n F T pA pR ε =
      SatisfiesApproxIndividualSecurity (rowSubmatrix T) pA pR ε := rfl

/-- Characterization of `SatisfiesApproxRowIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesApproxRowIndividualSecurity_iff (n : ℕ) (F : Type*) [Fintype F] [Add F]
    {T : Finset (Fin n)} {pA pR : PMF (Matrix (Fin n) (Fin n) F)} {ε : ℝ} :
    SatisfiesApproxRowIndividualSecurity n F T pA pR ε ↔
      0 ≤ ε ∧ uploadProjTvDist (rowSubmatrix T) pA pR ≤ ε := Iff.rfl

/-- Specialization of `SatisfiesApproxIndividualSecurity` to the column submatrix `colSubmatrix T`
indexed by `T : Finset (Fin n)`. -/
def SatisfiesApproxColIndividualSecurity (n : ℕ) (F : Type*) [Fintype F] [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) (ε : ℝ) : Prop :=
  SatisfiesApproxIndividualSecurity (colSubmatrix T) pA pR ε

/-- Definitional unfolding of `SatisfiesApproxColIndividualSecurity`. -/
theorem satisfiesApproxColIndividualSecurity_def (n : ℕ) (F : Type*) [Fintype F] [Add F]
    (T : Finset (Fin n)) (pA pR : PMF (Matrix (Fin n) (Fin n) F)) (ε : ℝ) :
    SatisfiesApproxColIndividualSecurity n F T pA pR ε =
      SatisfiesApproxIndividualSecurity (colSubmatrix T) pA pR ε := rfl

/-- Characterization of `SatisfiesApproxColIndividualSecurity`. -/
@[simp, grind =]
theorem satisfiesApproxColIndividualSecurity_iff (n : ℕ) (F : Type*) [Fintype F] [Add F]
    {T : Finset (Fin n)} {pA pR : PMF (Matrix (Fin n) (Fin n) F)} {ε : ℝ} :
    SatisfiesApproxColIndividualSecurity n F T pA pR ε ↔
      0 ≤ ε ∧ uploadProjTvDist (colSubmatrix T) pA pR ≤ ε := Iff.rfl

/-- The case $\varepsilon = 0$ of approximate $T$-individual security recovers exact $T$-individual
security. -/
theorem satisfiesApproxIndividualSecurity_zero_iff {m n : ℕ} {F M : Type*}
    [Fintype F] [Fintype M] [Add F]
    (proj : Matrix (Fin m) (Fin n) F → M)
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    SatisfiesApproxIndividualSecurity proj pA pR 0 ↔
      SatisfiesIndividualSecurity proj pA pR := by
  rw [satisfiesApproxIndividualSecurity_iff, satisfiesIndividualSecurity_iff_eq_prod]
  have hzero : uploadProjTvDist proj pA pR = 0 ↔
      projUploadJointPMF proj pA pR = projUploadProdPMF proj pA pR := by
    rw [uploadProjTvDist_def, mul_eq_zero, or_iff_right (by norm_num),
      Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ abs_nonneg _)]
    refine ⟨fun hz ↦ ?_, fun heq z _ ↦ by rw [heq, sub_self, abs_zero]⟩
    ext z
    exact (ENNReal.toReal_eq_toReal_iff' ((projUploadJointPMF proj pA pR).apply_ne_top z)
      ((projUploadProdPMF proj pA pR).apply_ne_top z)).mp
      (sub_eq_zero.mp (abs_eq_zero.mp (hz z (Finset.mem_univ z))))
  exact ⟨fun ⟨_, hle⟩ ↦ hzero.mp (le_antisymm hle (uploadProjTvDist_nonneg proj pA pR)),
    fun heq ↦ ⟨le_rfl, (hzero.mpr heq).le⟩⟩

end ApproxIndividualSecurity

/-! ### Section 5: Subrank Probability and Total-Variation Reduction Helpers -/

section SubrankAndHelpers

/-- Subrank probability $\beta_{n,r} = V_n(r-1)/V_n(r)$ that a Low-Rank Ball mask of radius $r$
in $F^{n \times n}$ has rank strictly less than $r$ (defined as `0` when `r = 0`). -/
noncomputable def lowRankBallSubrankProb (n r : ℕ) (F : Type*) [Field F] [Fintype F] : ℝ :=
  if r = 0 then 0 else (rankBallVolume n n F (r - 1) : ℝ) / (rankBallVolume n n F r : ℝ)

/-- Definitional unfolding of `lowRankBallSubrankProb`. -/
theorem lowRankBallSubrankProb_def (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    lowRankBallSubrankProb n r F =
      if r = 0 then 0 else (rankBallVolume n n F (r - 1) : ℝ) / (rankBallVolume n n F r : ℝ) :=
  rfl

/-- For `0 < r`, `lowRankBallSubrankProb n r F` simplifies to
`(rankBallVolume n n F (r - 1) : ℝ) / (rankBallVolume n n F r : ℝ)`. -/
@[simp]
theorem lowRankBallSubrankProb_of_pos (n r : ℕ) (F : Type*) [Field F] [Fintype F]
    (hr : 0 < r) :
    lowRankBallSubrankProb n r F =
      (rankBallVolume n n F (r - 1) : ℝ) / (rankBallVolume n n F r : ℝ) := by
  rw [lowRankBallSubrankProb_def, ite_eq_right hr.ne']

/-- The subrank probability `lowRankBallSubrankProb n r F` equals the real probability under
`lowRankBallPMF n n F r` that the sampled matrix has rank strictly less than `r`. -/
theorem lowRankBallSubrankProb_eq_measureReal (n r : ℕ) (F : Type*) [Field F] [Fintype F] :
    lowRankBallSubrankProb n r F =
      (@MeasureTheory.Measure.real _ ⊤ (@PMF.toMeasure _ ⊤ (lowRankBallPMF n n F r))
        {M : Matrix (Fin n) (Fin n) F | M.rank < r}) := by
  classical
  let mMat : MeasurableSpace (Matrix (Fin n) (Fin n) F) := ⊤
  have hsing : @MeasurableSingletonClass (Matrix (Fin n) (Fin n) F) mMat := ⟨fun _ ↦ trivial⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [lowRankBallSubrankProb_def, ite_eq_left rfl,
      show {M : Matrix (Fin n) (Fin n) F | M.rank < 0} = ∅ from by ext M; simp,
      @MeasureTheory.measureReal_empty _ mMat]
  · rw [lowRankBallSubrankProb_of_pos n r F hr]
    have hset : {M : Matrix (Fin n) (Fin n) F | M.rank < r} =
        (rankBall n n F (r - 1) 0 : Set (Matrix (Fin n) (Fin n) F)) := by
      ext M; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_rankBall, zero_sub, Matrix.rank_neg]
      omega
    rw [hset, @MeasureTheory.measureReal_def _ mMat,
      @PMF.toMeasure_apply_finset _ mMat (lowRankBallPMF n n F r) hsing
        (rankBall n n F (r - 1) 0)]
    have hsum : ∑ M ∈ rankBall n n F (r - 1) 0, lowRankBallPMF n n F r M =
        (rankBallVolume n n F (r - 1) : ℝ≥0∞) / (rankBallVolume n n F r : ℝ≥0∞) := by
      have hterm : ∀ M ∈ rankBall n n F (r - 1) 0,
          lowRankBallPMF n n F r M = (rankBallVolume n n F r : ℝ≥0∞)⁻¹ := fun M hM ↦ by
        rw [mem_rankBall, zero_sub, Matrix.rank_neg] at hM
        have hle : M ∈ rankBall n n F r 0 := by
          rw [mem_rankBall, zero_sub, Matrix.rank_neg]
          omega
        rw [lowRankBallPMF_apply, ite_eq_left hle]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← rankBallVolume_def,
        div_eq_mul_inv]
    rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Total real probability mass of any PMF on a finite type equals `1`. -/
lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ z : α, (p z).toReal = 1 := by
  have htsum : (∑ z : α, p z) = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun z _ ↦ p.apply_ne_top z), htsum, ENNReal.toReal_one]

/-- Equivalence splitting `Fin n` into `T` and its complement `{i : Fin n // i ∉ T}`. -/
def eRowSplit (n : ℕ) (T : Finset (Fin n)) : T ⊕ {i : Fin n // i ∉ T} ≃ Fin n :=
  Equiv.sumCompl (· ∈ T)

/-- Definitional unfolding of `eRowSplit`. -/
theorem eRowSplit_def (n : ℕ) (T : Finset (Fin n)) :
    eRowSplit n T = Equiv.sumCompl (· ∈ T) := rfl

/-- Equivalence splitting an `n × m'` matrix into its `T`-row submatrix and complementary rows. -/
def matrixRowSplitEquiv (n m' : ℕ) (F : Type*) (T : Finset (Fin n)) :
    Matrix (Fin n) (Fin m') F ≃
      Matrix T (Fin m') F × Matrix {i : Fin n // i ∉ T} (Fin m') F where
  toFun A := (rowSubmatrix T A, A.submatrix Subtype.val id)
  invFun p := (Matrix.fromRows p.1 p.2).submatrix (eRowSplit n T).symm id
  left_inv A := by
    ext i j
    rcases h : (eRowSplit n T).symm i with k | k
    · have hk : k.1 = i := (by simpa [eRowSplit] using congrArg (eRowSplit n T) h : i = k.1).symm
      simp [h, hk]
    · have hk : k.1 = i := (by simpa [eRowSplit] using congrArg (eRowSplit n T) h : i = k.1).symm
      simp [h, hk]
  right_inv p := by ext i j <;> simp [eRowSplit]

private lemma card_filter_rowSubmatrix_eq (n m' : ℕ) (F : Type*) [Fintype F]
    (T : Finset (Fin n)) (aT : Matrix T (Fin m') F)
    [DecidablePred fun A : Matrix (Fin n) (Fin m') F ↦ rowSubmatrix T A = aT] :
    (Finset.univ.filter fun A : Matrix (Fin n) (Fin m') F ↦ rowSubmatrix T A = aT).card =
      Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin m') F) := by
  classical
  refine Finset.card_bij (fun A _ ↦ (matrixRowSplitEquiv n m' F T A).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun A₁ hA₁ A₂ hA₂ h ↦ (matrixRowSplitEquiv n m' F T).injective
      (Prod.ext ((Finset.mem_filter.mp hA₁).2.trans (Finset.mem_filter.mp hA₂).2.symm) h))
    (fun B _ ↦ ⟨(matrixRowSplitEquiv n m' F T).symm (aT, B),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Prod.fst ((matrixRowSplitEquiv n m' F T).apply_symm_apply (aT, B))⟩,
      congrArg Prod.snd ((matrixRowSplitEquiv n m' F T).apply_symm_apply (aT, B))⟩)

private lemma map_rowSubmatrix_uniformFintype (n m' : ℕ) (F : Type*) [Fintype F] [Zero F]
    (T : Finset (Fin n)) :
    (PMF.uniformFintype (Matrix (Fin n) (Fin m') F)).map (rowSubmatrix T) =
      PMF.uniformFintype (Matrix T (Fin m') F) := by
  classical
  ext aT
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hcard :
      (Fintype.card (Matrix (Fin n) (Fin m') F) : ℝ≥0∞) =
        (Fintype.card (Matrix T (Fin m') F) : ℝ≥0∞) *
          (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin m') F) : ℝ≥0∞) := by
    exact_mod_cast (show Fintype.card (Matrix (Fin n) (Fin m') F) =
      Fintype.card (Matrix T (Fin m') F) * Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin m') F)
      by rw [Fintype.card_congr (matrixRowSplitEquiv n m' F T), Fintype.card_prod])
  have hne0 : (Fintype.card (Matrix {i : Fin n // i ∉ T} (Fin m') F) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨0⟩)
  have hsum :
      (∑ A : Matrix (Fin n) (Fin m') F,
        @ite ℝ≥0∞ (aT = rowSubmatrix T A) (Classical.propDecidable _)
          (PMF.uniformFintype (Matrix (Fin n) (Fin m') F) A) 0) =
        ∑ A ∈ Finset.univ.filter (fun A ↦ rowSubmatrix T A = aT),
          (Fintype.card (Matrix (Fin n) (Fin m') F) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : rowSubmatrix T A = aT
    · rw [ite_eq_left hA.symm, ite_eq_left hA, PMF.uniformFintype_apply]
    · rw [ite_eq_right (fun h ↦ hA h.symm), ite_eq_right hA]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_filter_rowSubmatrix_eq, hcard,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_one]

/-- Reduction of row-submatrix upload total variation distance under uniform square input `A` to
the total variation distance between `R_T` and the uniform distribution on `F^{T × n}`. -/
lemma uploadProjTvDist_uniform_rows {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (T : Finset (Fin n)) (pR : PMF (Matrix (Fin n) (Fin n) F)) :
    uploadProjTvDist (rowSubmatrix T)
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pR =
      (1 / 2 : ℝ) * ∑ rT : Matrix T (Fin n) F,
        |((pR.map (rowSubmatrix T)) rT).toReal -
          (PMF.uniformFintype (Matrix T (Fin n) F) rT).toReal| := by
  classical
  let pUnif : PMF (Matrix (Fin n) (Fin n) F) := PMF.uniformFintype (Matrix (Fin n) (Fin n) F)
  let uT : PMF (Matrix T (Fin n) F) := PMF.uniformFintype (Matrix T (Fin n) F)
  let N : ℝ≥0∞ := (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ≥0∞)
  have hsnd : (singleUploadJointPMF pUnif pR).map Prod.snd = pUnif := by
    ext x; rw [PMF.map_apply, _root_.tsum_prod', PMF.uniformFintype_apply]
    calc (∑' a : Matrix (Fin n) (Fin n) F, ∑' x' : Matrix (Fin n) (Fin n) F,
            @ite ℝ≥0∞ (x = x') (Classical.propDecidable _)
              (singleUploadJointPMF pUnif pR (a, x')) 0)
        = ∑' a : Matrix (Fin n) (Fin n) F, N⁻¹ * pR (x - a) :=
          tsum_congr fun a ↦ (tsum_eq_single x fun x' hx' ↦ ite_eq_right (Ne.symm hx')).trans
            (by simp [singleUploadJointPMF_apply, pUnif, N, PMF.uniformFintype_apply])
      _ = N⁻¹ := by
          have hsub : (∑ b : Matrix (Fin n) (Fin n) F, pR (x - b)) = 1 :=
            (Equiv.sum_comp (Equiv.subLeft x) (fun r ↦ pR r)).trans
              ((tsum_fintype pR).symm.trans pR.tsum_coe)
          rw [ENNReal.tsum_mul_left, tsum_fintype, hsub, mul_one]
  have hjoint : ∀ aT x,
      projUploadJointPMF (rowSubmatrix T) pUnif pR (aT, x) =
        (pR.map (rowSubmatrix T)) (rowSubmatrix T x - aT) * N⁻¹ := fun aT x ↦ by
    rw [projUploadJointPMF_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    have h1 :
        (∑ a : Matrix (Fin n) (Fin n) F,
          @ite ℝ≥0∞ (rowSubmatrix T a = aT) (Classical.propDecidable _)
            (pUnif a * pR (x - a)) 0) =
          (∑ a : Matrix (Fin n) (Fin n) F,
            if rowSubmatrix T x - aT = rowSubmatrix T (x - a) then pR (x - a) else 0) * N⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have heq : (rowSubmatrix T a = aT) ↔
          (rowSubmatrix T x - aT = rowSubmatrix T (x - a)) := by
        rw [rowSubmatrix_sub]
        exact ⟨fun h ↦ by rw [h], fun h ↦ (sub_right_inj.mp h).symm⟩
      by_cases ha : rowSubmatrix T a = aT
      · rw [ite_eq_left ha, ite_eq_left (heq.mp ha), PMF.uniformFintype_apply, mul_comm]
      · rw [ite_eq_right ha, ite_eq_right (mt heq.mpr ha), zero_mul]
    have h2 :
        (∑ a : Matrix (Fin n) (Fin n) F,
          if rowSubmatrix T x - aT = rowSubmatrix T (x - a) then pR (x - a) else 0) =
          ∑ r' : Matrix (Fin n) (Fin n) F,
            @ite ℝ≥0∞ (rowSubmatrix T x - aT = rowSubmatrix T r') (Classical.propDecidable _)
              (pR r') 0 :=
      (Equiv.sum_comp (Equiv.subLeft x)
        (fun r' ↦ if rowSubmatrix T x - aT = rowSubmatrix T r' then pR r' else 0)).trans
        (Finset.sum_congr rfl fun r' _ ↦ by
          by_cases hr : rowSubmatrix T x - aT = rowSubmatrix T r'
          · rw [ite_eq_left hr, ite_eq_left hr]
          · rw [ite_eq_right hr, ite_eq_right hr])
    rw [h1, h2]
  rw [uploadProjTvDist_def, Fintype.sum_prod_type_right]
  have hsum_outer :
      (∑ x : Matrix (Fin n) (Fin n) F, ∑ aT : Matrix T (Fin n) F,
        |(projUploadJointPMF (rowSubmatrix T) pUnif pR (aT, x)).toReal -
          (projUploadProdPMF (rowSubmatrix T) pUnif pR (aT, x)).toReal|) =
        ∑ _x : Matrix (Fin n) (Fin n) F, (N⁻¹).toReal * ∑ rT : Matrix T (Fin n) F,
          |((pR.map (rowSubmatrix T)) rT).toReal - (uT rT).toReal| := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (∑ aT : Matrix T (Fin n) F,
            |(projUploadJointPMF (rowSubmatrix T) pUnif pR (aT, x)).toReal -
              (projUploadProdPMF (rowSubmatrix T) pUnif pR (aT, x)).toReal|)
        = (N⁻¹).toReal * ∑ aT : Matrix T (Fin n) F,
            |((pR.map (rowSubmatrix T)) (rowSubmatrix T x - aT)).toReal -
              (uT (rowSubmatrix T x - aT)).toReal| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun aT _ ↦ ?_
          rw [hjoint aT x, projUploadProdPMF_apply, map_rowSubmatrix_uniformFintype, hsnd,
            PMF.uniformFintype_apply]
          dsimp only [uT]
          rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul,
            ENNReal.toReal_mul, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      _ = (N⁻¹).toReal * ∑ rT : Matrix T (Fin n) F,
            |((pR.map (rowSubmatrix T)) rT).toReal - (uT rT).toReal| :=
          congrArg ((N⁻¹).toReal * ·)
            (Equiv.sum_comp (Equiv.subLeft (rowSubmatrix T x))
              (fun rT ↦ |((pR.map (rowSubmatrix T)) rT).toReal - (uT rT).toReal|))
  rw [hsum_outer, ← Finset.sum_mul]
  have hsumX : (∑ _x : Matrix (Fin n) (Fin n) F, (N⁻¹).toReal) = 1 := by
    dsimp only [N]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), ENNReal.toReal_one]
  rw [hsumX, one_mul]

/-- If `c * ν z ≤ μ z` pointwise for `c ≤ 1`, then `d_TV(μ, ν) ≤ 1 - c`. -/
lemma tvDist_le_one_sub_of_ge_mul {α : Type*} [Fintype α]
    (μ ν : PMF α) {c : ℝ} (hc1 : c ≤ 1)
    (hge : ∀ z : α, c * (ν z).toReal ≤ (μ z).toReal) :
    (1 / 2 : ℝ) * ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤ 1 - c := by
  have hsum : ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤ 2 * (1 - c) := by
    calc ∑ z : α, |(μ z).toReal - (ν z).toReal|
        ≤ ∑ z : α, (((μ z).toReal - c * (ν z).toReal) + (1 - c) * (ν z).toReal) :=
          Finset.sum_le_sum fun z _ ↦ by
            rw [show (μ z).toReal - (ν z).toReal =
              ((μ z).toReal - c * (ν z).toReal) - (1 - c) * (ν z).toReal by ring]
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (sub_nonneg.mpr (hge z)),
                abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc1) ENNReal.toReal_nonneg)])
      _ = 2 * (1 - c) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_toReal_pmf_eq_one μ, sum_toReal_pmf_eq_one ν]; ring
  linarith

/-- If `μ` and `ν` are constant on a nonempty event `E`, then `d_TV(μ, ν) ≤ 1 - min(μ(E), ν(E))`. -/
lemma tvDist_le_one_sub_min_of_const_on {α : Type*} [Fintype α]
    (μ ν : PMF α) (E : Finset α) (hE : E.Nonempty)
    (hμ : ∀ z₁ ∈ E, ∀ z₂ ∈ E, μ z₁ = μ z₂)
    (hν : ∀ z₁ ∈ E, ∀ z₂ ∈ E, ν z₁ = ν z₂) :
    (1 / 2 : ℝ) * ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤
      1 - min (∑ z ∈ E, (μ z).toReal) (∑ z ∈ E, (ν z).toReal) := by
  classical
  set αP : ℝ := ∑ z ∈ E, (μ z).toReal
  set βP : ℝ := ∑ z ∈ E, (ν z).toReal
  have hcard_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hconst_val : ∀ (p : PMF α) (hp : ∀ z₁ ∈ E, ∀ z₂ ∈ E, p z₁ = p z₂),
      ∀ z ∈ E, (p z).toReal = (∑ w ∈ E, (p w).toReal) / (E.card : ℝ) := fun p hp z hz ↦
    eq_div_of_mul_eq hcard_pos.ne' (by
      have hcongr : ∑ w ∈ E, (p w).toReal = ∑ _ ∈ E, (p z).toReal :=
        Finset.sum_congr rfl fun w hw ↦ congrArg ENNReal.toReal (hp w hw z hz)
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← hcongr])
  have hsumE : ∑ z ∈ E, |(μ z).toReal - (ν z).toReal| = |αP - βP| := by
    have hterm : ∀ z ∈ E, |(μ z).toReal - (ν z).toReal| = |αP - βP| / (E.card : ℝ) :=
      fun z hz ↦ by
        rw [hconst_val μ hμ z hz, hconst_val ν hν z hz, ← sub_div, abs_div, abs_of_pos hcard_pos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hout_eq : ∀ p : PMF α, ∑ z ∈ Finset.univ \ E, (p z).toReal = 1 - ∑ z ∈ E, (p z).toReal :=
    fun p ↦ by
      have hs := Finset.sum_sdiff (Finset.subset_univ E) (f := fun z ↦ (p z).toReal)
      rw [sum_toReal_pmf_eq_one p] at hs; linarith
  have hsum_out :
      ∑ z ∈ Finset.univ \ E, |(μ z).toReal - (ν z).toReal| ≤ (1 - αP) + (1 - βP) := by
    calc ∑ z ∈ Finset.univ \ E, |(μ z).toReal - (ν z).toReal|
        ≤ ∑ z ∈ Finset.univ \ E, ((μ z).toReal + (ν z).toReal) :=
          Finset.sum_le_sum fun z _ ↦ (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
      _ = (1 - αP) + (1 - βP) := by rw [Finset.sum_add_distrib, hout_eq μ, hout_eq ν]
  have htotal : ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤ |αP - βP| + (1 - αP) + (1 - βP) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ E)]; linarith
  have hmin : |αP - βP| + (1 - αP) + (1 - βP) = 2 * (1 - min αP βP) := by
    rcases le_total αP βP with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  linarith

/-- Convex-combination stability for total variation distance: `d_TV((1-β)μ₁ + β μ₂, ν) ≤
d_TV(μ₁, ν) + β`. -/
lemma tvDist_convex_comb_le {α : Type*} [Fintype α]
    (μ μ₁ μ₂ ν : PMF α) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hcomb : ∀ z : α, (μ z).toReal = (1 - β) * (μ₁ z).toReal + β * (μ₂ z).toReal) :
    (1 / 2 : ℝ) * ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤
      (1 / 2 : ℝ) * ∑ z : α, |(μ₁ z).toReal - (ν z).toReal| + β := by
  have hsum1_nn : 0 ≤ ∑ z : α, |(μ₁ z).toReal - (ν z).toReal| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum :
      ∑ z : α, |(μ z).toReal - (ν z).toReal| ≤
        (1 - β) * ∑ z : α, |(μ₁ z).toReal - (ν z).toReal| + 2 * β := by
    calc ∑ z : α, |(μ z).toReal - (ν z).toReal|
        ≤ ∑ z : α,
            ((1 - β) * |(μ₁ z).toReal - (ν z).toReal| + β * ((μ₂ z).toReal + (ν z).toReal)) :=
          Finset.sum_le_sum fun z _ ↦ by
            rw [show (μ z).toReal - (ν z).toReal =
              (1 - β) * ((μ₁ z).toReal - (ν z).toReal) + β * ((μ₂ z).toReal - (ν z).toReal) by
                rw [hcomb z]; ring]
            have htri := abs_add_le
              ((1 - β) * ((μ₁ z).toReal - (ν z).toReal)) (β * ((μ₂ z).toReal - (ν z).toReal))
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ1), abs_of_nonneg hβ0] at htri
            have h2 : |(μ₂ z).toReal - (ν z).toReal| ≤ (μ₂ z).toReal + (ν z).toReal :=
              (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
            nlinarith
      _ = (1 - β) * ∑ z : α, |(μ₁ z).toReal - (ν z).toReal| + 2 * β := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal_pmf_eq_one μ₂,
            sum_toReal_pmf_eq_one ν]; ring
  nlinarith

/-- Full row-rank probability $p_{k,d} = \prod_{j=0}^{k-1} (1 - q^{j - d})$ of a uniform
$k \times d$ matrix over $\mathbb{F}_q$. -/
noncomputable def fullRowRankProb (k d : ℕ) (q : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - q ^ ((j : ℤ) - (d : ℤ)))

/-- Definitional unfolding of `fullRowRankProb`. -/
theorem fullRowRankProb_def (k d : ℕ) (q : ℝ) :
    fullRowRankProb k d q = ∏ j ∈ Finset.range k, (1 - q ^ ((j : ℤ) - (d : ℤ))) := rfl

/-- Nonnegativity of `fullRowRankProb k d q` for `1 ≤ q` and `k ≤ d`. -/
lemma fullRowRankProb_nonneg {k d : ℕ} {q : ℝ} (hq : 1 ≤ q) (hkd : k ≤ d) :
    0 ≤ fullRowRankProb k d q :=
  Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr
    ((zpow_le_zpow_right₀ hq (by have := Finset.mem_range.mp hj; omega)).trans_eq (zpow_zero q))

/-- Upper bound `fullRowRankProb k d q ≤ 1` for `1 ≤ q` and `k ≤ d`. -/
lemma fullRowRankProb_le_one {k d : ℕ} {q : ℝ} (hq : 1 ≤ q) (hkd : k ≤ d) :
    fullRowRankProb k d q ≤ 1 := by
  have hind : ∀ s : Finset ℕ, (∀ j ∈ s, j < d) →
      0 ≤ ∏ j ∈ s, (1 - q ^ ((j : ℤ) - (d : ℤ))) ∧
        ∏ j ∈ s, (1 - q ^ ((j : ℤ) - (d : ℤ))) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert j s hj ih =>
      intro hs
      rw [Finset.prod_insert hj]
      have hj0 : 0 ≤ 1 - q ^ ((j : ℤ) - (d : ℤ)) := sub_nonneg.mpr
        ((zpow_le_zpow_right₀ hq (by have := hs j (Finset.mem_insert_self j s); omega)).trans_eq
          (zpow_zero q))
      have hj1 : 1 - q ^ ((j : ℤ) - (d : ℤ)) ≤ 1 :=
        sub_le_self 1 (zpow_nonneg (zero_le_one.trans hq) _)
      obtain ⟨hs0, hs1⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      exact ⟨mul_nonneg hj0 hs0, (mul_le_mul_of_nonneg_right hj1 hs0).trans (by simpa using hs1)⟩
  exact (hind (Finset.range k) fun j hj ↦ (Finset.mem_range.mp hj).trans_le hkd).2

/-- Monotonicity of `fullRowRankProb k d q` in the column count `d`. -/
lemma fullRowRankProb_mono_right {k d₁ d₂ : ℕ} {q : ℝ}
    (hq : 1 ≤ q) (hkd : k ≤ d₁) (hd : d₁ ≤ d₂) :
    fullRowRankProb k d₁ q ≤ fullRowRankProb k d₂ q := by
  have hind : ∀ s : Finset ℕ, (∀ j ∈ s, j < d₁) →
      ∏ j ∈ s, (1 - q ^ ((j : ℤ) - (d₁ : ℤ))) ≤
        ∏ j ∈ s, (1 - q ^ ((j : ℤ) - (d₂ : ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert j s hj ih =>
      intro hs
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hj0 : 0 ≤ 1 - q ^ ((j : ℤ) - (d₁ : ℤ)) := sub_nonneg.mpr
        ((zpow_le_zpow_right₀ hq (by have := hs j (Finset.mem_insert_self j s); omega)).trans_eq
          (zpow_zero q))
      have hj_le : 1 - q ^ ((j : ℤ) - (d₁ : ℤ)) ≤ 1 - q ^ ((j : ℤ) - (d₂ : ℤ)) :=
        sub_le_sub_left (zpow_le_zpow_right₀ hq (by omega)) 1
      have hs0 : 0 ≤ ∏ i ∈ s, (1 - q ^ ((i : ℤ) - (d₁ : ℤ))) :=
        Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr
          ((zpow_le_zpow_right₀ hq
            (by have := hs i (Finset.mem_insert_of_mem hi); omega)).trans_eq (zpow_zero q))
      exact mul_le_mul hj_le (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) hs0
        (hj0.trans hj_le)
  exact hind (Finset.range k) fun j hj ↦ (Finset.mem_range.mp hj).trans_le hkd

/-- Union-bound geometric estimate $1 - p_{k,r} \le \frac{q^{k-r}}{q - 1}$ for `1 < q` and
`k ≤ r`. -/
lemma one_sub_fullRowRankProb_le {k r : ℕ} {q : ℝ} (hq : 1 < q) (hkr : k ≤ r) :
    1 - fullRowRankProb k r q ≤ q ^ ((k : ℤ) - (r : ℤ)) / (q - 1) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hweier : 1 - ∑ j ∈ Finset.range k, q ^ ((j : ℤ) - (r : ℤ)) ≤ fullRowRankProb k r q := by
    have hind : ∀ s : Finset ℕ, (∀ j ∈ s, j < r) →
        1 - ∑ j ∈ s, q ^ ((j : ℤ) - (r : ℤ)) ≤ ∏ j ∈ s, (1 - q ^ ((j : ℤ) - (r : ℤ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert j s hj ih =>
        intro hs; rw [Finset.sum_insert hj, Finset.prod_insert hj]
        have hj_le : q ^ ((j : ℤ) - (r : ℤ)) ≤ 1 :=
          (zpow_le_zpow_right₀ hq.le (by have := hs j (Finset.mem_insert_self j s); omega)).trans_eq
            (zpow_zero q)
        have hs0 : 0 ≤ ∑ i ∈ s, q ^ ((i : ℤ) - (r : ℤ)) :=
          Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (zero_le_one.trans hq.le) _
        have hmul := mul_le_mul_of_nonneg_left
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)) (sub_nonneg.mpr hj_le)
        nlinarith [zpow_nonneg (zero_le_one.trans hq.le) ((j : ℤ) - (r : ℤ))]
    exact hind (Finset.range k) fun j hj ↦ (Finset.mem_range.mp hj).trans_le hkr
  have hgeom : (q - 1) * ∑ j ∈ Finset.range k, q ^ ((j : ℤ) - (r : ℤ)) =
      q ^ ((k : ℤ) - (r : ℤ)) - q ^ (-(r : ℤ)) := by
    have hterm : ∀ j ∈ Finset.range k,
        q ^ ((j : ℤ) - (r : ℤ)) = q ^ j * q ^ (-(r : ℤ)) := fun j _ ↦ by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      show (q - 1) * ((∑ j ∈ Finset.range k, q ^ j) * q ^ (-(r : ℤ))) =
        ((∑ j ∈ Finset.range k, q ^ j) * (q - 1)) * q ^ (-(r : ℤ)) by ring,
      geom_sum_mul, sub_mul, one_mul, ← zpow_natCast q k, ← zpow_add₀ hq0, ← sub_eq_add_neg]
  have hr_pos : 0 < q ^ (-(r : ℤ)) := zpow_pos (zero_lt_one.trans hq) _
  have hsum_le : ∑ j ∈ Finset.range k, q ^ ((j : ℤ) - (r : ℤ)) ≤
      q ^ ((k : ℤ) - (r : ℤ)) / (q - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hq), mul_comm, hgeom]; linarith
  linarith

/-- Fraction of full-row-rank `m × Fin d` matrices over `F` equals
`fullRowRankProb (Fintype.card m) d (Fintype.card F)`. -/
lemma card_rankFinset_fullRowRank_div {m F : Type*} [Fintype m] [DecidableEq m]
    [Field F] [Fintype F] (d : ℕ) (_hmd : Fintype.card m ≤ d) :
    ((Matrix.rankFinset m (Fin d) F (Fintype.card m)).card : ℝ) /
        (Fintype.card (Matrix m (Fin d) F) : ℝ) =
      fullRowRankProb (Fintype.card m) d (Fintype.card F) := by
  let k : ℕ := Fintype.card m
  let q : ℚ := (Fintype.card F : ℚ)
  have hq : (1 : ℚ) < q := by
    change (1 : ℚ) < (Fintype.card F : ℚ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hrat : ((Matrix.rankFinset m (Fin d) F k).card : ℚ) /
      (Fintype.card (Matrix m (Fin d) F) : ℚ) =
      ∏ j ∈ Finset.range k, (1 - q ^ ((j : ℤ) - (d : ℤ))) := by
    rw [Matrix.card_rankFinset_eq_prod_rat (m := m) (n := Fin d) (F := F) k, Fintype.card_fin]
    have hnum :
        (∏ j ∈ Finset.range k, ((q ^ k - q ^ j) * (q ^ d - q ^ j)) / (q ^ k - q ^ j)) =
          ∏ j ∈ Finset.range k, (q ^ d - q ^ j) :=
      Finset.prod_congr rfl fun j hj ↦ mul_div_cancel_left₀ _
        (sub_ne_zero.mpr (pow_lt_pow_right₀ hq (Finset.mem_range.mp hj)).ne')
    have hden : (Fintype.card (Matrix m (Fin d) F) : ℚ) = ∏ _j ∈ Finset.range k, q ^ d := by
      have hcard : Fintype.card (Matrix m (Fin d) F) = Fintype.card F ^ (k * d) := by
        change Fintype.card (m → Fin d → F) = _
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hcard, Nat.cast_pow, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [sub_div, div_self (pow_ne_zero d hq0), ← zpow_natCast q j, ← zpow_natCast q d,
        ← zpow_sub₀ hq0]
  have hreal := congrArg (Rat.cast (K := ℝ)) hrat
  simpa [k, q, fullRowRankProb] using hreal

end SubrankAndHelpers

end

end Papers.arxiv_2609_18876
