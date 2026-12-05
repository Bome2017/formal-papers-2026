module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.TotalOrthogonality
public import Papers.arxiv_2610_08664.SampleLCD
public import Papers.arxiv_2610_08664.SelfOrthogonalSampling

import PaperLib.Algebra.BigOperators.Weierstrass
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Ring

/-!
# Total-Hull Code Sampling (`SampleTotal`)

Formalizes Section 5.1 (`def:algo:sampletotal`, `fig:algo:sampletotal`, `thm:algo:sampletotal`,
and the subsequent distribution remark) of Albrecht–Benčina–Lai (`arXiv:2610.08664v1`) under
standard Lean axioms:

1. **Matrix projection, lifting, and total-hull algebra**: `projCodeMat`, `liftHullMat`, and
   `stackLiftMat`, proving that projecting a full-rank Euclidean LCD matrix over `K` to `F` is
   never self-orthogonal, that lifting `F`-linearly independent rows yields `K`-linearly
   independent rows, and that stacking the lifted hull matrix with an LCD matrix (and applying
   any `U ∈ GL_k(K)`) produces a full-rank `[n, k]`-code over `K` with exact total hull dimension
   `h`, Euclidean hull dimension `h`, and Euclidean square class `χ`.
2. **Algorithm `SampleTotal` (`def:algo:sampletotal`, `fig:algo:sampletotal`)**:
   `sampleTotalHullTrial`, `sampleTotalStage2`, and `sampleTotal`, sampling an LCD `(k - h) × n`
   matrix over `K`, projecting to `F`, iteratively extending by `h * d` Euclidean self-orthogonal
   dual vectors outside the hull over `F`, lifting `d` rows at a time to `K`, stacking with the
   LCD block, and randomizing by `GL_k(K)`.
3. **Correctness and failure-probability analysis (`thm:algo:sampletotal` & Remark)**:
   `sampleTotal_support_spec`, `sampleTotal_none_eq_one_iff`, `sampleTotal_none_lt_one`,
   `sampleTotal_none_le_weierstrass`, and `condSomePMF_sampleTotal_support_subset`, together with
   concrete witnesses over `GaloisField 3 2 / ZMod 3` and the impossible self-dual abort witness
   over `GaloisField 3 3 / ZMod 3`.

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`):
  `\label{def:algo:sampletotal}`, `\label{fig:algo:sampletotal}`,
  `\label{thm:algo:sampletotal}`, and the remark following `thm:algo:sampletotal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal

/-! ### 1. Matrix Projection, Lifting, and Total-Hull Algebraic Core -/

section MatrixProjLift

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Project an `m × n` matrix `T` over `K` to an `(m * pb.dim) × n` matrix over `F` by stacking
the `pb.dim × n` coefficient embeddings `vecCoefEmbed pb (T.row i)` vertically
(`fig:algo:sampletotal` row-projection step). -/
def projCodeMat (pb : PowerBasis F K) {m n : ℕ} (T : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin (m * pb.dim)) (Fin n) F :=
  Matrix.of fun r j ↦
    let ij := finProdFinEquiv.symm r
    vecCoefEmbed pb (T.row ij.1) ij.2 j

/-- Definitional expansion of `projCodeMat`. -/
theorem projCodeMat_def (pb : PowerBasis F K) {m n : ℕ} (T : Matrix (Fin m) (Fin n) K) :
    projCodeMat pb T =
      Matrix.of fun r j ↦
        let ij := finProdFinEquiv.symm r
        vecCoefEmbed pb (T.row ij.1) ij.2 j :=
  projCodeMat.eq_def pb T

/-- Entry formula for `projCodeMat`. -/
@[simp, grind =] theorem projCodeMat_apply (pb : PowerBasis F K) {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) K) (r : Fin (m * pb.dim)) (j : Fin n) :
    projCodeMat pb T r j =
      coefProj pb (finProdFinEquiv.symm r).2 (T (finProdFinEquiv.symm r).1 j) := by
  rw [projCodeMat_def, Matrix.of_apply, vecCoefEmbed_apply]; rfl

/-- Row `(i, t)` of `projCodeMat pb T` is the `t`-th coefficient projection of `T.row i`. -/
@[simp] theorem projCodeMat_row_finProdFinEquiv (pb : PowerBasis F K) {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) K) (i : Fin m) (t : Fin pb.dim) :
    (projCodeMat pb T).row (finProdFinEquiv (i, t)) = vecCoefProj pb t (T.row i) := by
  ext j; simp [Matrix.row_apply, projCodeMat_apply]

/-- Lift an `(h * pb.dim) × n` matrix `H` over `F` to an `h × n` matrix over `K` by applying
`vecCoefLift pb` to each consecutive block of `pb.dim` rows (`fig:algo:sampletotal` lift step). -/
def liftHullMat (pb : PowerBasis F K) {h n : ℕ} (H : Matrix (Fin (h * pb.dim)) (Fin n) F) :
    Matrix (Fin h) (Fin n) K :=
  Matrix.of fun i ↦
    vecCoefLift pb (Matrix.of fun t j ↦ H (finProdFinEquiv (i, t)) j)

/-- Definitional expansion of `liftHullMat`. -/
theorem liftHullMat_def (pb : PowerBasis F K) {h n : ℕ} (H : Matrix (Fin (h * pb.dim)) (Fin n) F) :
    liftHullMat pb H =
      Matrix.of fun i ↦
        vecCoefLift pb (Matrix.of fun t j ↦ H (finProdFinEquiv (i, t)) j) :=
  liftHullMat.eq_def pb H

/-- Entry formula for `liftHullMat`. -/
@[simp, grind =] theorem liftHullMat_apply (pb : PowerBasis F K) {h n : ℕ}
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (i : Fin h) (j : Fin n) :
    liftHullMat pb H i j =
      ∑ t : Fin pb.dim, H (finProdFinEquiv (i, t)) j • pb.gen ^ (t : ℕ) := by
  rw [liftHullMat_def, Matrix.of_apply, vecCoefLift_apply]; rfl

/-- The `i`-th row of `liftHullMat pb H` lifts the `i`-th `pb.dim`-row block of `H`. -/
@[simp] theorem vecCoefEmbed_liftHullMat_row (pb : PowerBasis F K) {h n : ℕ}
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (i : Fin h) :
    vecCoefEmbed pb ((liftHullMat pb H).row i) =
      Matrix.of fun t j ↦ H (finProdFinEquiv (i, t)) j := by
  rw [liftHullMat_def, Matrix.row_of, vecCoefEmbed_vecCoefLift]

/-- Projecting `liftHullMat pb H` back to `F` recovers `H`. -/
@[simp] theorem projCodeMat_liftHullMat (pb : PowerBasis F K) {h n : ℕ}
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) :
    projCodeMat pb (liftHullMat pb H) = H := by
  ext r j
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hrow := congrArg (fun M : Matrix (Fin pb.dim) (Fin n) F ↦ M t j)
    (vecCoefEmbed_liftHullMat_row pb H i)
  simpa [projCodeMat_apply, vecCoefEmbed_apply] using hrow

/-- Lifting `projCodeMat pb T` back to `K` recovers `T`. -/
@[simp] theorem liftHullMat_projCodeMat (pb : PowerBasis F K) {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) K) :
    liftHullMat pb (projCodeMat pb T) = T := by
  ext i j; rw [liftHullMat_apply]
  have hterm : ∀ t : Fin pb.dim,
      projCodeMat pb T (finProdFinEquiv (i, t)) j = coefProj pb t (T i j) := fun t ↦ by
    simp [projCodeMat_apply]
  simp_rw [hterm]; exact sum_coefProj_smul_pow pb (T i j)

/-- The `F`-code generated by `projCodeMat pb T` is the supremum of the coefficient codes of the
rows of `T`. -/
theorem projCodeMat_generatedBy (pb : PowerBasis F K) {m n : ℕ} (T : Matrix (Fin m) (Fin n) K) :
    (projCodeMat pb T).generatedBy = ⨆ i : Fin m, coefCode pb (T.row i) := by
  rw [Matrix.generatedBy_eq_span_rows]
  simp_rw [coefCode_eq_span_vecCoefProj]
  rw [← Submodule.span_iUnion]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    exact ⟨i, t, (projCodeMat_row_finProdFinEquiv pb T i t).symm⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨finProdFinEquiv (i, t), projCodeMat_row_finProdFinEquiv pb T i t⟩

/-- The `F`-code generated by `H` equals the supremum of the coefficient codes of the rows of
`liftHullMat pb H`. -/
theorem generatedBy_eq_iSup_coefCode_liftHullMat (pb : PowerBasis F K) {h n : ℕ}
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) :
    H.generatedBy = ⨆ i : Fin h, coefCode pb ((liftHullMat pb H).row i) := by
  simpa only [projCodeMat_liftHullMat] using projCodeMat_generatedBy pb (liftHullMat pb H)

/-- The coefficient code of the `i`-th row of `liftHullMat pb H` is the `F`-span of the `i`-th
block of `pb.dim` rows of `H`. -/
theorem coefCode_liftHullMat_row (pb : PowerBasis F K) {h n : ℕ}
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (i : Fin h) :
    coefCode pb ((liftHullMat pb H).row i) =
      Submodule.span F (Set.range fun t : Fin pb.dim ↦ H.row (finProdFinEquiv (i, t))) := by
  rw [coefCode_def, vecCoefEmbed_liftHullMat_row, Matrix.generatedBy_eq_span_rows]; rfl

/-- Dimension upper bound on `(projCodeMat pb T).generatedBy`. -/
theorem finrank_projCodeMat_le (pb : PowerBasis F K) {m n : ℕ} (T : Matrix (Fin m) (Fin n) K) :
    Module.finrank F (projCodeMat pb T).generatedBy ≤ m * pb.dim := by
  rw [Matrix.finrank_generatedBy]
  simpa using Matrix.rank_le_card_height (projCodeMat pb T)

/-- Scaling a vector `x : Fin n → K` by `c : K` keeps every coefficient projection inside
`coefCode pb x`. -/
theorem vecCoefProj_smul_mem_coefCode (pb : PowerBasis F K) {n : ℕ} (r : Fin pb.dim)
    (c : K) (x : Fin n → K) :
    vecCoefProj pb r (c • x) ∈ coefCode pb x := by
  rw [mem_coefCode_iff_exists_linearMap]
  refine ⟨(coefProj pb r).comp (LinearMap.mulLeft F c), funext fun j ↦ ?_⟩
  simp [vecCoefProj_apply, LinearMap.mulLeft_apply]

/-- Key `F`-independence to `K`-independence lemma: if the rows of `H : Matrix (Fin (h * pb.dim))
(Fin n) F` are `F`-linearly independent, then the rows of `liftHullMat pb H` are `K`-linearly
independent. -/
theorem linearIndependent_liftHullMat_row (pb : PowerBasis F K) {h n : ℕ}
    {H : Matrix (Fin (h * pb.dim)) (Fin n) F} (hli : LinearIndependent F H.row) :
    LinearIndependent K (liftHullMat pb H).row := by
  have hd_pos : 0 < pb.dim := by
    have : Module.Finite F K := pb.finite
    rw [← pb.finrank]; exact Module.finrank_pos
  rw [Fintype.linearIndependent_iff]; intro α hα a
  have hsmul0 : α a • (liftHullMat pb H).row a = 0 := by
    apply (vecCoefEmbed pb).injective; rw [map_zero]; ext r j
    have hrep : ∀ i : Fin h, ∃ g : Fin pb.dim → F,
        vecCoefProj pb r (α i • (liftHullMat pb H).row i) =
          ∑ t : Fin pb.dim, g t • H.row (finProdFinEquiv (i, t)) := fun i ↦ by
      have hmem := vecCoefProj_smul_mem_coefCode pb r (α i) ((liftHullMat pb H).row i)
      rw [coefCode_liftHullMat_row, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem; exact ⟨c, hc.symm⟩
    choose g hg using hrep
    have hcsum : ∑ p : Fin h × Fin pb.dim, g p.1 p.2 • H.row (finProdFinEquiv p) = 0 := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin h, ∑ t : Fin pb.dim, g i t • H.row (finProdFinEquiv (i, t))
          = ∑ i : Fin h, vecCoefProj pb r (α i • (liftHullMat pb H).row i) :=
            Finset.sum_congr rfl fun i _ ↦ (hg i).symm
        _ = vecCoefProj pb r (∑ i : Fin h, α i • (liftHullMat pb H).row i) := (map_sum _ _ _).symm
        _ = 0 := by rw [hα, map_zero]
    have hg0 := Fintype.linearIndependent_iff.mp
      (hli.comp finProdFinEquiv finProdFinEquiv.injective) (fun p ↦ g p.1 p.2) hcsum
    have hva : vecCoefProj pb r (α a • (liftHullMat pb H).row a) = 0 := by
      rw [hg a]; exact Finset.sum_eq_zero fun t _ ↦ by rw [hg0 (a, t), zero_smul]
    simpa [vecCoefEmbed_apply, vecCoefProj_apply] using congrFun hva j
  have hrow_ne : (liftHullMat pb H).row a ≠ 0 := fun h0 ↦ by
    have hemb := congrArg (fun x ↦ vecCoefEmbed pb x ⟨0, hd_pos⟩) h0
    rw [vecCoefEmbed_liftHullMat_row, map_zero] at hemb
    exact hli.ne_zero (finProdFinEquiv (a, ⟨0, hd_pos⟩)) (funext fun j ↦ congrFun hemb j)
  exact (smul_eq_zero.mp hsmul0).resolve_right hrow_ne

/-- If `T` is a full-row-rank Euclidean LCD `m × n` matrix over `K` with `0 < m`, then its
coefficient projection `(projCodeMat pb T).generatedBy` over `F` is NOT Euclidean self-orthogonal.
This guarantees hull co-dimension `≥ 3` at every step of Stage 2 whenever `h < k`. -/
theorem not_isSelfOrthogonal_projCodeMat [Finite F] [Finite K] (pb : PowerBasis F K)
    {m n : ℕ} (hm : 0 < m) {T : Matrix (Fin m) (Fin n) K} (hli : LinearIndependent K T.row)
    (hLCD : T.generatedBy.IsLCD) :
    ¬ (projCodeMat pb T).generatedBy.IsSelfOrthogonal := by
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite K
  intro hso
  let i₀ : Fin m := ⟨0, hm⟩
  have horth_row : ∀ j : Fin m, T.row j ⬝ᵥ T.row i₀ = 0 := fun j ↦ by
    have hle : coefCode pb (T.row j) ≤ (coefCode pb (T.row i₀)).euclideanDual := by
      have h1 : coefCode pb (T.row j) ≤ (projCodeMat pb T).generatedBy := by
        rw [projCodeMat_generatedBy]; exact le_iSup (fun i ↦ coefCode pb (T.row i)) j
      have h2 : coefCode pb (T.row i₀) ≤ (projCodeMat pb T).generatedBy := by
        rw [projCodeMat_generatedBy]; exact le_iSup (fun i ↦ coefCode pb (T.row i)) i₀
      exact h1.trans (hso.le_euclideanDual.trans (Submodule.euclideanDual_antitone h2))
    have htot := (isTotallyOrthogonalVec_iff F K _ _).mp
      ((isTotallyOrthogonalVec_iff_coefCode_le_euclideanDual F K pb (T.row j) (T.row i₀)).mpr hle)
    simpa [galoisInner_zero] using htot 0
  have hmem_dual : T.row i₀ ∈ T.generatedBy.euclideanDual := by
    rw [Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
    rintro _ ⟨j, rfl⟩; exact horth_row j
  exact hli.ne_zero i₀
    (hLCD.eq_zero_of_mem_of_mem_euclideanDual (Matrix.row_mem_generatedBy T i₀) hmem_dual)

/-- Strict inequality `finrank (projCodeMat pb T).generatedBy.euclideanHull < finrank
(projCodeMat pb T).generatedBy` for a nonempty full-row-rank LCD matrix `T`. -/
theorem finrank_euclideanHull_projCodeMat_lt [Finite F] [Finite K] (pb : PowerBasis F K)
    {m n : ℕ} (hm : 0 < m) {T : Matrix (Fin m) (Fin n) K} (hli : LinearIndependent K T.row)
    (hLCD : T.generatedBy.IsLCD) :
    Module.finrank F (projCodeMat pb T).generatedBy.euclideanHull <
      Module.finrank F (projCodeMat pb T).generatedBy := by
  have hne : (projCodeMat pb T).generatedBy.euclideanHull ≠ (projCodeMat pb T).generatedBy := by
    rw [ne_eq, Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal]
    exact not_isSelfOrthogonal_projCodeMat pb hm hli hLCD
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (projCodeMat pb T).generatedBy.euclideanHull_le_self hne)

/-- Stack the lifted `h × n` hull matrix `liftHullMat pb H` above the `(k - h) × n` LCD matrix `T`
into a `k × n` matrix over `K` (`fig:algo:sampletotal` L1008–1009). -/
def stackLiftMat (pb : PowerBasis F K) {k h n : ℕ} (hhk : h ≤ k)
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (T : Matrix (Fin (k - h)) (Fin n) K) :
    Matrix (Fin k) (Fin n) K :=
  (Matrix.fromRows (liftHullMat pb H) T).submatrix
    (finSumFinEquiv.symm ∘ Fin.cast (Nat.add_sub_of_le hhk).symm) id

/-- Definitional expansion of `stackLiftMat`. -/
theorem stackLiftMat_def (pb : PowerBasis F K) {k h n : ℕ} (hhk : h ≤ k)
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (T : Matrix (Fin (k - h)) (Fin n) K) :
    stackLiftMat pb hhk H T =
      (Matrix.fromRows (liftHullMat pb H) T).submatrix
        (finSumFinEquiv.symm ∘ Fin.cast (Nat.add_sub_of_le hhk).symm) id :=
  stackLiftMat.eq_def pb hhk H T

/-- The code generated by `stackLiftMat pb hhk H T` is `(liftHullMat pb H).generatedBy ⊔
T.generatedBy`. -/
@[simp] theorem stackLiftMat_generatedBy (pb : PowerBasis F K) {k h n : ℕ} (hhk : h ≤ k)
    (H : Matrix (Fin (h * pb.dim)) (Fin n) F) (T : Matrix (Fin (k - h)) (Fin n) K) :
    (stackLiftMat pb hhk H T).generatedBy = (liftHullMat pb H).generatedBy ⊔ T.generatedBy := by
  have hsurj : Function.Surjective
      (finSumFinEquiv.symm ∘ Fin.cast (Nat.add_sub_of_le hhk).symm) :=
    finSumFinEquiv.symm.surjective.comp (Fin.castOrderIso (Nat.add_sub_of_le hhk).symm).surjective
  rw [stackLiftMat_def, Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _ hsurj,
    Matrix.generatedBy_fromRows]

private lemma linearIndependent_fromRows_of_disjoint {L : Type*} [Field L] {m₁ m₂ n : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin n) L} {M₂ : Matrix (Fin m₂) (Fin n) L}
    (h₁ : LinearIndependent L M₁.row) (h₂ : LinearIndependent L M₂.row)
    (hdisj : Disjoint M₁.generatedBy M₂.generatedBy) :
    LinearIndependent L (Matrix.fromRows M₁ M₂).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fintype.sum_sum_type] at hc
  have hrow1 : ∀ i : Fin m₁, (Matrix.fromRows M₁ M₂).row (Sum.inl i) = M₁.row i := fun _ ↦ rfl
  have hrow2 : ∀ i : Fin m₂, (Matrix.fromRows M₁ M₂).row (Sum.inr i) = M₂.row i := fun _ ↦ rfl
  simp_rw [hrow1, hrow2] at hc
  set u := ∑ i : Fin m₁, c (Sum.inl i) • M₁.row i
  set v := ∑ i : Fin m₂, c (Sum.inr i) • M₂.row i
  have hu : u ∈ M₁.generatedBy :=
    M₁.generatedBy_eq_span_rows ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hv : v ∈ M₂.generatedBy :=
    M₂.generatedBy_eq_span_rows ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hu0 : u = 0 :=
    (Submodule.mem_bot L).mp (hdisj.le_bot ⟨hu, (eq_neg_of_add_eq_zero_left hc) ▸ neg_mem hv⟩)
  have hv0 : v = 0 := by rw [hu0, zero_add] at hc; exact hc
  have hc1 := Fintype.linearIndependent_iff.mp h₁ (fun i ↦ c (Sum.inl i)) hu0
  have hc2 := Fintype.linearIndependent_iff.mp h₂ (fun i ↦ c (Sum.inr i)) hv0
  rintro (i | i) <;> [exact hc1 i; exact hc2 i]

private lemma linearIndependent_gl_mul {L : Type*} [Field L] {k n : ℕ}
    (U : GL (Fin k) L) {M : Matrix (Fin k) (Fin n) L} (hM : LinearIndependent L M.row) :
    LinearIndependent L ((U : Matrix (Fin k) (Fin k) L) * M).row := by
  rw [← Matrix.vecMul_injective_iff]; intro a b hab
  have h1 : (a ᵥ* (U : Matrix (Fin k) (Fin k) L)) ᵥ* M =
      (b ᵥ* (U : Matrix (Fin k) (Fin k) L)) ᵥ* M := by simpa [Matrix.vecMul_vecMul] using hab
  simpa [Matrix.vecMul_vecMul] using congrArg
    (· ᵥ* ((U⁻¹ : GL (Fin k) L) : Matrix (Fin k) (Fin k) L)) (Matrix.vecMul_injective_iff.mpr hM h1)

/-- Algebraic correctness of lifting and stacking (`thm:algo:sampletotal` core):
if `T` is a full-row-rank Euclidean LCD `(k - h) × n` matrix over `K` with Euclidean square class
`χ`, and `H` is an `(h * pb.dim) × n` matrix over `F` whose rows are `F`-linearly independent,
mutually Euclidean orthogonal over `F`, and orthogonal to `(projCodeMat pb T).generatedBy`, then
for every `U ∈ GL_k(K)` the matrix `A = U * stackLiftMat pb hhk H T` has full row rank over `K`,
total hull `(liftHullMat pb H).generatedBy` of dimension `h`, Euclidean hull of dimension `h`, and
Euclidean square class `χ`. -/
theorem stackLiftMat_gl_mul_spec [Fintype F] [Fintype K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {k h n : ℕ} (hhk : h ≤ k) {χ : ℤ}
    {T : Matrix (Fin (k - h)) (Fin n) K} (hliT : LinearIndependent K T.row)
    (hLCD : T.generatedBy.IsLCD) (hχ : T.generatedBy.euclideanSquareClass = χ)
    {H : Matrix (Fin (h * pb.dim)) (Fin n) F} (hliH : LinearIndependent F H.row)
    (hsoH : H.generatedBy.IsSelfOrthogonal)
    (horth : H.generatedBy ≤ (projCodeMat pb T).generatedBy.euclideanDual)
    (U : GL (Fin k) K) :
    let A := (U : Matrix (Fin k) (Fin k) K) * stackLiftMat pb hhk H T
    LinearIndependent K A.row ∧
    totalHull F K A.generatedBy = (liftHullMat pb H).generatedBy ∧
    A.generatedBy.euclideanHull = (liftHullMat pb H).generatedBy ∧
    Module.finrank K (totalHull F K A.generatedBy) = h ∧
    Module.finrank K A.generatedBy.euclideanHull = h ∧
    A.generatedBy.euclideanSquareClass = χ := by
  dsimp only
  let H' := liftHullMat pb H
  have hliH' : LinearIndependent K H'.row := linearIndependent_liftHullMat_row pb hliH
  have hcoefH' : ∀ a : Fin h, coefCode pb (H'.row a) ≤ H.generatedBy := fun a ↦ by
    rw [generatedBy_eq_iSup_coefCode_liftHullMat pb H]
    exact le_iSup (fun i ↦ coefCode pb ((liftHullMat pb H).row i)) a
  have hcoefT : ∀ b : Fin (k - h), coefCode pb (T.row b) ≤ (projCodeMat pb T).generatedBy :=
    fun b ↦ by rw [projCodeMat_generatedBy pb T]; exact le_iSup (fun i ↦ coefCode pb (T.row i)) b
  have htot_HH : ∀ i, H'.generatedBy ≤ galoisDualCode F K i H'.generatedBy := by
    rw [← isTotallyOrthogonalCode_iff, Matrix.generatedBy_eq_span_rows,
      isTotallyOrthogonalCode_span_iff]
    intro a₁ a₂
    exact isTotallyOrthogonalVec_of_coefCode_le_euclideanDual F K pb
      ((hcoefH' a₁).trans (hsoH.le_euclideanDual.trans
        (Submodule.euclideanDual_antitone (hcoefH' a₂))))
  have htot_HT : ∀ i, H'.generatedBy ≤ galoisDualCode F K i T.generatedBy := by
    rw [← isTotallyOrthogonalCode_iff, Matrix.generatedBy_eq_span_rows,
      Matrix.generatedBy_eq_span_rows, isTotallyOrthogonalCode_span_iff]
    intro a b
    exact isTotallyOrthogonalVec_of_coefCode_le_euclideanDual F K pb
      ((hcoefH' a).trans (horth.trans (Submodule.euclideanDual_antitone (hcoefT b))))
  have heucl_HT : H'.generatedBy ≤ T.generatedBy.euclideanDual := by
    simpa [galoisDualCode_zero] using htot_HT 0
  have hdisj : Disjoint H'.generatedBy T.generatedBy := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxH, hxT⟩
    exact (Submodule.mem_bot K).mpr
      (hLCD.eq_zero_of_mem_of_mem_euclideanDual hxT (heucl_HT hxH))
  have hli_stack : LinearIndependent K (stackLiftMat pb hhk H T).row := by
    rw [stackLiftMat_def]
    exact (linearIndependent_fromRows_of_disjoint hliH' hliT hdisj).comp
      (finSumFinEquiv.symm ∘ Fin.cast (Nat.add_sub_of_le hhk).symm)
      (finSumFinEquiv.symm.injective.comp (Fin.cast_injective _))
  have hgenA : ((U : Matrix (Fin k) (Fin k) K) * stackLiftMat pb hhk H T).generatedBy =
      H'.generatedBy ⊔ T.generatedBy := by
    rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨U, rfl⟩, stackLiftMat_generatedBy]
  have hH'_le_total : H'.generatedBy ≤ totalHull F K (H'.generatedBy ⊔ T.generatedBy) := by
    intro y hy; rw [mem_totalHull_iff]
    refine ⟨Submodule.mem_sup_left hy, fun i x hx ↦ ?_⟩
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    rw [galoisInner_add_left,
      (mem_galoisDualCode_iff F K i H'.generatedBy y).mp (htot_HH i hy) u hu,
      (mem_galoisDualCode_iff F K i T.generatedBy y).mp (htot_HT i hy) t ht, add_zero]
  have heucl_le_H' : (H'.generatedBy ⊔ T.generatedBy).euclideanHull ≤ H'.generatedBy := by
    intro x hx; rw [Submodule.mem_euclideanHull] at hx
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx.1
    have ht_dualT : t ∈ T.generatedBy.euclideanDual := by
      simpa using sub_mem (Submodule.euclideanDual_antitone le_sup_right hx.2) (heucl_HT hu)
    simpa [hLCD.eq_zero_of_mem_of_mem_euclideanDual ht ht_dualT] using hu
  have htot_le_hull : totalHull F K (H'.generatedBy ⊔ T.generatedBy) ≤
      (H'.generatedBy ⊔ T.generatedBy).euclideanHull := fun x hx ↦
    Submodule.mem_euclideanHull.mpr (totalHull_le_euclideanHull F K _ hx)
  have htotal_eq : totalHull F K (H'.generatedBy ⊔ T.generatedBy) = H'.generatedBy :=
    le_antisymm (htot_le_hull.trans heucl_le_H') hH'_le_total
  have heucl_eq : (H'.generatedBy ⊔ T.generatedBy).euclideanHull = H'.generatedBy :=
    le_antisymm heucl_le_H' (hH'_le_total.trans htot_le_hull)
  have hfinH' : Module.finrank K H'.generatedBy = h := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hliH', Fintype.card_fin]
  have hcomp : (H'.generatedBy ⊔ T.generatedBy).IsLCDComplement T.generatedBy :=
    Submodule.isLCDComplement_iff.mpr ⟨by rw [heucl_eq]; exact disjoint_iff.mp hdisj,
      by rw [heucl_eq]⟩
  have hsq : (H'.generatedBy ⊔ T.generatedBy).euclideanSquareClass = χ := by
    rw [← hcomp.detSquareClass_eq, ← Submodule.euclideanSquareClass_of_isLCD hLCD, hχ]
  refine ⟨linearIndependent_gl_mul U hli_stack, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgenA, htotal_eq]
  · rw [hgenA, heucl_eq]
  · rw [hgenA, htotal_eq, hfinH']
  · rw [hgenA, heucl_eq, hfinH']
  · rw [hgenA, hsq]

end MatrixProjLift

/-! ### 2. Algorithm `SampleTotal` (`def:algo:sampletotal`, `fig:algo:sampletotal`) -/

section SampleTotalAlgorithm

/-- Single inner-loop rejection trial of Stage 2 of `SampleTotal` (`fig:algo:sampletotal`
L998–1005): computes `G = Dual(A)`, invokes `SampleSelfOrthogonal(G)` when `2 ≤ (G * Gᵀ).rank`,
rejects vectors in `hullFinset A.generatedBy`, and otherwise appends `y` to both `A` and `H`. -/
def sampleTotalHullTrial (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Invertible (2 : F)]
    {m r n : ℕ} (A : Matrix (Fin m) (Fin n) F) (H : Matrix (Fin r) (Fin n) F) :
    PMF (Option (Matrix (Fin (m + 1)) (Fin n) F × Matrix (Fin (r + 1)) (Fin n) F)) :=
  if hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank then
    (sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank).bind fun oy ↦
      match oy with
      | none => PMF.pure none
      | some y =>
          if y ∈ hullFinset A.generatedBy then PMF.pure none
          else PMF.pure (some (appendRow A y, appendRow H y))
  else PMF.pure none

/-- Definitional expansion of `sampleTotalHullTrial`. -/
theorem sampleTotalHullTrial_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m r n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (H : Matrix (Fin r) (Fin n) F) :
    sampleTotalHullTrial F A H =
      if hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank then
        (sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank).bind fun oy ↦
          match oy with
          | none => PMF.pure none
          | some y =>
              if y ∈ hullFinset A.generatedBy then PMF.pure none
              else PMF.pure (some (appendRow A y, appendRow H y))
      else PMF.pure none :=
  sampleTotalHullTrial.eq_def F A H

/-- Support specification for `sampleTotalHullTrial`: every `some (A', H')` in the support arises
by appending a vector `y ∈ dualSoDiffHullFinset A.generatedBy` to both `A` and `H`. -/
theorem sampleTotalHullTrial_support_spec (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m r n : ℕ} {A : Matrix (Fin m) (Fin n) F}
    {H : Matrix (Fin r) (Fin n) F}
    {A' : Matrix (Fin (m + 1)) (Fin n) F} {H' : Matrix (Fin (r + 1)) (Fin n) F}
    (hmem : some (A', H') ∈ (sampleTotalHullTrial F A H).support) :
    2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank ∧
    ∃ y ∈ dualSoDiffHullFinset A.generatedBy, A' = appendRow A y ∧ H' = appendRow H y := by
  rw [sampleTotalHullTrial_def] at hmem
  split_ifs at hmem with hrank
  · rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨_ | y, hy, hstep⟩
    · simp at hstep
    · dsimp only at hstep; split_ifs at hstep with hyH
      · simp at hstep
      · rw [PMF.mem_support_pure_iff] at hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        have hso := sampleSelfOrthogonal_support_spec (algoDual A)
          (linearIndependent_algoDual_row A) hrank hy
        rw [mem_soVariety, algoDual_generatedBy] at hso
        exact ⟨hrank, y, mem_dualSoDiffHullFinset.mpr
          ⟨hso.1, hso.2, mt mem_hullFinset.mpr hyH⟩, rfl, rfl⟩
  · simp at hmem

/-- Stage 2 of `SampleTotal` (`fig:algo:sampletotal` L995–1005): starting from
`(projCodeMat pb T, empty)`, iteratively appends `i` Euclidean self-orthogonal dual vectors
outside the hull over `F`, retrying each step up to `pb.dim * k` times. -/
def sampleTotalStage2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Invertible (2 : F)]
    {K : Type*} [Field K] [Algebra F K] (pb : PowerBasis F K) (n k k₀ : ℕ)
    (T : Matrix (Fin k₀) (Fin n) K) :
    (i : ℕ) → PMF (Option (Matrix (Fin (k₀ * pb.dim + i)) (Fin n) F × Matrix (Fin i) (Fin n) F))
  | 0 => PMF.pure (some (projCodeMat pb T, Matrix.of fun i _ ↦ Fin.elim0 i))
  | i + 1 =>
      (sampleTotalStage2 F pb n k k₀ T i).bind fun oAH ↦
        match oAH with
        | none => PMF.pure none
        | some p => retryPMF (pb.dim * k) (sampleTotalHullTrial F p.1 p.2)

/-- Base case `i = 0` of `sampleTotalStage2`. -/
@[simp] theorem sampleTotalStage2_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {K : Type*} [Field K] [Algebra F K] (pb : PowerBasis F K)
    (n k k₀ : ℕ) (T : Matrix (Fin k₀) (Fin n) K) :
    sampleTotalStage2 F pb n k k₀ T 0 =
      PMF.pure (some (projCodeMat pb T, Matrix.of fun i _ ↦ Fin.elim0 i)) :=
  sampleTotalStage2.eq_1 F pb n k k₀ T

/-- Inductive step of `sampleTotalStage2`. -/
theorem sampleTotalStage2_succ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {K : Type*} [Field K] [Algebra F K] (pb : PowerBasis F K)
    (n k k₀ : ℕ) (T : Matrix (Fin k₀) (Fin n) K) (i : ℕ) :
    sampleTotalStage2 F pb n k k₀ T (i + 1) =
      (sampleTotalStage2 F pb n k k₀ T i).bind fun oAH ↦
        match oAH with
        | none => PMF.pure none
        | some p => retryPMF (pb.dim * k) (sampleTotalHullTrial F p.1 p.2) :=
  sampleTotalStage2.eq_2 F pb n k k₀ T i

/-- Support invariant for `sampleTotalStage2`: after `i` steps starting from `projCodeMat pb T`,
every pair `(A, H)` in the support generates `(projCodeMat pb T).generatedBy ⊔ H.generatedBy`,
increases both code dimension and hull dimension by `i`, and yields `F`-linearly independent,
mutually Euclidean orthogonal rows in `H` orthogonal to `(projCodeMat pb T).generatedBy`. -/
theorem sampleTotalStage2_support_spec (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {K : Type*} [Field K] [Algebra F K] (pb : PowerBasis F K)
    {n k k₀ : ℕ} (T : Matrix (Fin k₀) (Fin n) K) :
    ∀ (i : ℕ) {A : Matrix (Fin (k₀ * pb.dim + i)) (Fin n) F} {H : Matrix (Fin i) (Fin n) F},
      some (A, H) ∈ (sampleTotalStage2 F pb n k k₀ T i).support →
        A.generatedBy = (projCodeMat pb T).generatedBy ⊔ H.generatedBy ∧
        Module.finrank F A.generatedBy =
          Module.finrank F (projCodeMat pb T).generatedBy + i ∧
        Module.finrank F A.generatedBy.euclideanHull =
          Module.finrank F (projCodeMat pb T).generatedBy.euclideanHull + i ∧
        LinearIndependent F H.row ∧
        H.generatedBy.IsSelfOrthogonal ∧
        H.generatedBy ≤ (projCodeMat pb T).generatedBy.euclideanDual := by
  intro i
  induction i with
  | zero =>
      intro A H hmem
      rw [sampleTotalStage2_zero, PMF.mem_support_pure_iff] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmem)
      have hHbot : (Matrix.of (fun i : Fin 0 ↦ fun _ : Fin n ↦ (Fin.elim0 i : F))).generatedBy =
          ⊥ := by
        rw [Matrix.generatedBy_eq_span_rows, Set.range_eq_empty, Submodule.span_empty]
      refine ⟨by rw [hHbot, sup_bot_eq], by simp, by simp, linearIndependent_empty_type,
        hHbot ▸ Submodule.isSelfOrthogonal_bot, hHbot ▸ bot_le⟩
  | succ i ih =>
      intro A' H' hmem
      rw [sampleTotalStage2_succ, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨_ | ⟨A, H⟩, hAH, hstep⟩
      · simp at hstep
      · obtain ⟨hgen, hdim, hhdim, hliH, hsoH, horthH⟩ := ih hAH
        obtain ⟨_, y, hy, rfl, rfl⟩ :=
          sampleTotalHullTrial_support_spec F (retryPMF_support_some hstep)
        rcases mem_dualSoDiffHullFinset.mp hy with ⟨hyCd, hyy, hyH⟩
        have hyA : y ∉ A.generatedBy := fun h ↦ hyH (Submodule.mem_euclideanHull.mpr ⟨h, hyCd⟩)
        have hyHgen : y ∉ H.generatedBy := fun h ↦ hyA (hgen ▸ Submodule.mem_sup_right h)
        have hsup_dim := Submodule.finrank_sup_span_singleton hyA
        have hhull_eq := Submodule.euclideanHull_sup_span_singleton hyCd hyy
        have hhull_dim : Module.finrank F (A.generatedBy ⊔ (F ∙ y)).euclideanHull =
            Module.finrank F A.generatedBy.euclideanHull + 1 := by
          rw [hhull_eq]; exact Submodule.finrank_sup_span_singleton hyH
        have hy_dualT : y ∈ (projCodeMat pb T).generatedBy.euclideanDual :=
          Submodule.euclideanDual_antitone (hgen ▸ le_sup_left) hyCd
        have hy_dualH : y ∈ H.generatedBy.euclideanDual :=
          Submodule.euclideanDual_antitone (hgen ▸ le_sup_right) hyCd
        have hsoH' : (H.generatedBy ⊔ (F ∙ y)).IsSelfOrthogonal := by
          rw [Submodule.isSelfOrthogonal_iff]; intro u hu v hv
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
          obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
          have h11 : u₁ ⬝ᵥ v₁ = 0 := Submodule.isSelfOrthogonal_iff.mp hsoH u₁ hu₁ v₁ hv₁
          have h12 : u₁ ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp hy_dualH u₁ hu₁
          have h21 : y ⬝ᵥ v₁ = 0 := by
            rw [dotProduct_comm]; exact Submodule.mem_euclideanDual.mp hy_dualH v₁ hv₁
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, h11, h12, h21, hyy, mul_zero, add_zero]
        refine ⟨?_, ?_, ?_, linearIndependent_appendRow hliH hyHgen, ?_, ?_⟩
        · rw [appendRow_generatedBy, appendRow_generatedBy, hgen, sup_assoc]
        · rw [appendRow_generatedBy, hsup_dim, hdim]; omega
        · rw [appendRow_generatedBy, hhull_dim, hhdim]; omega
        · rw [appendRow_generatedBy]; exact hsoH'
        · rw [appendRow_generatedBy, sup_le_iff]
          exact ⟨horthH, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_dualT)⟩

/-- Algorithm `SampleTotal(n, k, h, p, d, χ)` (`def:algo:sampletotal`, `fig:algo:sampletotal`):
asserts `2 * pb.dim * k ≤ n ∧ h ≤ k`, samples a Euclidean LCD `(k - h) × n` matrix `T` over `K`
with up to `k` retries of `SampleLCD`, runs `h * pb.dim` steps of `sampleTotalStage2` over `F`,
lifts `H` via `liftHullMat pb`, stacks above `T`, and left-multiplies by a uniform
`U ∈ GL_k(K)`. -/
def sampleTotal (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Invertible (2 : F)]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) (n k h : ℕ) (χ : ℤ) :
    PMF (Option (Matrix (Fin k) (Fin n) K)) :=
  if hpar : 2 * pb.dim * k ≤ n ∧ h ≤ k then
    (retryPMF k (sampleLCD K n (k - h) χ)).bind fun oT ↦
      match oT with
      | none => PMF.pure none
      | some T =>
          (sampleTotalStage2 F pb n k (k - h) T (h * pb.dim)).bind fun oAH ↦
            match oAH with
            | none => PMF.pure none
            | some p =>
                (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
                  some ((U : Matrix (Fin k) (Fin k) K) * stackLiftMat pb hpar.2 p.2 T)
  else PMF.pure none

/-- Definitional expansion of `sampleTotal`. -/
theorem sampleTotal_def (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Invertible (2 : F)]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) (n k h : ℕ) (χ : ℤ) :
    sampleTotal F K pb n k h χ =
      if hpar : 2 * pb.dim * k ≤ n ∧ h ≤ k then
        (retryPMF k (sampleLCD K n (k - h) χ)).bind fun oT ↦
          match oT with
          | none => PMF.pure none
          | some T =>
              (sampleTotalStage2 F pb n k (k - h) T (h * pb.dim)).bind fun oAH ↦
                match oAH with
                | none => PMF.pure none
                | some p =>
                    (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
                      some ((U : Matrix (Fin k) (Fin k) K) * stackLiftMat pb hpar.2 p.2 T)
      else PMF.pure none :=
  sampleTotal.eq_def F K pb n k h χ

/-- Unfolding `sampleTotal` on valid parameters `2 * pb.dim * k ≤ n` and `h ≤ k`. -/
theorem sampleTotal_of_valid (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} (hn : 2 * pb.dim * k ≤ n) (hhk : h ≤ k) (χ : ℤ) :
    sampleTotal F K pb n k h χ =
      (retryPMF k (sampleLCD K n (k - h) χ)).bind fun oT ↦
        match oT with
        | none => PMF.pure none
        | some T =>
            (sampleTotalStage2 F pb n k (k - h) T (h * pb.dim)).bind fun oAH ↦
              match oAH with
              | none => PMF.pure none
              | some p =>
                  (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
                    some ((U : Matrix (Fin k) (Fin k) K) * stackLiftMat pb hhk p.2 T) := by
  rw [sampleTotal_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hn, hhk⟩).elim

/-- Outside the assertion `2 * pb.dim * k ≤ n ∧ h ≤ k`, `sampleTotal` always aborts. -/
theorem sampleTotal_of_invalid (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} (hinv : ¬ (2 * pb.dim * k ≤ n ∧ h ≤ k)) (χ : ℤ) :
    sampleTotal F K pb n k h χ = PMF.pure none := by
  rw [sampleTotal_def, dite_eq_right_iff.mpr fun h ↦ (hinv h).elim]

end SampleTotalAlgorithm

/-! ### 3. Main Theorem (`thm:algo:sampletotal`) and Distribution Remark -/

section MainTheorem

/-- Support soundness (`thm:algo:sampletotal`, part 1): every matrix `A` returned by `sampleTotal`
has full row rank over `K` and generates a totally `h`-hollow `[n, k]`-code over `K` with
Euclidean hull dimension `h` and Euclidean square class `χ`. -/
theorem sampleTotal_support_spec (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} {χ : ℤ} (_hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n) (hhkχ : h = k → χ = 1) {A : Matrix (Fin k) (Fin n) K}
    (hA : some A ∈ (sampleTotal F K pb n k h χ).support) :
    LinearIndependent K A.row ∧
    Module.finrank K (totalHull F K A.generatedBy) = h ∧
    Module.finrank K A.generatedBy.euclideanHull = h ∧
    A.generatedBy.euclideanSquareClass = χ := by
  rw [sampleTotal_of_valid F K pb hn hhk χ, PMF.mem_support_bind_iff] at hA
  rcases hA with ⟨_ | T, hT, hstage⟩
  · simp at hstage
  · rw [PMF.mem_support_bind_iff] at hstage
    rcases hstage with ⟨_ | ⟨A_F, H⟩, hAH, hgl⟩
    · simp at hgl
    · rw [PMF.mem_support_map_iff] at hgl
      rcases hgl with ⟨U, _, hUeq⟩; obtain rfl := Option.some.inj hUeq
      have hT_spec := sampleLCD_support_spec K (fun h0 ↦ hhkχ (by omega)) (retryPMF_support_some hT)
      have hH_spec := sampleTotalStage2_support_spec F pb T (h * pb.dim) hAH
      have hmain := stackLiftMat_gl_mul_spec pb hhk hT_spec.1 hT_spec.2.1 hT_spec.2.2
        hH_spec.2.2.2.1 hH_spec.2.2.2.2.1 hH_spec.2.2.2.2.2 U
      exact ⟨hmain.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

private lemma rank_mul_transpose_of_linearIndependent {F : Type*} [Field F] {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) F} (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank =
      Module.finrank F G.generatedBy - Module.finrank F G.generatedBy.euclideanHull := by
  have hfinG : Module.finrank F G.generatedBy = m := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (G * Gᵀ))
  rw [Module.finrank_fin_fun] at hrn
  let e := ((TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy G).mpr rfl).encodingEquiv hli
  have he_val : ∀ c : Fin m → F, (e c : Fin n → F) = c ᵥ* G := fun c ↦
    ((TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy G).mpr rfl).coe_encodingEquiv_apply
      hli c
  have hker_mem : ∀ c : Fin m → F,
      c ∈ LinearMap.ker (Matrix.mulVecLin (G * Gᵀ)) ↔ c ᵥ* G ∈ G.generatedBy.euclideanDual :=
    fun c ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_transpose, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
        Matrix.mem_checkedBy_iff]
  let eqvKer : LinearMap.ker (Matrix.mulVecLin (G * Gᵀ)) ≃ₗ[F] G.generatedBy.euclideanHull :=
    { toFun := fun c ↦ ⟨c.1 ᵥ* G, Submodule.mem_euclideanHull.mpr
        ⟨Matrix.mem_generatedBy_iff.mpr ⟨c.1, rfl⟩, (hker_mem c.1).mp c.2⟩⟩
      invFun := fun v ↦ ⟨e.symm ⟨v.1, G.generatedBy.euclideanHull_le_self v.2⟩,
        (hker_mem _).mpr <| by
          have hv := he_val (e.symm ⟨v.1, G.generatedBy.euclideanHull_le_self v.2⟩)
          rw [e.apply_symm_apply] at hv; rw [← hv]; exact (Submodule.mem_euclideanHull.mp v.2).2⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (funext fun j ↦ by
        simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib])
      map_smul' := fun a c ↦ Subtype.ext (funext fun j ↦ by
        simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum])
      left_inv := fun c ↦ Subtype.ext <| by
        change e.symm ⟨c.1 ᵥ* G, _⟩ = c.1; apply e.injective
        rw [e.apply_symm_apply]; exact Subtype.ext (he_val c.1).symm
      right_inv := fun v ↦ Subtype.ext <| by
        have hv := he_val (e.symm ⟨v.1, G.generatedBy.euclideanHull_le_self v.2⟩)
        rw [e.apply_symm_apply] at hv; exact hv.symm }
  have hker_dim := eqvKer.finrank_eq
  change Module.finrank F (LinearMap.range (Matrix.mulVecLin (G * Gᵀ))) = _; omega

private lemma rank_algoDual_mul_transpose {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ((algoDual A) * (algoDual A)ᵀ).rank =
      n - Module.finrank F A.generatedBy - Module.finrank F A.generatedBy.euclideanHull := by
  rw [rank_mul_transpose_of_linearIndependent (linearIndependent_algoDual_row A),
    algoDual_generatedBy, Submodule.euclideanHull_euclideanDual]
  have hsum := A.generatedBy.finrank_add_finrank_euclideanDual
  rw [Fintype.card_fin] at hsum; omega

private lemma card_hullFinset_eq_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    (hullFinset C).card = Nat.card F ^ Module.finrank F C.euclideanHull := by
  classical
  rw [hullFinset_def, Finset.filter_congr_decidable, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Module.natCard_eq_pow_finrank (K := F) (V := C.euclideanHull)

private lemma card_soVarietyFinset_eq_natCard {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    (soVarietyFinset C).card = Nat.card {v : Fin n → F // v ∈ soVariety C} := by
  classical
  rw [soVarietyFinset_def, Finset.filter_congr_decidable, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

private lemma hull_card_div_soVariety_le_inv_of_three_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (D : Submodule F (Fin n → F))
    (hcodim : 3 ≤ Module.finrank F D - Module.finrank F D.euclideanHull) :
    ((hullFinset D).card : ℝ) / ((soVarietyFinset D).card : ℝ) ≤ (Nat.card F : ℝ)⁻¹ := by
  have hq0 : (0 : ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hV_lb : Nat.card F ^ (Module.finrank F D.euclideanHull + 1) ≤ (soVarietyFinset D).card := by
    rw [card_soVarietyFinset_eq_natCard]
    exact (Nat.pow_le_pow_right Nat.card_pos (by omega)).trans (pow_sub_two_le_natCard_soVariety D)
  have hV_pos : (0 : ℝ) < (soVarietyFinset D).card := by
    exact_mod_cast (pow_pos (Nat.card_pos (α := F)) _).trans_le hV_lb
  rw [card_hullFinset_eq_pow, div_le_iff₀ hV_pos, inv_mul_eq_div, le_div_iff₀ hq0]
  have hcast : ((Nat.card F ^ (Module.finrank F D.euclideanHull + 1) : ℕ) : ℝ) ≤
      ((soVarietyFinset D).card : ℝ) := by exact_mod_cast hV_lb
  simpa [pow_succ] using hcast

private lemma card_soVarietyFinset_cast_int {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {n : ℕ} (D : Submodule F (Fin n → F)) :
    ((soVarietyFinset D).card : ℤ) =
      (Nat.card F : ℤ) ^ Module.finrank F D.euclideanHull *
        (1 + Submodule.lcdNonzeroIsotropicCount (Nat.card F) (quadraticChar F (-1))
          D.euclideanSquareClass (Module.finrank F D - Module.finrank F D.euclideanHull)) := by
  rw [card_soVarietyFinset_eq_natCard]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_soVariety)]
  exact Submodule.natCard_selfOrthogonal_eq D

private lemma hull_card_div_soVariety_le_inv_of_codim_two_hyper {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {n : ℕ} (D : Submodule F (Fin n → F))
    (hcodim : Module.finrank F D - Module.finrank F D.euclideanHull = 2)
    (hhyp : D.euclideanSquareClass * quadraticChar F (-1) = 1) :
    ((hullFinset D).card : ℝ) / ((soVarietyFinset D).card : ℝ) ≤ (Nat.card F : ℝ)⁻¹ := by
  have hq3 := FiniteField.three_le_natCard (K := F)
  have hq0 : (0 : ℝ) < Nat.card F := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hcount : Submodule.lcdNonzeroIsotropicCount (Nat.card F) (quadraticChar F (-1))
      D.euclideanSquareClass 2 = 2 * (Nat.card F : ℤ) - 2 := by
    rw [Submodule.lcdNonzeroIsotropicCount_of_even _ _ _ ⟨1, rfl⟩ (by decide),
      show (2 : ℕ) / 2 = 1 by decide, pow_one, pow_one, Nat.sub_self, pow_zero, hhyp]; ring
  have hcard : (soVarietyFinset D).card =
      Nat.card F ^ Module.finrank F D.euclideanHull * (2 * Nat.card F - 1) := by
    have hint := card_soVarietyFinset_cast_int D; rw [hcodim, hcount] at hint
    have hnat : ((Nat.card F ^ Module.finrank F D.euclideanHull * (2 * Nat.card F - 1) : ℕ) : ℤ) =
        (Nat.card F : ℤ) ^ Module.finrank F D.euclideanHull * (1 + (2 * (Nat.card F : ℤ) - 2)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]; ring
    exact_mod_cast hint.trans hnat.symm
  have hV_pos : (0 : ℝ) < (soVarietyFinset D).card := by
    rw [hcard]; exact_mod_cast Nat.mul_pos (pow_pos Nat.card_pos _) (by omega)
  rw [card_hullFinset_eq_pow, div_le_iff₀ hV_pos, inv_mul_eq_div, le_div_iff₀ hq0, hcard,
    Nat.cast_mul, Nat.cast_pow]
  have hq2 : (Nat.card F : ℝ) ≤ ((2 * Nat.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.card F ≤ 2 * Nat.card F - 1)
  have hpow_nn : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ Module.finrank F D.euclideanHull := by positivity
  nlinarith

private lemma soVarietyFinset_eq_hullFinset_of_codim_two_aniso {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {n : ℕ} (D : Submodule F (Fin n → F))
    (hcodim : Module.finrank F D - Module.finrank F D.euclideanHull = 2)
    (haniso : D.euclideanSquareClass * quadraticChar F (-1) ≠ 1) :
    soVarietyFinset D = hullFinset D := by
  have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F)))
  have hχ := Submodule.euclideanSquareClass_eq_one_or_neg_one D
  have hprod : D.euclideanSquareClass * quadraticChar F (-1) = -1 := by
    rcases hχ with h1 | h1 <;> rcases hε with h2 | h2 <;> simp_all
  have hcount : Submodule.lcdNonzeroIsotropicCount (Nat.card F) (quadraticChar F (-1))
      D.euclideanSquareClass 2 = 0 := by
    rw [Submodule.lcdNonzeroIsotropicCount_of_even _ _ _ ⟨1, rfl⟩ (by decide),
      show (2 : ℕ) / 2 = 1 by decide, pow_one, pow_one, Nat.sub_self, pow_zero, hprod]; ring
  have hcard : (soVarietyFinset D).card = (hullFinset D).card := by
    have hint := card_soVarietyFinset_cast_int D
    rw [hcodim, hcount, add_zero, mul_one] at hint; rw [card_hullFinset_eq_pow]
    exact_mod_cast hint
  exact (Finset.eq_of_subset_of_card_le (hullFinset_subset_soVarietyFinset D) hcard.le).symm

private lemma hullFinset_euclideanDual {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : hullFinset C.euclideanDual = hullFinset C := by
  ext v; simp [Submodule.euclideanHull_euclideanDual]

private lemma sampleTotalHullTrial_none_formula {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] {m r n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (H : Matrix (Fin r) (Fin n) F) (hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank) :
    let μ := sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank
    sampleTotalHullTrial F A H none =
      μ none + (1 - μ none) * ((hullFinset A.generatedBy).card : ℝ≥0∞) *
        ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ := by
  intro μ
  rw [sampleTotalHullTrial_def]
  split_ifs
  rw [PMF.bind_apply, tsum_eq_add_tsum_ite none]
  dsimp only [μ]; rw [PMF.pure_apply_self, mul_one]; congr 1
  have hsub : hullFinset A.generatedBy ⊆ soVarietyFinset A.generatedBy.euclideanDual := by
    rw [← hullFinset_euclideanDual]; exact hullFinset_subset_soVarietyFinset _
  have hμ_lt : μ none < 1 := sampleSelfOrthogonal_none_lt_one _ _ _
  have hμ_some : ∀ y : Fin n → F,
      μ (some y) = (1 - μ none) *
        (PMF.uniformFinset (soVarietyFinset A.generatedBy.euclideanDual)
          (nonempty_soVarietyFinset A.generatedBy.euclideanDual) y) := fun y ↦ by
    have hcond := congrArg (fun ν : PMF (Fin n → F) ↦ ν y)
      (condSomePMF_sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A)
        hrank hμ_lt.ne)
    rw [condSomePMF_apply, algoDual_generatedBy] at hcond
    rw [← hcond, div_eq_mul_inv, mul_left_comm,
      ENNReal.mul_inv_cancel (tsub_pos_iff_lt.mpr hμ_lt).ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]
  have htsum : ∀ φ : Option (Fin n → F) → ℝ≥0∞,
      (∑' x : Option (Fin n → F), @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (φ x)) =
        ∑' y : Fin n → F, φ (some y) :=
    fun φ ↦ by
      rw [(Function.Injective.tsum_eq (Option.some_injective _) fun x hx ↦ by
        cases x with | none => simp at hx | some y => exact ⟨y, rfl⟩).symm]
      simp
  rw [htsum, tsum_fintype]
  dsimp only
  have hsum_eq : (∑ y : Fin n → F,
        μ (some y) * (if y ∈ hullFinset A.generatedBy then PMF.pure none
          else PMF.pure (some (appendRow A y, appendRow H y))) none) =
      ∑ _y ∈ hullFinset A.generatedBy,
        (1 - μ none) * ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ (hullFinset A.generatedBy))]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim),
        hμ_some y, PMF.uniformFinset_apply_of_mem _ (hsub hy), PMF.pure_apply_self, mul_one]
    · intro y _ hy
      rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
        PMF.pure_apply_of_ne _ _ (by simp), mul_zero]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sampleTotalHullTrial_none_toReal_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {m r n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) F) (H : Matrix (Fin r) (Fin n) F)
    (hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank)
    (hratio : ((hullFinset A.generatedBy).card : ℝ) /
        ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ) ≤ (Nat.card F : ℝ)⁻¹) :
    (sampleTotalHullTrial F A H none).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹ := by
  let μ := sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank
  have hform := sampleTotalHullTrial_none_formula A H hrank
  have hVpos : 0 < (soVarietyFinset A.generatedBy.euclideanDual).card :=
    Finset.card_pos.mpr (nonempty_soVarietyFinset _)
  have h2top : (1 - μ none) * ((hullFinset A.generatedBy).card : ℝ≥0∞) *
      ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hVpos.ne'))
  have htoReal : (sampleTotalHullTrial F A H none).toReal =
      (μ none).toReal + (1 - (μ none).toReal) *
        (((hullFinset A.generatedBy).card : ℝ) /
          ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ)) := by
    rw [hform, ENNReal.toReal_add (μ.apply_ne_top none) h2top, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (μ.coe_le_one none) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv, mul_assoc]
  have hμ_lt := sampleSelfOrthogonal_none_lt_rpow (algoDual A)
    (linearIndependent_algoDual_row A) hrank hn
  have h1sub_le : 1 - (μ none).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ none)]
  have hr_nn : 0 ≤ ((hullFinset A.generatedBy).card : ℝ) /
      ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ) := by positivity
  rw [htoReal]; nlinarith

private lemma sampleTotalHullTrial_none_eq_one_of_soVariety_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (H : Matrix (Fin r) (Fin n) F)
    (hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank)
    (heq : soVarietyFinset A.generatedBy.euclideanDual = hullFinset A.generatedBy) :
    sampleTotalHullTrial F A H none = 1 := by
  let μ := sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank
  have hpos : (hullFinset A.generatedBy).card ≠ 0 :=
    (Finset.card_pos.mpr (nonempty_hullFinset _)).ne'
  rw [sampleTotalHullTrial_none_formula A H hrank, heq, mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _), mul_one,
    add_tsub_cancel_of_le (μ.coe_le_one none)]

private lemma bind_opt_none_eq {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) (hg : g none = PMF.pure none) :
    (μ.bind g) none = μ none + ∑' a : α, μ (some a) * g (some a) none := by
  rw [PMF.bind_apply, tsum_eq_add_tsum_ite none, hg, PMF.pure_apply_self, mul_one]; congr 1
  have htsum : ∀ φ : Option α → ℝ≥0∞,
      (∑' x : Option α, @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (φ x)) =
        ∑' a : α, φ (some a) := fun φ ↦ by
    rw [(Function.Injective.tsum_eq (Option.some_injective α) fun x hx ↦ by
      cases x with | none => simp at hx | some a => exact ⟨a, rfl⟩).symm]
    simp
  exact htsum fun x ↦ μ x * g x none

private lemma tsum_some_eq_one_sub_none' {α : Type*} (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none := by
  have hsplit := tsum_eq_add_tsum_ite (f := μ) none; rw [μ.tsum_coe] at hsplit
  let g : Option α → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (μ x)
  have hinj : (∑' a : α, g (some a)) = ∑' x : Option α, g x :=
    Function.Injective.tsum_eq (Option.some_injective α)
      (by rintro (_ | a) hx <;> [simp [g] at hx; exact ⟨a, rfl⟩])
  exact ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none)
    (by rw [add_comm, show (∑' a : α, μ (some a)) = ∑' a : α, g (some a) by simp [g], hinj]
        exact hsplit.symm)

private lemma bind_opt_none_le_of_support {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) (p : ℝ≥0∞) (hg : g none = PMF.pure none)
    (hf : ∀ a, some a ∈ μ.support → g (some a) none ≤ p) :
    (μ.bind g) none ≤ μ none + (1 - μ none) * p := by
  rw [bind_opt_none_eq μ g hg]; gcongr
  calc ∑' a : α, μ (some a) * g (some a) none
      ≤ ∑' a : α, μ (some a) * p := tsum_le_tsum fun a ↦ by
        by_cases ha : some a ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hf a ha) bot_le
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    _ = (∑' a : α, μ (some a)) * p := ENNReal.tsum_mul_right
    _ = (1 - μ none) * p := by rw [tsum_some_eq_one_sub_none']

private lemma bind_opt_none_toReal_le {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) {p : ℝ} (hp0 : 0 ≤ p)
    (hf : ∀ a, some a ∈ μ.support → (g (some a) none).toReal ≤ p)
    (hg : g none = PMF.pure none := by rfl) :
    ((μ.bind g) none).toReal ≤ (μ none).toReal + p := by
  have hle := bind_opt_none_le_of_support μ g (ENNReal.ofReal p) hg fun a ha ↦ by
    rw [← ENNReal.ofReal_toReal ((g (some a)).apply_ne_top none)]
    exact ENNReal.ofReal_le_ofReal (hf a ha)
  have h2top : (1 - μ none) * ENNReal.ofReal p ≠ ∞ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ENNReal.ofReal_ne_top
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨μ.apply_ne_top none, h2top⟩) hle
  rw [ENNReal.toReal_add (μ.apply_ne_top none) h2top, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (μ.coe_le_one none) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hp0] at hmono
  have h1sub : 1 - (μ none).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ none)]
  nlinarith

private lemma bind_opt_none_lt_one {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) {p : ℝ≥0∞}
    (hμ : μ none < 1) (hp : p < 1) (hf : ∀ a, some a ∈ μ.support → g (some a) none ≤ p)
    (hg : g none = PMF.pure none := by rfl) :
    (μ.bind g) none < 1 := by
  have hlt : (1 - μ none) * p < (1 - μ none) * 1 :=
    ENNReal.mul_lt_mul_right (tsub_pos_iff_lt.mpr hμ).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hp
  calc (μ.bind g) none
      ≤ μ none + (1 - μ none) * p := bind_opt_none_le_of_support μ g p hg hf
    _ < μ none + (1 - μ none) * 1 := ENNReal.add_lt_add_left (μ.apply_ne_top none) hlt
    _ = 1 := by rw [mul_one, add_tsub_cancel_of_le (μ.coe_le_one none)]

private lemma bind_opt_none_eq_one_of_support {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) (hf : ∀ a, some a ∈ μ.support → g (some a) none = 1)
    (hg : g none = PMF.pure none := by rfl) :
    (μ.bind g) none = 1 := by
  rw [bind_opt_none_eq μ g hg]
  have hsum : (∑' a : α, μ (some a) * g (some a) none) = ∑' a : α, μ (some a) :=
    tsum_congr fun a ↦ by
      by_cases ha : some a ∈ μ.support
      · rw [hf a ha, mul_one]
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
  rw [hsum, tsum_some_eq_one_sub_none', add_tsub_cancel_of_le (μ.coe_le_one none)]

private lemma bind_opt_none_eq_self {α β : Type*} (μ : PMF (Option α))
    (g : Option α → PMF (Option β)) (h0 : ∀ a, g (some a) none = 0)
    (hg : g none = PMF.pure none := by rfl) :
    (μ.bind g) none = μ none := by
  rw [bind_opt_none_eq μ g hg]; simp [h0]

private lemma map_some_none_eq_zero {α β : Type*} (ν : PMF α) (f : α → β) :
    (ν.map fun x ↦ some (f x)) none = 0 := by
  rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp

private lemma step_bound_lt_one (F : Type*) [Field F] [Finite F] [Invertible (2 : F)]
    {n : ℕ} (hn2 : 2 ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹ < 1 := by
  have hq3 : (3 : ℝ) ≤ Nat.card F := by exact_mod_cast FiniteField.three_le_natCard (K := F)
  have hexp : -(n : ℝ) / 2 ≤ -1 := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have h2le : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h2val : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hinv : (Nat.card F : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hq3
  linarith

private lemma sampleTotalStage2_none_le_and_lt_one (F K : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] [Field K] [Finite K] [Algebra F K]
    (pb : PowerBasis F K) {n k h : ℕ} (hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n)
    (hposs : ¬ (2 * pb.dim * k = n ∧ h = k ∧ quadraticChar F (-1) ^ (pb.dim * k) ≠ 1))
    {T : Matrix (Fin (k - h)) (Fin n) K} (hliT : LinearIndependent K T.row)
    (hLCD : T.generatedBy.IsLCD) :
    ∀ i ≤ h * pb.dim,
      (sampleTotalStage2 F pb n k (k - h) T i none).toReal ≤
        (i : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹) ^ (pb.dim * k) ∧
      sampleTotalStage2 F pb n k (k - h) T i none < 1 := by
  have hd_pos : 0 < pb.dim := by
    have : Module.Finite F K := pb.finite; rw [← pb.finrank]; exact Module.finrank_pos
  have h2dk : 2 * pb.dim * k = 2 * (pb.dim * k) := by ring
  have hdk_pos : 1 ≤ pb.dim * k := Nat.mul_pos hd_pos hk
  have hn2 : 2 ≤ n := by omega
  set p_base : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹
  have hp_base_nn : 0 ≤ p_base := by positivity
  have hp_base_lt1 : p_base < 1 := step_bound_lt_one F hn2
  set p_step : ℝ := p_base ^ (pb.dim * k)
  have hp_step_nn : 0 ≤ p_step := pow_nonneg hp_base_nn _
  have hp_step_lt1 : p_step < 1 := pow_lt_one₀ hp_base_nn hp_base_lt1 (by omega)
  have hp_step_enn_lt1 : ENNReal.ofReal p_step < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hp_step_lt1
  intro i hi
  induction i with
  | zero => rw [sampleTotalStage2_zero, PMF.pure_apply_of_ne _ _ (by simp)]; simp
  | succ i ih =>
      obtain ⟨ih_le, ih_lt⟩ := ih (by omega)
      have hstep_bound : ∀ p : Matrix (Fin ((k - h) * pb.dim + i)) (Fin n) F ×
            Matrix (Fin i) (Fin n) F,
          some p ∈ (sampleTotalStage2 F pb n k (k - h) T i).support →
            (retryPMF (pb.dim * k) (sampleTotalHullTrial F p.1 p.2) none).toReal ≤ p_step := by
        rintro ⟨A, H⟩ hAH
        obtain ⟨_, hdim, hhdim, _, _, _⟩ := sampleTotalStage2_support_spec F pb T i hAH
        have ht0_le : Module.finrank F (projCodeMat pb T).generatedBy ≤ (k - h) * pb.dim :=
          finrank_projCodeMat_le pb T
        have hcodim_eq : Module.finrank F A.generatedBy.euclideanDual -
            Module.finrank F A.generatedBy.euclideanDual.euclideanHull =
            n - Module.finrank F A.generatedBy - Module.finrank F A.generatedBy.euclideanHull := by
          have hsum := A.generatedBy.finrank_add_finrank_euclideanDual
          rw [Fintype.card_fin] at hsum; rw [Submodule.euclideanHull_euclideanDual]; omega
        have htrial : (sampleTotalHullTrial F A H none).toReal ≤ p_base := by
          by_cases hlt : h < k
          · have hh0_lt := finrank_euclideanHull_projCodeMat_lt pb (by omega) hliT hLCD
            have hmul : (k - h) * pb.dim + h * pb.dim = pb.dim * k := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hhk, mul_comm]
            have h3 : 3 ≤ n - Module.finrank F A.generatedBy -
                Module.finrank F A.generatedBy.euclideanHull := by omega
            have hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank := by
              rw [rank_algoDual_mul_transpose]; omega
            refine sampleTotalHullTrial_none_toReal_le (by omega) A H hrank ?_
            rw [← hullFinset_euclideanDual]
            exact hull_card_div_soVariety_le_inv_of_three_le _ (hcodim_eq.symm ▸ h3)
          · have heq : h = k := by omega
            have hproj_bot : (projCodeMat pb T).generatedBy = ⊥ := by
              have hdim0 : (k - h) * pb.dim = 0 := by rw [show k - h = 0 by omega, zero_mul]
              rw [Matrix.generatedBy_eq_span_rows]
              have hemp : Set.range (projCodeMat pb T).row = ∅ := by
                ext v; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
                intro r; exact absurd r.isLt (by omega)
              rw [hemp, Submodule.span_empty]
            have hdimA : Module.finrank F A.generatedBy = i := by
              rw [hdim, hproj_bot, finrank_bot, zero_add]
            have hhdimA : Module.finrank F A.generatedBy.euclideanHull = i := by
              rw [hhdim, hproj_bot, Submodule.euclideanHull_bot, finrank_bot, zero_add]
            by_cases h3 : 3 ≤ n - i - i
            · have hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank := by
                rw [rank_algoDual_mul_transpose, hdimA, hhdimA]; omega
              refine sampleTotalHullTrial_none_toReal_le (by omega) A H hrank ?_
              rw [← hullFinset_euclideanDual]
              exact hull_card_div_soVariety_le_inv_of_three_le _
                (by rw [hcodim_eq, hdimA, hhdimA]; exact h3)
            · have hi_dk : i + 1 ≤ pb.dim * k := by rw [heq, mul_comm] at hi; exact hi
              have h2n : 2 * pb.dim * k = n := by omega
              have hi_last : i + 1 = pb.dim * k := by omega
              have hchar1 : quadraticChar F (-1) ^ (pb.dim * k) = 1 := by
                by_contra hne; exact hposs ⟨h2n, heq, hne⟩
              have hcodim2 : Module.finrank F A.generatedBy.euclideanDual -
                  Module.finrank F A.generatedBy.euclideanDual.euclideanHull = 2 := by
                rw [hcodim_eq, hdimA, hhdimA]; omega
              have hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank := by
                rw [rank_algoDual_mul_transpose, hdimA, hhdimA]; omega
              have hsoA : A.generatedBy.IsSelfOrthogonal := by
                rw [← Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal]
                exact Submodule.eq_of_le_of_finrank_eq A.generatedBy.euclideanHull_le_self
                  (by rw [hhdimA, hdimA])
              have hhyp : A.generatedBy.euclideanDual.euclideanSquareClass *
                  quadraticChar F (-1) = 1 := by
                rw [Submodule.euclideanSquareClass_euclideanDual,
                  Submodule.euclideanSquareClass_of_isSelfOrthogonal hsoA, one_mul, hhdimA,
                  ← pow_succ, hi_last, hchar1]
              refine sampleTotalHullTrial_none_toReal_le (by omega) A H hrank ?_
              rw [← hullFinset_euclideanDual]
              exact hull_card_div_soVariety_le_inv_of_codim_two_hyper _ hcodim2 hhyp
        rw [retryPMF_none, ENNReal.toReal_pow]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg htrial (pb.dim * k)
      have hstep_enn : ∀ p : Matrix (Fin ((k - h) * pb.dim + i)) (Fin n) F ×
            Matrix (Fin i) (Fin n) F,
          some p ∈ (sampleTotalStage2 F pb n k (k - h) T i).support →
            retryPMF (pb.dim * k) (sampleTotalHullTrial F p.1 p.2) none ≤ ENNReal.ofReal p_step :=
        fun p hp ↦ by
          rw [← ENNReal.ofReal_toReal
            ((retryPMF (pb.dim * k) (sampleTotalHullTrial F p.1 p.2)).apply_ne_top none)]
          exact ENNReal.ofReal_le_ofReal (hstep_bound p hp)
      rw [sampleTotalStage2_succ]
      refine ⟨?_, bind_opt_none_lt_one _ _ ih_lt hp_step_enn_lt1 hstep_enn⟩
      refine le_trans (bind_opt_none_toReal_le _ _ hp_step_nn hstep_bound) ?_
      push_cast; linarith

private lemma sampleTotalStage2_none_eq_one_of_impossible (F K : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Invertible (2 : F)] [Field K] [Algebra F K]
    (pb : PowerBasis F K) {n k : ℕ} (hk : 0 < k) (hn : 2 * pb.dim * k = n)
    (haniso : quadraticChar F (-1) ^ (pb.dim * k) ≠ 1) (T : Matrix (Fin 0) (Fin n) K) :
    sampleTotalStage2 F pb n k 0 T (k * pb.dim) none = 1 := by
  have hd_pos : 0 < pb.dim := by
    have : Module.Finite F K := pb.finite; rw [← pb.finrank]; exact Module.finrank_pos
  have hdk_pos : 0 < k * pb.dim := Nat.mul_pos hk hd_pos
  set m := k * pb.dim - 1
  have hm : k * pb.dim = m + 1 := (Nat.sub_add_cancel hdk_pos).symm
  have hcomm : k * pb.dim = pb.dim * k := mul_comm k pb.dim
  have h2dk : 2 * pb.dim * k = 2 * (pb.dim * k) := by ring
  have hmk : m + 1 = pb.dim * k := by omega
  rw [hm, sampleTotalStage2_succ]
  refine bind_opt_none_eq_one_of_support _ _ ?_
  rintro ⟨A, H⟩ hAH
  obtain ⟨_, hdim, hhdim, _, _, _⟩ := sampleTotalStage2_support_spec F pb T m hAH
  have hproj_bot : (projCodeMat pb T).generatedBy = ⊥ := by
    rw [Matrix.generatedBy_eq_span_rows]
    have hemp : Set.range (projCodeMat pb T).row = ∅ := by
      ext v; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro r; exact absurd r.isLt (by simp)
    rw [hemp, Submodule.span_empty]
  have hdimA : Module.finrank F A.generatedBy = m := by
    rw [hdim, hproj_bot, finrank_bot, zero_add]
  have hhdimA : Module.finrank F A.generatedBy.euclideanHull = m := by
    rw [hhdim, hproj_bot, Submodule.euclideanHull_bot, finrank_bot, zero_add]
  have hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank := by
    rw [rank_algoDual_mul_transpose, hdimA, hhdimA]; omega
  have hcodim2 : Module.finrank F A.generatedBy.euclideanDual -
      Module.finrank F A.generatedBy.euclideanDual.euclideanHull = 2 := by
    have hsum := A.generatedBy.finrank_add_finrank_euclideanDual
    rw [Fintype.card_fin, hdimA] at hsum; rw [Submodule.euclideanHull_euclideanDual, hhdimA]; omega
  have hsoA : A.generatedBy.IsSelfOrthogonal := by
    rw [← Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal]
    exact Submodule.eq_of_le_of_finrank_eq A.generatedBy.euclideanHull_le_self
      (by rw [hhdimA, hdimA])
  have hne1 : A.generatedBy.euclideanDual.euclideanSquareClass * quadraticChar F (-1) ≠ 1 := by
    rw [Submodule.euclideanSquareClass_euclideanDual,
      Submodule.euclideanSquareClass_of_isSelfOrthogonal hsoA, one_mul, hhdimA, ← pow_succ, hmk]
    exact haniso
  have hsoEq : soVarietyFinset A.generatedBy.euclideanDual = hullFinset A.generatedBy := by
    rw [← hullFinset_euclideanDual]
    exact soVarietyFinset_eq_hullFinset_of_codim_two_aniso _ hcodim2 hne1
  rw [retryPMF_none, sampleTotalHullTrial_none_eq_one_of_soVariety_eq A H hrank hsoEq, one_pow]

/-- Explicit Weierstrass / union failure-probability upper bound (`thm:algo:sampletotal`, part 2):
outside the impossible self-dual case `2 * d * k = n ∧ h = k ∧ χ_p(-1)^{d k} ≠ 1`,
`(sampleTotal ... none).toReal ≤ (sampleLCD K n (k - h) χ none).toReal ^ k +
(h * d) * (2 ^ (-n / 2) + |F|⁻¹) ^ (d * k)`. -/
theorem sampleTotal_none_le_weierstrass (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} {χ : ℤ} (hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n) (hhkχ : h = k → χ = 1)
    (hposs : ¬ (2 * pb.dim * k = n ∧ h = k ∧ quadraticChar F (-1) ^ (pb.dim * k) ≠ 1)) :
    (sampleTotal F K pb n k h χ none).toReal ≤
      (sampleLCD K n (k - h) χ none).toReal ^ k +
        (h * pb.dim : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹) ^ (pb.dim * k) := by
  rw [sampleTotal_of_valid F K pb hn hhk χ]
  set p₂ : ℝ := (h * pb.dim : ℝ) *
    ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card F : ℝ)⁻¹) ^ (pb.dim * k)
  have hstage1 : (retryPMF k (sampleLCD K n (k - h) χ) none).toReal =
      (sampleLCD K n (k - h) χ none).toReal ^ k := by rw [retryPMF_none, ENNReal.toReal_pow]
  rw [← hstage1]
  refine bind_opt_none_toReal_le _ _ (by positivity : 0 ≤ p₂) fun T hT ↦ ?_
  dsimp only
  rw [bind_opt_none_eq_self _ _ fun p ↦ map_some_none_eq_zero _ _]
  have hT_spec := sampleLCD_support_spec K (fun h0 ↦ hhkχ (by omega)) (retryPMF_support_some hT)
  have h2 := (sampleTotalStage2_none_le_and_lt_one F K pb hk hhk hn hposs
    hT_spec.1 hT_spec.2.1 (h * pb.dim) le_rfl).1
  simpa only [Nat.cast_mul] using h2

/-- Non-abortion (`thm:algo:sampletotal`, part 2b): outside the impossible self-dual case,
`sampleTotal` aborts with probability strictly less than `1`. -/
theorem sampleTotal_none_lt_one (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} {χ : ℤ} (hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n) (hχ : χ = 1 ∨ χ = -1) (hhkχ : h = k → χ = 1)
    (hposs : ¬ (2 * pb.dim * k = n ∧ h = k ∧ quadraticChar F (-1) ^ (pb.dim * k) ≠ 1)) :
    sampleTotal F K pb n k h χ none < 1 := by
  have hd_pos : 0 < pb.dim := by
    have : Module.Finite F K := pb.finite; rw [← pb.finrank]; exact Module.finrank_pos
  have h2dk : 2 * pb.dim * k = 2 * (pb.dim * k) := by ring
  have h2kh : 2 * (k - h) ≤ n := by
    have : 1 * k ≤ pb.dim * k := Nat.mul_le_mul_right k hd_pos
    omega
  rw [sampleTotal_of_valid F K pb hn hhk χ, bind_opt_none_eq]
  swap; · rfl
  dsimp only
  have hμ1 : retryPMF k (sampleLCD K n (k - h) χ) none < 1 :=
    retryPMF_none_lt_one hk (sampleLCD_none_lt_one K h2kh hχ (fun h0 ↦ hhkχ (by omega)))
  have hex : ∃ T : Matrix (Fin (k - h)) (Fin n) K,
      some T ∈ (retryPMF k (sampleLCD K n (k - h) χ)).support := by
    by_contra hno; push Not at hno
    have hsum0 : ∑' T : Matrix (Fin (k - h)) (Fin n) K,
        retryPMF k (sampleLCD K n (k - h) χ) (some T) = 0 :=
      tsum_eq_zero_iff.mpr fun T ↦ by simpa [PMF.mem_support_iff] using hno T
    have hsub := tsum_some_eq_one_sub_none' (retryPMF k (sampleLCD K n (k - h) χ))
    rw [hsum0] at hsub; exact (tsub_pos_iff_lt.mpr hμ1).ne' hsub.symm
  obtain ⟨T₀, hT₀⟩ := hex
  have hT₀_spec := sampleLCD_support_spec K (fun h0 ↦ hhkχ (by omega)) (retryPMF_support_some hT₀)
  have hT₀_lt := (sampleTotalStage2_none_le_and_lt_one F K pb hk hhk hn hposs
    hT₀_spec.1 hT₀_spec.2.1 (h * pb.dim) le_rfl).2
  have hsum_lt : (∑' T, retryPMF k (sampleLCD K n (k - h) χ) (some T) *
        sampleTotalStage2 F pb n k (k - h) T (h * pb.dim) none) <
      ∑' T, retryPMF k (sampleLCD K n (k - h) χ) (some T) := by
    rw [tsum_fintype, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ T₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ T₀)]
    have hrest_le : (∑ T ∈ Finset.univ.erase T₀,
          retryPMF k (sampleLCD K n (k - h) χ) (some T) *
            sampleTotalStage2 F pb n k (k - h) T (h * pb.dim) none) ≤
        ∑ T ∈ Finset.univ.erase T₀, retryPMF k (sampleLCD K n (k - h) χ) (some T) :=
      Finset.sum_le_sum fun T _ ↦ mul_le_of_le_one_right bot_le (PMF.coe_le_one _ _)
    have htot_le : (∑ T : Matrix (Fin (k - h)) (Fin n) K,
          retryPMF k (sampleLCD K n (k - h) χ) (some T)) ≤ 1 := by
      have hts := tsum_some_eq_one_sub_none' (retryPMF k (sampleLCD K n (k - h) χ))
      rw [tsum_fintype] at hts; rw [hts]; exact tsub_le_self
    have hrest_ne_top : (∑ T ∈ Finset.univ.erase T₀,
          retryPMF k (sampleLCD K n (k - h) χ) (some T) *
            sampleTotalStage2 F pb n k (k - h) T (h * pb.dim) none) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <|
        hrest_le.trans <| (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le).trans htot_le
    have hT₀_strict : retryPMF k (sampleLCD K n (k - h) χ) (some T₀) *
          sampleTotalStage2 F pb n k (k - h) T₀ (h * pb.dim) none <
        retryPMF k (sampleLCD K n (k - h) χ) (some T₀) := by
      simpa only [mul_one] using ENNReal.mul_lt_mul_right ((PMF.mem_support_iff _ _).mp hT₀)
        (PMF.apply_ne_top _ _) hT₀_lt
    exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hT₀_strict hrest_le
  calc retryPMF k (sampleLCD K n (k - h) χ) none + _
      = retryPMF k (sampleLCD K n (k - h) χ) none +
          ∑' T, retryPMF k (sampleLCD K n (k - h) χ) (some T) *
            sampleTotalStage2 F pb n k (k - h) T (h * pb.dim) none := by
        congr 1; exact tsum_congr fun T ↦
          congrArg _ (bind_opt_none_eq_self _ _ fun p ↦ map_some_none_eq_zero _ _)
    _ < retryPMF k (sampleLCD K n (k - h) χ) none +
          ∑' T, retryPMF k (sampleLCD K n (k - h) χ) (some T) :=
        ENNReal.add_lt_add_left (PMF.apply_ne_top _ _) hsum_lt
    _ = 1 := by rw [tsum_some_eq_one_sub_none', add_tsub_cancel_of_le (PMF.coe_le_one _ _)]

/-- Exact always-abort characterization (`thm:algo:sampletotal`, part 2c):
for valid parameters, `sampleTotal F K pb n k h χ none = 1` if and only if
`2 * pb.dim * k = n ∧ h = k ∧ quadraticChar F (-1) ^ (pb.dim * k) ≠ 1`. -/
theorem sampleTotal_none_eq_one_iff (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} {χ : ℤ} (hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n) (hχ : χ = 1 ∨ χ = -1) (hhkχ : h = k → χ = 1) :
    sampleTotal F K pb n k h χ none = 1 ↔
      2 * pb.dim * k = n ∧ h = k ∧ quadraticChar F (-1) ^ (pb.dim * k) ≠ 1 := by
  constructor
  · intro h1; by_contra hposs
    exact (sampleTotal_none_lt_one F K pb hk hhk hn hχ hhkχ hposs).ne h1
  · rintro ⟨h2n, rfl, haniso⟩
    rw [sampleTotal_of_valid F K pb hn le_rfl χ]
    refine bind_opt_none_eq_one_of_support _ _ fun T _ ↦ ?_
    dsimp only
    rw [bind_opt_none_eq_self _ _ fun p ↦ map_some_none_eq_zero _ _]
    revert T; rw [Nat.sub_self]; intro T _
    exact sampleTotalStage2_none_eq_one_of_impossible F K pb hk h2n haniso T

/-- Distribution-support remark following `thm:algo:sampletotal` (`self-orthogonal.tex` L1026):
conditioned on not aborting, the support of `sampleTotal` is contained in the set of full-rank
generator matrices of totally `h`-hollow `[n, k]`-codes over `K` with Euclidean hull dimension `h`
and Euclidean square class `χ`. -/
theorem condSomePMF_sampleTotal_support_subset (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Invertible (2 : F)] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Invertible (2 : K)]
    (pb : PowerBasis F K) {n k h : ℕ} {χ : ℤ} (hk : 0 < k) (hhk : h ≤ k)
    (hn : 2 * pb.dim * k ≤ n) (hhkχ : h = k → χ = 1)
    (hne : sampleTotal F K pb n k h χ none ≠ 1) :
    (condSomePMF (sampleTotal F K pb n k h χ) hne).support ⊆
      {A : Matrix (Fin k) (Fin n) K |
        LinearIndependent K A.row ∧
        Module.finrank K (totalHull F K A.generatedBy) = h ∧
        Module.finrank K A.generatedBy.euclideanHull = h ∧
        A.generatedBy.euclideanSquareClass = χ} := by
  intro A hA
  rw [PMF.mem_support_iff, condSomePMF_apply] at hA
  have hsome : some A ∈ (sampleTotal F K pb n k h χ).support := by
    rw [PMF.mem_support_iff]; intro h0; exact hA (by simp [h0])
  exact sampleTotal_support_spec F K pb hk hhk hn hhkχ hsome

end MainTheorem

/-! ### 4. Concrete Non-Vacuity and Impossible Self-Dual Witnesses -/

section NonVacuity

/-- Over any odd-characteristic extension `GaloisField 3 m` (`m ≠ 0`), `2 ≠ 0`. -/
theorem two_ne_zero_galoisField_three (m : ℕ) (hm : m ≠ 0) : (2 : GaloisField 3 m) ≠ 0 := by
  have : NeZero m := ⟨hm⟩
  intro h0
  have h2 : algebraMap (ZMod 3) (GaloisField 3 m) (2 : ZMod 3) = 0 := by
    simpa only [map_ofNat] using h0
  exact (by decide : (2 : ZMod 3) ≠ 0)
    ((algebraMap (ZMod 3) (GaloisField 3 m)).injective (h2.trans (map_zero _).symm))

/-- Concrete non-vacuity witness over `𝔽₉ / 𝔽₃` (`d = 2`, `n = 8`, `k = 2`, `h = 1`, `χ = 1`):
`sampleTotal` succeeds with positive probability (`none < 1`) and its conditioned support contains
a full-rank `2 × 8` generator matrix over `𝔽₉` whose total hull and Euclidean hull both have
dimension `1` and whose Euclidean square class is `1`. -/
theorem witness_sampleTotal_f9_hollow :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    let _ : Invertible (2 : GaloisField 3 2) :=
      invertibleOfNonzero (two_ne_zero_galoisField_three 2 (by decide))
    let pb : PowerBasis (ZMod 3) (GaloisField 3 2) :=
      Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 2)
    ∃ (hlt : sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 1 1 none < 1)
      (A : Matrix (Fin 2) (Fin 8) (GaloisField 3 2)),
      A ∈ (condSomePMF (sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 1 1) hlt.ne).support ∧
      LinearIndependent (GaloisField 3 2) A.row ∧
      Module.finrank (GaloisField 3 2) (totalHull (ZMod 3) (GaloisField 3 2) A.generatedBy) = 1 ∧
      Module.finrank (GaloisField 3 2) A.generatedBy.euclideanHull = 1 ∧
      A.generatedBy.euclideanSquareClass = 1 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  let _ : Invertible (2 : GaloisField 3 2) :=
    invertibleOfNonzero (two_ne_zero_galoisField_three 2 (by decide))
  let pb : PowerBasis (ZMod 3) (GaloisField 3 2) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 2)
  have hdim : pb.dim = 2 := pb.finrank.symm.trans (GaloisField.finrank 3 (by decide))
  have hlt : sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 1 1 none < 1 :=
    sampleTotal_none_lt_one (ZMod 3) (GaloisField 3 2) pb (by omega) (by omega) (by omega)
      (Or.inl rfl) (fun _ ↦ rfl) (by omega)
  obtain ⟨A, hA⟩ := (condSomePMF (sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 1 1) hlt.ne)
    |>.support_nonempty
  have hspec := condSomePMF_sampleTotal_support_subset (ZMod 3) (GaloisField 3 2) pb
    (by omega) (by omega) (by omega) (fun _ ↦ rfl) hlt.ne hA
  exact ⟨hlt, A, hA, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- Concrete non-vacuity witness over `𝔽₉ / 𝔽₃` (`d = 2`, `n = 8`, `k = 2`, `h = 2`, `χ = 1`):
even at the tight rate bound `2 * d * k = 8 = n`, since `(-1)^4 = 1`, `sampleTotal` succeeds with
positive probability and outputs a full-rank totally self-orthogonal `[8, 2]`-code over `𝔽₉`. -/
theorem witness_sampleTotal_f9_totally_self_orthogonal :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    let _ : Invertible (2 : GaloisField 3 2) :=
      invertibleOfNonzero (two_ne_zero_galoisField_three 2 (by decide))
    let pb : PowerBasis (ZMod 3) (GaloisField 3 2) :=
      Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 2)
    ∃ (hlt : sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 2 1 none < 1)
      (A : Matrix (Fin 2) (Fin 8) (GaloisField 3 2)),
      A ∈ (condSomePMF (sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 2 1) hlt.ne).support ∧
      LinearIndependent (GaloisField 3 2) A.row ∧
      IsTotallySelfOrthogonalCode (ZMod 3) (GaloisField 3 2) A.generatedBy ∧
      Module.finrank (GaloisField 3 2) (totalHull (ZMod 3) (GaloisField 3 2) A.generatedBy) = 2 ∧
      A.generatedBy.euclideanSquareClass = 1 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  let _ : Invertible (2 : GaloisField 3 2) :=
    invertibleOfNonzero (two_ne_zero_galoisField_three 2 (by decide))
  let pb : PowerBasis (ZMod 3) (GaloisField 3 2) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 2)
  have hdim : pb.dim = 2 := pb.finrank.symm.trans (GaloisField.finrank 3 (by decide))
  have hchar : quadraticChar (ZMod 3) (-1) ^ (pb.dim * 2) = 1 := by
    rw [hdim, show quadraticChar (ZMod 3) (-1) = -1 by decide]; decide
  have hlt : sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 2 1 none < 1 :=
    sampleTotal_none_lt_one (ZMod 3) (GaloisField 3 2) pb (by omega) (by omega) (by omega)
      (Or.inl rfl) (fun _ ↦ rfl) (fun ⟨_, _, hne⟩ ↦ hne hchar)
  obtain ⟨A, hA⟩ := (condSomePMF (sampleTotal (ZMod 3) (GaloisField 3 2) pb 8 2 2 1) hlt.ne)
    |>.support_nonempty
  have hspec := condSomePMF_sampleTotal_support_subset (ZMod 3) (GaloisField 3 2) pb
    (by omega) (by omega) (by omega) (fun _ ↦ rfl) hlt.ne hA
  have hdimA : Module.finrank (GaloisField 3 2) A.generatedBy = 2 := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hspec.1, Fintype.card_fin]
  have htso : IsTotallySelfOrthogonalCode (ZMod 3) (GaloisField 3 2) A.generatedBy := by
    rw [isTotallySelfOrthogonalCode_iff_totalHull_eq]
    exact Submodule.eq_of_le_of_finrank_eq (totalHull_le _ _ _) (hspec.2.1.trans hdimA.symm)
  exact ⟨hlt, A, hA, hspec.1, htso, hspec.2.1, hspec.2.2.2⟩

/-- Concrete impossible self-dual abort witness over `𝔽₂₇ / 𝔽₃` (`d = 3`, `n = 6`, `k = 1`,
`h = 1`, `χ = 1`): here `2 * d * k = 6 = n`, `h = k = 1`, and `χ_3(-1)^3 = (-1)^3 = -1 ≠ 1`, so
`sampleTotal` always aborts (`none = 1`). -/
theorem witness_sampleTotal_f27_impossible_self_dual :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
    let _ : Invertible (2 : GaloisField 3 3) :=
      invertibleOfNonzero (two_ne_zero_galoisField_three 3 (by decide))
    let pb : PowerBasis (ZMod 3) (GaloisField 3 3) :=
      Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 3)
    pb.dim = 3 ∧
    quadraticChar (ZMod 3) (-1) ^ (pb.dim * 1) ≠ 1 ∧
    sampleTotal (ZMod 3) (GaloisField 3 3) pb 6 1 1 1 none = 1 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  let _ : DecidableEq (GaloisField 3 3) := Classical.decEq _
  let _ : Invertible (2 : GaloisField 3 3) :=
    invertibleOfNonzero (two_ne_zero_galoisField_three 3 (by decide))
  let pb : PowerBasis (ZMod 3) (GaloisField 3 3) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 3)
  have hdim : pb.dim = 3 := pb.finrank.symm.trans (GaloisField.finrank 3 (by decide))
  have hchar : quadraticChar (ZMod 3) (-1) ^ (pb.dim * 1) ≠ 1 := by
    rw [hdim, show quadraticChar (ZMod 3) (-1) = -1 by decide]; decide
  refine ⟨hdim, hchar, (sampleTotal_none_eq_one_iff (ZMod 3) (GaloisField 3 3) pb
    (by omega) (by omega) (by omega) (Or.inl rfl) (fun _ ↦ rfl)).mpr
      ⟨by omega, rfl, hchar⟩⟩

end NonVacuity

end Papers.arxiv_2610_08664

end
