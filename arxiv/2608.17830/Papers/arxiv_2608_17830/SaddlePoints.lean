module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.Inertia
public import Papers.arxiv_2608_17830.NonDegeneracy
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.LinearAlgebra.Matrix.SymmetricSignature
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Degenerate Stationarity, Critical Points, and Local Saddle Points

Formalization of Section 2.4 of Cipolla, Stein,
and Zemkoho (`arXiv:2608.17830`):

- **Joint objective, critical points, and local saddle points**: `jointObj`, `psiMap`,
  `IsCriticalPointWith`,
  `IsCriticalPoint`, `IsLocalSaddlePoint`, `jointKKT_iff_isCriticalPointWith`, and
  `isStationaryWith_iff_isCriticalPointWith`.
- **Jacobian `DΨ` and non-degenerate criticality**: `dPsi`, `IsNonDegenerateCriticalPointWith`,
  `IsNonDegenerateCriticalPoint`, `dPsi_eq_congr_dPhi`, `isUnit_dPhi_iff_isUnit_dPsi`,
  `isNonDegenerateStationaryTuple_iff_isNonDegenerateCriticalPointWith`, and
  `isNonDegenerateStationary_iff_exists_isNonDegenerateCriticalPointWith`.
- **Repaired non-degenerate criticality characterization**:
  `isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate` and
  `isNonDegenerateCriticalPointWith_nonneg_iff_isOuterNonDegenerate`.
- **ASCS, joint LICQ, matrix `C`, and optimality indices**: `activeZ`,
  `activeZMat`, `HasASCS`, `jointConstraintMat`, `HasJointLICQ`, `tangentJoint`,
  `jointReducedBlock`, `jointRestrictedHessian`, `linearIndexPos`, `linearIndexLiteral`,
  `quadraticIndex`, `isNonDegenerateCriticalPointWith_iff`,
  `localMin_iff_linearIndexPos_zero_and_quadraticIndex_zero`, and
  `localMax_iff_linearIndexPos_eq_card_and_quadraticIndex_max`.
- **Saddle point index theorem and local saddle point sufficiency**: `outerRestrictedHessian`,
  `outerNegInertia`,
  `nd_saddle_index_formula`, `card_activeZ_pos_sigma_eq_activeY`,
  `card_activeZ_neg_sigma_eq_activeX`, and `isLocalSaddlePoint_of_ososc`.
- Concrete examples and errata witnesses live in
  `Papers.arxiv_2608_17830.SaddleExamples`: `corNdcritCounterexampleProblem`,
  `cor_ndcrit_counterexample`, `linearIndexLiteralCounterexampleProblem`,
  `linearIndexLiteral_counterexample`, `runningExample_sigma_signs`, and
  `runningExample_localSaddlePoint`.

## Formalization Notes

1. `\label{cor:ndcrit}` (`MinMax.tex:899-901`) omits the multiplier sign/stationarity condition
   `s_O, s_I ≥ 0`: `cor_ndcrit_counterexample` (in `SaddleExamples.lean`) exhibits a
   `QuadraticMinMaxProblem 2 2 1 1` with inner non-degenerate `ȳ ∈ S(x̄)` where `(x̄, ȳ)` is a
   non-degenerate critical point (`σ = (1, 0, 0, 1)`) yet `x̄` is not stationary (unique
   `s_O = (-1, 0)` violates `s_O ≥ 0`).
   `isNonDegenerateCriticalPointWith_nonneg_iff_isOuterNonDegenerate` proves the sharp repair.
2. Under `\label{eq:Psi}` (`+ σ`), `σ = (-s_O, s_I)` has negative entries on `I_{x̄}` and
   positive entries on `I_{ȳ}`. Thus the literal prose `"number of negative entries of σ_{I_z}"`
   in `MinMax.tex:923` counts `|I_{x̄}|` (`card_activeZ_neg_sigma_eq_activeX`) rather than
   `|I_{ȳ}|`, contradicting both `MinMax.tex:923` (`local min iff LI = 0 ∧ QI = 0`) and
   `\label{the:ndsaddle}` (`LI = |I_{ȳ}|`), while `MinMax.tex:954` swaps the signs on `I_{x̄}`
   and `I_{ȳ}` (witnessed by `linearIndexLiteral_counterexample` and `runningExample_sigma_signs`
   in `SaddleExamples.lean`). Counting `0 < σ_k` (`linearIndexPos`, i.e., negative entries of `-σ`)
   makes all results hold.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

/-! ### 1. Private Helpers, Active Joint Indices, ASCS, and Linear Indices -/

section Helpers

private lemma isSymm_iff_isHermitian {ι : Type*} (A : Matrix ι ι ℝ) :
    A.IsSymm ↔ A.IsHermitian :=
  ⟨fun h ↦ by ext i j; simpa using congrFun₂ h i j,
   fun h ↦ by ext i j; simpa using congrFun₂ h i j⟩

private lemma isSymm_saddleBlock {ι τ : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix τ ι ℝ) : (Matrix.fromBlocks A Bᵀ B 0).IsSymm := by
  ext (i | i) (j | j) <;> [exact congrFun₂ hA.eq i j; rfl; rfl; rfl]

private lemma isUnit_iff_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ Function.Injective M.mulVec := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nullity_eq_zero_iff_det_ne_zero,
    ← Matrix.rank_eq_card_iff_mulVec_injective]
  have h := M.rank_add_nullity; omega

private lemma isUnit_iff_forall_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0 := by
  rw [isUnit_iff_mulVec_injective]
  exact ⟨fun hinj v hv ↦ hinj (hv.trans (Matrix.mulVec_zero M).symm),
    fun h v₁ v₂ hv ↦ sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub, hv, sub_self]))⟩

private lemma isHermitian_signature_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : hM.signature = M.signature := by
  have hM' : (M.map ((↑) : ℝ → ℝ)).IsHermitian := by simpa using hM
  simpa using hM'.signature_map_ofReal

private lemma signature_eq_card_sub_two_mul_negInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hU : IsUnit M) :
    M.signature = (Fintype.card ι : ℤ) - 2 * (hM.negInertia : ℤ) := by
  have h2 := hM.two_mul_negInertia
  rw [isHermitian_signature_eq hM, Matrix.rank_of_isUnit M hU] at h2; omega

private lemma negInertia_eq_zero_iff_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : hM.negInertia = 0 ↔ M.PosSemidef := by
  classical
  rw [hM.negInertia_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]; simp

private lemma posDef_of_isHermitian_negInertia_zero_of_isUnit {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hneg : hM.negInertia = 0)
    (hU : IsUnit M) : M.PosDef := by
  rw [hM.posDef_iff_eigenvalues_pos]
  have hnn := ((negInertia_eq_zero_iff_posSemidef hM).mp hneg).eigenvalues_nonneg
  have hzero := hM.card_eigenvalues_eq_zero
  rw [M.nullity_eq_zero_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det M).mp hU).ne_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  exact fun i ↦ lt_of_le_of_ne (hnn i) (Ne.symm (by simpa using hzero (Finset.mem_univ i)))

private lemma dotProduct_transpose_mul_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (c d : κ → ℝ) :
    c ⬝ᵥ ((Nᵀ * A * N) *ᵥ d) = (N *ᵥ c) ⬝ᵥ (A *ᵥ (N *ᵥ d)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma fromBlocks_mulVec_elim {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (u : γ → ℝ) (v : δ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  rw [Matrix.fromBlocks_mulVec]; rfl

private lemma active_vanish_of_abs_compl_row {k : Type*} [DecidableEq k]
    {r s dr ds : k → ℝ} {act : Finset k} {M : Matrix ↥act k ℝ}
    (hM : ∀ (u : ↥act → ℝ) (l : k), (Mᵀ *ᵥ u) l = if hl : l ∈ act then u ⟨l, hl⟩ else 0)
    (hact : ∀ i, i ∈ act ↔ r i = 0) (hc : ∀ i, s i * r i = 0)
    (hsc : ∀ i, 0 < |s i| + r i) (hrow : ∀ i, s i * dr i + r i * ds i = 0) :
    (∀ i ∈ act, dr i = 0) ∧ Mᵀ *ᵥ (fun i : ↥act ↦ ds i.1) = ds := by
  refine ⟨fun i hi ↦ ?_, funext fun i ↦ ?_⟩
  · have hr0 := (hact i).mp hi
    have hs0 : s i ≠ 0 := fun hs ↦ by simpa [hs, hr0] using hsc i
    exact (mul_eq_zero.mp (by simpa [hr0] using hrow i)).resolve_left hs0
  · rw [hM]; split_ifs with hi; · rfl
    have hr0 : r i ≠ 0 := mt (hact i).mpr hi
    have hs0 : s i = 0 := (mul_eq_zero.mp (hc i)).resolve_right hr0
    exact ((mul_eq_zero.mp (by simpa [hs0] using hrow i)).resolve_left hr0).symm

private lemma compl_row_zero_of_abs_active {k : Type*} [DecidableEq k]
    {r s dr : k → ℝ} {act : Finset k} {M : Matrix ↥act k ℝ}
    (hM : ∀ (u : ↥act → ℝ) (l : k), (Mᵀ *ᵥ u) l = if hl : l ∈ act then u ⟨l, hl⟩ else 0)
    (hact : ∀ i, i ∈ act ↔ r i = 0) (hc : ∀ i, s i * r i = 0) (du : ↥act → ℝ)
    (hdr : ∀ i ∈ act, dr i = 0) (i : k) : s i * dr i + r i * (Mᵀ *ᵥ du) i = 0 := by
  by_cases hi : i ∈ act
  · rw [hdr i hi, (hact i).mp hi, mul_zero, zero_mul, add_zero]
  · have hs0 : s i = 0 := (mul_eq_zero.mp (hc i)).resolve_right (mt (hact i).mpr hi)
    rw [hs0, hM, dite_eq_right hi, zero_mul, mul_zero, add_zero]

private lemma negInertia_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.negInertia = hB.negInertia := by subst h; rfl

private lemma kerRestricted_isHermitian {ι τ : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (B : Matrix τ ι ℝ) :
    ((kerBasisMatrix B)ᵀ * Q * kerBasisMatrix B).IsHermitian :=
  (isSymm_iff_isHermitian _).mp (by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hQ.eq, Matrix.mul_assoc])

private lemma sumElim_eq_zero_iff {α β : Type*} {u : α → ℝ} {v : β → ℝ} :
    Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i), funext fun j ↦ congrFun h (.inr j)⟩,
   fun ⟨hu, hv⟩ ↦ by ext (i | j) <;> [exact congrFun hu i; exact congrFun hv j]⟩

private def signedPermMat {α β : Type*} [DecidableEq α] (e : β ≃ α) (s : β → ℝ) :
    Matrix α β ℝ :=
  Matrix.of fun a b ↦ if a = e b then s b else 0

private lemma signedPermMat_transpose_mul_mul {α β : Type*} [Fintype α] [DecidableEq α]
    (e : β ≃ α) (s : β → ℝ) (M : Matrix α α ℝ) (r c : β) :
    ((signedPermMat e s)ᵀ * M * signedPermMat e s) r c = s r * M (e r) (e c) * s c := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (e r)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e c)]
    · simp only [Matrix.transpose_apply, signedPermMat, Matrix.of_apply, ite_true]; ring
    · intro b _ hb; simp [signedPermMat, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [signedPermMat, ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma signedPermMat_conj_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) {s : β → ℝ} (hs : ∀ b, s b * s b = 1)
    (M : Matrix α α ℝ) :
    (signedPermMat e s)ᵀ * M * signedPermMat e s =
      Matrix.diagonal s * M.submatrix e e * (Matrix.diagonal s)ᵀ ∧
      IsUnit (Matrix.diagonal s).det := by
  have hDT : (Matrix.diagonal s)ᵀ = Matrix.diagonal s := by
    ext i j; by_cases hij : i = j <;> [exact (by subst hij; rfl); simp [hij, Ne.symm hij]]
  refine ⟨by ext r c; rw [signedPermMat_transpose_mul_mul, hDT, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply]; ring, ?_⟩
  have hDsq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hs]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨Matrix.diagonal s, Matrix.diagonal s, hDsq, hDsq⟩, rfl⟩

private lemma isUnit_iff_isUnit_signedPerm_congr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) {s : β → ℝ} (hs : ∀ b, s b * s b = 1)
    (M : Matrix α α ℝ) :
    IsUnit M ↔ IsUnit ((signedPermMat e s)ᵀ * M * signedPermMat e s) := by
  obtain ⟨hEq, hD⟩ := signedPermMat_conj_eq e hs M
  have hDT : IsUnit ((Matrix.diagonal s)ᵀ).det := by simpa using hD
  rw [hEq, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_submatrix_equiv_self e M, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ ⟨⟨hD, h⟩, hDT⟩, fun h ↦ h.1.2⟩

private lemma signature_signedPerm_congr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (e : β ≃ α) {s : β → ℝ} (hs : ∀ b, s b * s b = 1) (M : Matrix α α ℝ) :
    ((signedPermMat e s)ᵀ * M * signedPermMat e s).signature = M.signature := by
  classical
  obtain ⟨hEq, hD⟩ := signedPermMat_conj_eq e hs M
  rw [hEq, Matrix.signature_congr hD]
  simpa using Matrix.signature_submatrix_equiv_self e.symm M

end Helpers

section ActiveJoint

/-- Active index set `I_z = {k | z_k = 0}` for joint vectors `z = (x, y) ≥ 0`. -/
noncomputable def activeZ {n m : ℕ} (z : Fin n ⊕ Fin m → ℝ) : Finset (Fin n ⊕ Fin m) :=
  Finset.univ.filter fun k ↦ z k = 0

@[simp, grind =]
theorem mem_activeZ_iff {n m : ℕ} {z : Fin n ⊕ Fin m → ℝ} {k : Fin n ⊕ Fin m} :
    k ∈ activeZ z ↔ z k = 0 := by simp [activeZ]

theorem activeZ_sumElim_inl {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin n) :
    Sum.inl i ∈ activeZ (Sum.elim x y) ↔ i ∈ activeX x := by simp

theorem activeZ_sumElim_inr {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (j : Fin m) :
    Sum.inr j ∈ activeZ (Sum.elim x y) ↔ j ∈ activeY y := by simp

/-- Equivalence identifying `I_{x} ⊕ I_{y}` with `I_{(x, y)}`. -/
noncomputable def activeZSumEquiv {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    ↥(activeX x) ⊕ ↥(activeY y) ≃ ↥(activeZ (Sum.elim x y)) where
  toFun
    | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, (activeZ_sumElim_inl x y i).mpr hi⟩
    | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, (activeZ_sumElim_inr x y j).mpr hj⟩
  invFun
    | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, (activeZ_sumElim_inl x y i).mp hi⟩
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, (activeZ_sumElim_inr x y j).mp hj⟩
  left_inv := by rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> rfl
  right_inv := by rintro ⟨i | j, h⟩ <;> rfl

theorem card_activeZ_sumElim {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (activeZ (Sum.elim x y)).card = (activeX x).card + (activeY y).card := by
  have h := Fintype.card_congr (activeZSumEquiv x y)
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  exact h.symm

/-- Selector matrix `mathds{1}_z` whose rows are `(e_k)^ᵀ` for `k ∈ I_z`. -/
def activeZMat {n m : ℕ} (z : Fin n ⊕ Fin m → ℝ) : Matrix ↥(activeZ z) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun k l ↦ if (k : Fin n ⊕ Fin m) = l then 1 else 0

@[simp]
theorem activeZMat_mulVec {n m : ℕ} (z v : Fin n ⊕ Fin m → ℝ) (k : ↥(activeZ z)) :
    (activeZMat z *ᵥ v) k = v k.1 := by simp [activeZMat, Matrix.mulVec, dotProduct]

theorem activeZMat_transpose_mulVec {n m : ℕ} (z : Fin n ⊕ Fin m → ℝ)
    (u : ↥(activeZ z) → ℝ) (l : Fin n ⊕ Fin m) :
    ((activeZMat z)ᵀ *ᵥ u) l = if hl : l ∈ activeZ z then u ⟨l, hl⟩ else 0 := by
  classical
  simp only [activeZMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with hl
  · exact (Finset.sum_eq_single ⟨l, hl⟩ (fun b _ hne ↦ by
      simp [show (b : Fin n ⊕ Fin m) ≠ l from fun h ↦ hne (Subtype.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
  · exact Finset.sum_eq_zero fun b _ ↦ by
      simp [show (b : Fin n ⊕ Fin m) ≠ l from fun h ↦ hl (h ▸ b.2)]

/-- Absolute strict complementary slackness `(ASCS)`: `∀ k, 0 < |σ_k| + z_k`. -/
def HasASCS {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∀ k, 0 < |sigma k| + z k

theorem hasASCS_def {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) :
    HasASCS z sigma = (∀ k, 0 < |sigma k| + z k) := rfl

@[simp, grind =]
theorem hasASCS_iff {n m : ℕ} {z sigma : Fin n ⊕ Fin m → ℝ} :
    HasASCS z sigma ↔ ∀ k, 0 < |sigma k| + z k := Iff.rfl

theorem hasASCS_sumElim_iff {n m : ℕ} {x sO : Fin n → ℝ} {y sI : Fin m → ℝ}
    (hsO : ∀ i, 0 ≤ sO i) (hsI : ∀ j, 0 ≤ sI j) :
    HasASCS (Sum.elim x y) (Sum.elim (-sO) sI) ↔
      QuadraticMinMaxProblem.HasOuterStrictCompl x sO ∧
        QuadraticMinMaxProblem.HasInnerStrictCompl y sI := by
  simp only [hasASCS_iff, QuadraticMinMaxProblem.hasOuterStrictCompl_iff,
    QuadraticMinMaxProblem.hasInnerStrictCompl_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ by simpa [abs_of_nonneg (hsO i)] using h (.inl i),
      fun j ↦ by simpa [abs_of_nonneg (hsI j)] using h (.inr j)⟩,
    fun ⟨hO, hI⟩ ↦ by rintro (i | j) <;>
      [simpa [abs_of_nonneg (hsO i)] using hO i; simpa [abs_of_nonneg (hsI j)] using hI j]⟩

/-- Linear index counting positive entries `0 < σ_k` on active indices `k ∈ I_z`, corresponding to
negative entries of the minimization multiplier `-σ`. -/
noncomputable def linearIndexPos {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) : ℕ := by
  classical exact ((activeZ z).filter fun k ↦ 0 < sigma k).card

/-- Literal negative-entry count `σ_k < 0` on active indices `k ∈ I_z`. -/
noncomputable def linearIndexLiteral {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) : ℕ := by
  classical exact ((activeZ z).filter fun k ↦ sigma k < 0).card

theorem linearIndexPos_def {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) :
    linearIndexPos z sigma = @Finset.card (Fin n ⊕ Fin m) (@Finset.filter (Fin n ⊕ Fin m)
      (fun k ↦ 0 < sigma k) (Classical.decPred _) (activeZ z)) := rfl

theorem linearIndexLiteral_def {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) :
    linearIndexLiteral z sigma = @Finset.card (Fin n ⊕ Fin m) (@Finset.filter (Fin n ⊕ Fin m)
      (fun k ↦ sigma k < 0) (Classical.decPred _) (activeZ z)) := rfl

theorem linearIndexPos_le_card {n m : ℕ} (z sigma : Fin n ⊕ Fin m → ℝ) :
    linearIndexPos z sigma ≤ (activeZ z).card := by
  rw [linearIndexPos_def]; exact Finset.card_filter_le _ _

theorem linearIndexPos_eq_zero_iff {n m : ℕ} {z sigma : Fin n ⊕ Fin m → ℝ} :
    linearIndexPos z sigma = 0 ↔ ∀ k ∈ activeZ z, sigma k ≤ 0 := by
  rw [linearIndexPos_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp only [not_lt]

theorem linearIndexPos_eq_card_iff {n m : ℕ} {z sigma : Fin n ⊕ Fin m → ℝ} :
    linearIndexPos z sigma = (activeZ z).card ↔ ∀ k ∈ activeZ z, 0 < sigma k := by
  rw [linearIndexPos_def, Finset.card_filter_eq_iff]

/-- Under `(OSCS)` and `(ISCS)`, positive entries of `(-s_O, s_I)` on `I_{(x, y)}` count
`|I_y|`. -/
theorem card_activeZ_pos_sigma_eq_activeY {n m : ℕ} {x sO : Fin n → ℝ} {y sI : Fin m → ℝ}
    (hOSC : QuadraticMinMaxProblem.HasOuterStrictCompl x sO)
    (hISC : QuadraticMinMaxProblem.HasInnerStrictCompl y sI) :
    linearIndexPos (Sum.elim x y) (Sum.elim (-sO) sI) = (activeY y).card := by
  classical
  rw [linearIndexPos_def]; symm
  refine Finset.card_bij (fun j _ ↦ Sum.inr j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, activeZ_sumElim_inr]
    exact ⟨hj, by simpa [mem_activeY_iff.mp hj] using hISC j⟩
  · rw [Finset.mem_filter] at hk; rcases k with i | j
    · rw [activeZ_sumElim_inl, mem_activeX_iff] at hk
      simp only [Sum.elim_inl, Pi.neg_apply] at hk
      linarith [show 0 < sO i by simpa [hk.1] using hOSC i, hk.2]
    · exact ⟨j, (activeZ_sumElim_inr x y j).mp hk.1, rfl⟩

/-- Under `(OSCS)` and `(ISCS)`, negative entries of `(-s_O, s_I)` on `I_{(x, y)}` count
`|I_x|`. -/
theorem card_activeZ_neg_sigma_eq_activeX {n m : ℕ} {x sO : Fin n → ℝ} {y sI : Fin m → ℝ}
    (hOSC : QuadraticMinMaxProblem.HasOuterStrictCompl x sO)
    (hISC : QuadraticMinMaxProblem.HasInnerStrictCompl y sI) :
    linearIndexLiteral (Sum.elim x y) (Sum.elim (-sO) sI) = (activeX x).card := by
  classical
  rw [linearIndexLiteral_def]; symm
  refine Finset.card_bij (fun i _ ↦ Sum.inl i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, activeZ_sumElim_inl]
    exact ⟨hi, by simpa using show 0 < sO i by simpa [mem_activeX_iff.mp hi] using hOSC i⟩
  · rw [Finset.mem_filter] at hk; rcases k with i | j
    · exact ⟨i, (activeZ_sumElim_inl x y i).mp hk.1, rfl⟩
    · rw [activeZ_sumElim_inr, mem_activeY_iff] at hk
      simp only [Sum.elim_inr] at hk
      linarith [show 0 < sI j by simpa [hk.1] using hISC j, hk.2]

end ActiveJoint

namespace QuadraticMinMaxProblem

section CriticalPoints
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Joint quadratic objective `f(z) = (1 / 2) zᵀ Q z + cᵀ z` on `ℝ^{n + m}`. -/
noncomputable def jointObj (z : Fin n ⊕ Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (P.jointQ *ᵥ z)) + P.jointC ⬝ᵥ z

theorem jointObj_def (z : Fin n ⊕ Fin m → ℝ) :
    P.jointObj z = (1 / 2 : ℝ) * (z ⬝ᵥ (P.jointQ *ᵥ z)) + P.jointC ⬝ᵥ z := rfl

theorem jointObj_eq_qpObj (z : Fin n ⊕ Fin m → ℝ) :
    P.jointObj z = Optimization.qpObj P.jointQ P.jointC z := by
  rw [jointObj_def, Optimization.qpObj_def, add_comm]

@[simp, grind =]
theorem jointObj_sumElim (x : Fin n → ℝ) (y : Fin m → ℝ) :
    P.jointObj (Sum.elim x y) = P.obj x y :=
  P.obj_eq_joint.symm

/-- Critical-point map `Ψ(z, λ, σ)`. -/
def psiMap (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (sigma : Fin n ⊕ Fin m → ℝ) :
    ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) → ℝ :=
  Sum.elim (P.jointQ *ᵥ z + P.jointC + P.jointAᵀ *ᵥ lam + sigma)
    (Sum.elim (P.jointA *ᵥ z - P.jointB) (sigma * z))

/-- `z` is a critical point of `f` on `Ω` witnessed by multipliers `(λ, σ)`. -/
def IsCriticalPointWith (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (sigma : Fin n ⊕ Fin m → ℝ) : Prop :=
  z ∈ P.jointSet ∧ P.psiMap z lam sigma = 0

/-- `z ∈ Ω` is a critical point of `f` on `Ω`. -/
def IsCriticalPoint (z : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ lam sigma, P.IsCriticalPointWith z lam sigma

/-- `z` is a local saddle point of `f` on `Ω`: a critical point that is neither a local minimal
nor a local maximal point of `f` on `Ω`. -/
def IsLocalSaddlePoint (z : Fin n ⊕ Fin m → ℝ) : Prop :=
  P.IsCriticalPoint z ∧ ¬ IsLocalMinOn P.jointObj P.jointSet z ∧
    ¬ IsLocalMaxOn P.jointObj P.jointSet z

theorem psiMap_def (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (sigma : Fin n ⊕ Fin m → ℝ) :
    P.psiMap z lam sigma =
      Sum.elim (P.jointQ *ᵥ z + P.jointC + P.jointAᵀ *ᵥ lam + sigma)
        (Sum.elim (P.jointA *ᵥ z - P.jointB) (sigma * z)) := rfl

theorem isCriticalPointWith_iff {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {sigma : Fin n ⊕ Fin m → ℝ} :
    P.IsCriticalPointWith z lam sigma ↔ z ∈ P.jointSet ∧ P.psiMap z lam sigma = 0 := Iff.rfl

theorem isCriticalPoint_iff {z : Fin n ⊕ Fin m → ℝ} :
    P.IsCriticalPoint z ↔ ∃ lam sigma, P.IsCriticalPointWith z lam sigma := Iff.rfl

theorem isLocalSaddlePoint_iff {z : Fin n ⊕ Fin m → ℝ} :
    P.IsLocalSaddlePoint z ↔
      P.IsCriticalPoint z ∧ ¬ IsLocalMinOn P.jointObj P.jointSet z ∧
        ¬ IsLocalMaxOn P.jointObj P.jointSet z := Iff.rfl

private lemma psiMap_sumElim_eq_zero_iff {x sO : Fin n → ℝ} {y sI : Fin m → ℝ}
    {lamO : Fin p → ℝ} {lamI : Fin q → ℝ} :
    P.psiMap (Sum.elim x y) (Sum.elim lamO lamI) (Sum.elim (-sO) sI) = 0 ↔
      (P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO = 0) ∧
      (-(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI = 0) ∧
      (P.AO *ᵥ x = P.bO) ∧ (P.AI *ᵥ x + P.BI *ᵥ y = P.bI) ∧
      (∀ i, x i * sO i = 0) ∧ (∀ j, y j * sI j = 0) := by
  have h1 : P.jointQ *ᵥ Sum.elim x y + P.jointC + P.jointAᵀ *ᵥ Sum.elim lamO lamI +
      Sum.elim (-sO) sI = Sum.elim
        (P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO)
        (-(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI) := by
    rw [P.jointQ_def, P.jointC_def, P.jointA_def, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, fromBlocks_mulVec_elim, fromBlocks_mulVec_elim]
    ext (i | j) <;> simp [Matrix.zero_mulVec, Matrix.neg_mulVec] <;> ring
  have h2 : P.jointA *ᵥ Sum.elim x y - P.jointB =
      Sum.elim (P.AO *ᵥ x - P.bO) (P.AI *ᵥ x + P.BI *ᵥ y - P.bI) := by
    rw [P.jointA_def, P.jointB_def, fromBlocks_mulVec_elim]
    ext (i | j) <;> simp [Matrix.zero_mulVec]
  have h3 : Sum.elim (-sO) sI * Sum.elim x y = 0 ↔
      (∀ i, x i * sO i = 0) ∧ (∀ j, y j * sI j = 0) := by
    rw [show Sum.elim (-sO) sI * Sum.elim x y =
          Sum.elim (fun i ↦ -(x i * sO i)) (fun j ↦ y j * sI j) from
        by ext (i | j) <;> simp [mul_comm],
      sumElim_eq_zero_iff, funext_iff, funext_iff]
    simp only [Pi.zero_apply, neg_eq_zero]
  rw [psiMap_def, sumElim_eq_zero_iff, sumElim_eq_zero_iff, h1, sumElim_eq_zero_iff, h2,
    sumElim_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero, h3]
  simp only [and_assoc]

/-- Equivalence between joint KKT tuples and critical-point multipliers `λ = (λ_O, λ_I)`,
`σ = (-s_O, s_I)` with `s_O, s_I ≥ 0`. -/
theorem jointKKT_iff_isCriticalPointWith {x sO : Fin n → ℝ} {y sI : Fin m → ℝ}
    {lamO : Fin p → ℝ} {lamI : Fin q → ℝ} :
    P.JointKKT x y lamO sO lamI sI ↔
      P.IsCriticalPointWith (Sum.elim x y) (Sum.elim lamO lamI) (Sum.elim (-sO) sI) ∧
        (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j) := by
  refine ⟨fun ⟨⟨hx, hsO, hcO, hstO⟩, ⟨hy, hsI, hcI, hstI⟩⟩ ↦
      ⟨⟨P.mem_jointSet_iff_outer_inner.mpr ⟨hx, hy⟩,
        P.psiMap_sumElim_eq_zero_iff.mpr ⟨hstO, hstI, hx.1, hy.1, hcO, hcI⟩⟩, hsO, hsI⟩,
    fun ⟨⟨hz, hpsi⟩, hsO, hsI⟩ ↦ ?_⟩
  obtain ⟨hx, hy⟩ := P.mem_jointSet_iff_outer_inner.mp hz
  obtain ⟨hstO, hstI, -, -, hcO, hcI⟩ := P.psiMap_sumElim_eq_zero_iff.mp hpsi
  exact ⟨⟨hx, hsO, hcO, hstO⟩, ⟨hy, hsI, hcI, hstI⟩⟩

/-- Equivalence between stationarity of `(x̄, ȳ)` and existence of nonnegative-slacks critical
point multipliers `(λ_O, λ_I), (-s_O, s_I)`. -/
theorem isStationaryWith_iff_isCriticalPointWith {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.IsStationaryWith xBar yBar ↔
      ∃ lamO sO lamI sI,
        P.IsCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI) (Sum.elim (-sO) sI) ∧
          (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j) := by
  refine ⟨fun ⟨_, lamO, sO, lamI, sI, hJ⟩ ↦
      ⟨lamO, sO, lamI, sI, P.jointKKT_iff_isCriticalPointWith.mp hJ⟩,
    fun ⟨lamO, sO, lamI, sI, hC, hsO, hsI⟩ ↦ ?_⟩
  have hJ := P.jointKKT_iff_isCriticalPointWith.mpr ⟨hC, hsO, hsI⟩
  exact ⟨P.mem_innerOptSet_of_innerKKT hJ.2, lamO, sO, lamI, sI, hJ⟩

end CriticalPoints

/-! ### 2. Critical-Point Jacobian `DΨ` and Congruence to `DΦ` -/

section CriticalJacobian
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Jacobian matrix `DΨ(z, λ, σ)` of the critical-point system. -/
def dPsi (z sigma : Fin n ⊕ Fin m → ℝ) :
    Matrix ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))
      ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) ℝ :=
  Matrix.fromBlocks P.jointQ (Matrix.fromCols P.jointAᵀ 1)
    (Matrix.fromRows P.jointA (Matrix.diagonal sigma))
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal z))

/-- Non-degenerate critical point tuple `(z, λ, σ)`: `Ψ(z, λ, σ) = 0`, `z ∈ Ω`, and `DΨ` is
nonsingular. -/
def IsNonDegenerateCriticalPointWith (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (sigma : Fin n ⊕ Fin m → ℝ) : Prop :=
  P.IsCriticalPointWith z lam sigma ∧ IsUnit (P.dPsi z sigma)

/-- `z ∈ Ω` is a non-degenerate critical point of `f` on `Ω`. -/
def IsNonDegenerateCriticalPoint (z : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ lam sigma, P.IsNonDegenerateCriticalPointWith z lam sigma

/-- Block permutation equivalence between `DΨ` and `DΦ` index types. -/
def phiPsiEquiv (n m p q : ℕ) :
    ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) ≃
      ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m)) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inl (Sum.inr j)) => Sum.inr (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inr (Sum.inr i))
    | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl (Sum.inl i))
    | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl (Sum.inr j))
    | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (Sum.inr j))
  left_inv := by rintro ((i | j) | (i | j) | (i | j)) <;> rfl
  right_inv := by rintro ((i | i | i) | (j | j | j)) <;> rfl

/-- Sign pattern (`-1` on the outer slack block `s_O`, `1` elsewhere) for `DΨ = Vᵀ DΦ V`. -/
def phiPsiSign (n m p q : ℕ) :
    ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) → ℝ
  | Sum.inr (Sum.inr (Sum.inl _)) => -1
  | _ => 1

private lemma phiPsiSign_sq (n m p q : ℕ)
    (k : (Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) :
    phiPsiSign n m p q k * phiPsiSign n m p q k = 1 := by
  rcases k with (i | j) | (i | j) | (i | j) <;> norm_num [phiPsiSign]

/-- Signed permutation matrix `V` satisfying `Vᵀ DΦ V = DΨ`. -/
def phiPsiCongrMat (n m p q : ℕ) :
    Matrix ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m))
      ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) ℝ :=
  Matrix.of fun a b ↦ if a = phiPsiEquiv n m p q b then phiPsiSign n m p q b else 0

private lemma phiPsiCongrMat_eq_signedPermMat (n m p q : ℕ) :
    phiPsiCongrMat n m p q = signedPermMat (phiPsiEquiv n m p q) (phiPsiSign n m p q) := rfl

/-- Explicit congruence `DΨ(z, λ, σ) = Vᵀ DΦ(x, λ_O, s_O, y, λ_I, s_I) V` with `Vᵀ V = 1`
(`z = (x, y)`, `σ = (-s_O, s_I)`). -/
theorem dPsi_eq_congr_dPhi (xBar sO : Fin n → ℝ) (yBar sI : Fin m → ℝ) :
    (phiPsiCongrMat n m p q)ᵀ * P.dPhi xBar sO yBar sI * phiPsiCongrMat n m p q =
      P.dPsi (Sum.elim xBar yBar) (Sum.elim (-sO) sI) := by
  ext r c
  rw [phiPsiCongrMat_eq_signedPermMat, signedPermMat_transpose_mul_mul]
  rcases r with (r | r) | (r | r) | (r | r) <;> rcases c with (c | c) | (c | c) | (c | c) <;>
    simp only [phiPsiEquiv, Equiv.coe_fn_mk, phiPsiSign, P.dPhi_def, P.dPhiO_def, P.dPhiI_def,
      P.dPhiCoupling_def, dPsi, P.jointQ_def, P.jointA_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.diagonal_apply, Matrix.one_apply, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      one_mul, mul_one, neg_one_mul, mul_neg, neg_neg, neg_zero, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte]
  split_ifs <;> ring

/-- Nonsingularity equivalence between `DΦ` and `DΨ`. -/
theorem isUnit_dPhi_iff_isUnit_dPsi (xBar sO : Fin n → ℝ) (yBar sI : Fin m → ℝ) :
    IsUnit (P.dPhi xBar sO yBar sI) ↔
      IsUnit (P.dPsi (Sum.elim xBar yBar) (Sum.elim (-sO) sI)) := by
  rw [← P.dPsi_eq_congr_dPhi xBar sO yBar sI, phiPsiCongrMat_eq_signedPermMat]
  exact isUnit_iff_isUnit_signedPerm_congr (phiPsiEquiv n m p q) (phiPsiSign_sq n m p q) _

/-- Tuple-level equivalence between non-degenerate stationary tuples and non-degenerate critical
point tuples with nonnegative slacks `s_O, s_I ≥ 0`. -/
theorem isNonDegenerateStationaryTuple_iff_isNonDegenerateCriticalPointWith
    {xBar sO : Fin n → ℝ} {yBar sI : Fin m → ℝ} {lamO : Fin p → ℝ} {lamI : Fin q → ℝ} :
    P.IsNonDegenerateStationaryTuple xBar yBar lamO lamI sO sI ↔
      P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
          (Sum.elim (-sO) sI) ∧
        (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j) := by
  refine ⟨fun ⟨_, hJ, hU⟩ ↦ ?_, fun ⟨⟨hC, hU⟩, hsO, hsI⟩ ↦ ?_⟩
  · obtain ⟨hC, hsO, hsI⟩ := P.jointKKT_iff_isCriticalPointWith.mp hJ
    exact ⟨⟨hC, (P.isUnit_dPhi_iff_isUnit_dPsi _ _ _ _).mp hU⟩, hsO, hsI⟩
  · have hJ := P.jointKKT_iff_isCriticalPointWith.mpr ⟨hC, hsO, hsI⟩
    exact ⟨P.mem_innerOptSet_of_innerKKT hJ.2, hJ,
      (P.isUnit_dPhi_iff_isUnit_dPsi _ _ _ _).mpr hU⟩

/-- Equivalence between non-degenerate stationarity of `(x̄, ȳ)` and existence of
nonnegative-slacks non-degenerate critical-point multipliers. -/
theorem isNonDegenerateStationary_iff_exists_isNonDegenerateCriticalPointWith
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.IsNonDegenerateStationary xBar yBar ↔
      ∃ lamO sO lamI sI,
        P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
            (Sum.elim (-sO) sI) ∧ (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j) := by
  refine ⟨fun ⟨_, lamO, sO, lamI, sI, hT⟩ ↦ ⟨lamO, sO, lamI, sI,
      P.isNonDegenerateStationaryTuple_iff_isNonDegenerateCriticalPointWith.mp hT⟩,
    fun ⟨lamO, sO, lamI, sI, hC, hsO, hsI⟩ ↦ ?_⟩
  have hT := P.isNonDegenerateStationaryTuple_iff_isNonDegenerateCriticalPointWith.mpr
    ⟨hC, hsO, hsI⟩
  exact ⟨⟨hT.1, lamO, sO, lamI, sI, hT.2.1⟩, lamO, sO, lamI, sI, hT⟩

end CriticalJacobian

/-! ### 3. Joint LICQ, Matrix `C`, Quadratic Index, and Non-Degeneracy Characterization -/

section JointLICQ
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Active joint constraint matrix `[A; mathds{1}_z]` at `z ∈ ℝ^{n + m}`. -/
def jointConstraintMat (z : Fin n ⊕ Fin m → ℝ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromRows P.jointA (activeZMat z)

/-- Joint linear independence constraint qualification `(LICQ)` at `z`: `[Aᵀ, mathds{1}_zᵀ]`
has full column rank `(p + q) + |I_z|`. -/
def HasJointLICQ (z : Fin n ⊕ Fin m → ℝ) : Prop :=
  (Matrix.fromCols P.jointAᵀ (activeZMat z)ᵀ).rank = (p + q) + (activeZ z).card

/-- Equivalence between `HasJointLICQ` and injectivity of `[Aᵀ, mathds{1}_zᵀ].mulVec`. -/
theorem hasJointLICQ_iff_mulVec_injective {z : Fin n ⊕ Fin m → ℝ} :
    P.HasJointLICQ z ↔ Function.Injective (Matrix.fromCols P.jointAᵀ (activeZMat z)ᵀ).mulVec := by
  have hcard : Fintype.card ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)) = (p + q) + (activeZ z).card := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  rw [HasJointLICQ, ← hcard, Matrix.rank_eq_card_iff_mulVec_injective]

/-- Equivalence between `HasJointLICQ` and full row rank of `jointConstraintMat z`. -/
theorem hasJointLICQ_iff_jointConstraintMat_rank {z : Fin n ⊕ Fin m → ℝ} :
    P.HasJointLICQ z ↔
      (P.jointConstraintMat z).rank = Fintype.card ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)) := by
  rw [HasJointLICQ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe, ← Matrix.rank_transpose (P.jointConstraintMat z), jointConstraintMat,
    Matrix.transpose_fromRows]

/-- Joint tangent space `T(z, Ω) = ker [A; mathds{1}_z]`. -/
noncomputable def tangentJoint (z : Fin n ⊕ Fin m → ℝ) : Submodule ℝ (Fin n ⊕ Fin m → ℝ) :=
  LinearMap.ker (P.jointConstraintMat z).mulVecLin

/-- Membership characterization for `T(z, Ω)`. -/
theorem mem_tangentJoint_iff {z d : Fin n ⊕ Fin m → ℝ} :
    d ∈ P.tangentJoint z ↔ P.jointA *ᵥ d = 0 ∧ ∀ k ∈ activeZ z, d k = 0 := by
  simp only [tangentJoint, LinearMap.mem_ker, Matrix.mulVecLin_apply, jointConstraintMat,
    Matrix.fromRows_mulVec]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      fun k hk ↦ by simpa using congrFun h (Sum.inr ⟨k, hk⟩)⟩, fun ⟨hA, hZ⟩ ↦ ?_⟩
  ext (i | k)
  · exact congrFun hA i
  · simp [hZ k.1 k.2]

/-- Reduced joint KKT saddle-point block matrix `C`. -/
def jointReducedBlock (z : Fin n ⊕ Fin m → ℝ) :
    Matrix ((Fin n ⊕ Fin m) ⊕ ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)))
      ((Fin n ⊕ Fin m) ⊕ ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z))) ℝ :=
  Matrix.fromBlocks P.jointQ (P.jointConstraintMat z)ᵀ (P.jointConstraintMat z) 0

/-- Symmetry of the reduced joint block matrix `C`. -/
theorem jointReducedBlock_isSymm (z : Fin n ⊕ Fin m → ℝ) : (P.jointReducedBlock z).IsSymm :=
  isSymm_saddleBlock P.jointQ_isSymm _

/-- Restriction `Q|_{T(z, Ω)}` via the canonical kernel basis matrix of `[A; mathds{1}_z]`. -/
noncomputable def jointRestrictedHessian (z : Fin n ⊕ Fin m → ℝ) :
    Matrix (Fin (P.jointConstraintMat z).nullity) (Fin (P.jointConstraintMat z).nullity) ℝ :=
  (kerBasisMatrix (P.jointConstraintMat z))ᵀ * P.jointQ * kerBasisMatrix (P.jointConstraintMat z)

/-- Hermiticity (symmetry) of `jointRestrictedHessian z`. -/
theorem jointRestrictedHessian_isHermitian (z : Fin n ⊕ Fin m → ℝ) :
    (P.jointRestrictedHessian z).IsHermitian :=
  kerRestricted_isHermitian P.jointQ_isSymm (P.jointConstraintMat z)

/-- Quadratic index `(QI)` at `z`: number of negative eigenvalues of `Q|_{T(z, Ω)}`. -/
noncomputable def quadraticIndex (z : Fin n ⊕ Fin m → ℝ) : ℕ :=
  (P.jointRestrictedHessian_isHermitian z).negInertia

/-- Invariance of `quadraticIndex` under any injective basis matrix `N` spanning `T(z, Ω)`. -/
theorem quadraticIndex_eq_of_kerBasis {z : Fin n ⊕ Fin m → ℝ} {κ : Type*} [Fintype κ]
    {N : Matrix (Fin n ⊕ Fin m) κ ℝ} (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = P.tangentJoint z)
    (hM : (Nᵀ * P.jointQ * N).IsHermitian) :
    P.quadraticIndex z = hM.negInertia := by
  classical
  obtain ⟨hC1, hM1, _, hn1, _, _⟩ := inertia_fromBlocks_saddle_gen P.jointQ_isSymm
    (P.jointConstraintMat z) (kerBasisMatrix_mulVec_injective _) (range_kerBasisMatrix_mulVecLin _)
  obtain ⟨hC2, hM2, _, hn2, _, _⟩ := inertia_fromBlocks_saddle_gen P.jointQ_isSymm
    (P.jointConstraintMat z) hN_inj hN_range
  have : hC1.negInertia = hC2.negInertia := rfl
  exact (show P.quadraticIndex z = hM1.negInertia from rfl).trans
    (by rw [show hM.negInertia = hM2.negInertia from rfl]; omega)

private lemma dPsi_mulVec_elim (z sigma dz dsigma : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) :
    P.dPsi z sigma *ᵥ Sum.elim dz (Sum.elim dlam dsigma) =
      Sum.elim (P.jointQ *ᵥ dz + (P.jointAᵀ *ᵥ dlam + dsigma))
        (Sum.elim (P.jointA *ᵥ dz) (fun k ↦ sigma k * dz k + z k * dsigma k)) := by
  rw [dPsi, fromBlocks_mulVec_elim, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
    Matrix.fromRows_mulVec, fromBlocks_mulVec_elim]
  ext (k | i | k) <;> simp [Matrix.zero_mulVec, Matrix.mulVec_diagonal]

private lemma jointReducedBlock_mulVec_elim (z dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ)
    (du : ↥(activeZ z) → ℝ) :
    P.jointReducedBlock z *ᵥ Sum.elim dz (Sum.elim dlam du) =
      Sum.elim (P.jointQ *ᵥ dz + (P.jointAᵀ *ᵥ dlam + (activeZMat z)ᵀ *ᵥ du))
        (Sum.elim (P.jointA *ᵥ dz) (activeZMat z *ᵥ dz)) := by
  rw [jointReducedBlock, jointConstraintMat, fromBlocks_mulVec_elim, Matrix.transpose_fromRows,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, Matrix.zero_mulVec, add_zero]

/-- Characterization of `IsUnit (DΨ)` via `(ASCS)` and `IsUnit C`. -/
theorem isUnit_dPsi_iff_hasASCS_and_isUnit_jointReducedBlock {z sigma : Fin n ⊕ Fin m → ℝ}
    (hz : ∀ k, 0 ≤ z k) (hc : ∀ k, sigma k * z k = 0) :
    IsUnit (P.dPsi z sigma) ↔ HasASCS z sigma ∧ IsUnit (P.jointReducedBlock z) := by
  constructor
  · intro hD
    have hASC : HasASCS z sigma := fun k₀ ↦ by
      by_contra hle; have hzs : |sigma k₀| + z k₀ ≤ 0 := not_lt.mp hle
      have hz0 : z k₀ = 0 := le_antisymm (by linarith [abs_nonneg (sigma k₀)]) (hz k₀)
      have hs0 : sigma k₀ = 0 := abs_eq_zero.mp (le_antisymm (by linarith [hz k₀]) (abs_nonneg _))
      have hDT : IsUnit (P.dPsi z sigma)ᵀ := by simpa [Matrix.isUnit_iff_isUnit_det] using hD
      let e : ((Fin n ⊕ Fin m) ⊕ (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m)) → ℝ :=
        Sum.elim 0 (Sum.elim 0 (Pi.single k₀ 1))
      have he0 : (P.dPsi z sigma)ᵀ *ᵥ e = 0 := by
        ext (k | i | k)
        · by_cases hk : k = k₀ <;> simp [hk, dPsi, Matrix.fromBlocks_transpose, e,
            Matrix.transpose_fromRows, Matrix.mulVec_single, hs0]
        · simp [dPsi, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromCols]
        · by_cases hk : k = k₀ <;> simp [hk, dPsi, Matrix.fromBlocks_transpose, e,
            Matrix.transpose_fromCols, Matrix.mulVec_single, hz0]
      simpa [e] using congrFun ((isUnit_iff_forall_mulVec_eq_zero _).mp hDT e he0) (.inr (.inr k₀))
    refine ⟨hASC, ?_⟩; rw [isUnit_iff_forall_mulVec_eq_zero]; intro w hw
    let dz := w ∘ Sum.inl; let dlam := fun i ↦ w (.inr (.inl i))
    let du : ↥(activeZ z) → ℝ := fun k ↦ w (.inr (.inr k))
    rw [show w = Sum.elim dz (Sum.elim dlam du) from by ext (k | i | k) <;> rfl,
      P.jointReducedBlock_mulVec_elim] at hw
    have h1 : P.jointQ *ᵥ dz + (P.jointAᵀ *ᵥ dlam + (activeZMat z)ᵀ *ᵥ du) = 0 :=
      funext fun k ↦ congrFun hw (.inl k)
    have h2 : P.jointA *ᵥ dz = 0 := funext fun i ↦ congrFun hw (.inr (.inl i))
    have h3 : ∀ k ∈ activeZ z, dz k = 0 := fun k hk ↦ by
      simpa [activeZMat_mulVec] using congrFun hw (.inr (.inr ⟨k, hk⟩))
    have hDw : P.dPsi z sigma *ᵥ Sum.elim dz (Sum.elim dlam ((activeZMat z)ᵀ *ᵥ du)) = 0 := by
      rw [P.dPsi_mulVec_elim, h1, h2]; ext (k | i | k) <;> first
        | rfl
        | exact compl_row_zero_of_abs_active (activeZMat_transpose_mulVec z)
            (fun _ ↦ mem_activeZ_iff) hc du h3 k
    have hv := (isUnit_iff_forall_mulVec_eq_zero _).mp hD _ hDw
    ext (k | i | k) <;> [exact congrFun hv (.inl k); exact congrFun hv (.inr (.inl i));
      simpa [activeZMat_transpose_mulVec, k.2] using congrFun hv (.inr (.inr k.1))]
  · rintro ⟨hASC, hC⟩; rw [isUnit_iff_forall_mulVec_eq_zero]; intro v hv
    let dz := v ∘ Sum.inl; let dlam := fun i ↦ v (.inr (.inl i))
    let dsigma := fun k ↦ v (.inr (.inr k))
    rw [show v = Sum.elim dz (Sum.elim dlam dsigma) from by ext (k | i | k) <;> rfl,
      P.dPsi_mulVec_elim] at hv
    obtain ⟨hdz_act, hds_eq⟩ := active_vanish_of_abs_compl_row (activeZMat_transpose_mulVec z)
      (fun _ ↦ mem_activeZ_iff) hc hASC (fun k ↦ congrFun hv (.inr (.inr k)))
    have hCw : P.jointReducedBlock z *ᵥ Sum.elim dz (Sum.elim dlam (fun k ↦ dsigma k.1)) = 0 := by
      rw [P.jointReducedBlock_mulVec_elim, hds_eq]; ext (k | i | k) <;>
        [exact congrFun hv (.inl k); exact congrFun hv (.inr (.inl i)); simp [hdz_act k.1 k.2]]
    have hwz := (isUnit_iff_forall_mulVec_eq_zero _).mp hC _ hCw
    ext (k | i | k)
    · exact congrFun hwz (.inl k)
    · exact congrFun hwz (.inr (.inl i))
    · by_cases hk : k ∈ activeZ z
      · exact congrFun hwz (.inr (.inr ⟨k, hk⟩))
      · simpa [activeZMat_transpose_mulVec, hk] using congrFun hds_eq.symm k

/-- Nonsingularity of `C` is equivalent to joint LICQ and nonsingularity of `Q|_{T(z, Ω)}`. -/
theorem isUnit_jointReducedBlock_iff_hasJointLICQ_and_isUnit (z : Fin n ⊕ Fin m → ℝ) :
    IsUnit (P.jointReducedBlock z) ↔ P.HasJointLICQ z ∧ IsUnit (P.jointRestrictedHessian z) := by
  have hS := isUnit_saddleBlock_iff P.jointQ_isSymm (P.jointConstraintMat z)
    (kerBasisMatrix_mulVec_injective _) (range_kerBasisMatrix_mulVecLin _)
  change IsUnit (P.jointReducedBlock z) ↔ _ at hS
  rw [hS, ← P.hasJointLICQ_iff_jointConstraintMat_rank]; rfl

/-- Complete characterization of non-degenerate critical points via `Ψ = 0`, `(ASCS)`, joint
`(LICQ)`, and nonsingularity of `Q|_{T(z, Ω)}`. -/
theorem isNonDegenerateCriticalPointWith_iff {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {sigma : Fin n ⊕ Fin m → ℝ} :
    P.IsNonDegenerateCriticalPointWith z lam sigma ↔
      P.IsCriticalPointWith z lam sigma ∧ HasASCS z sigma ∧ P.HasJointLICQ z ∧
        IsUnit (P.jointRestrictedHessian z) := by
  rw [IsNonDegenerateCriticalPointWith]
  refine and_congr_right fun hC ↦ ?_
  have hc : ∀ k, sigma k * z k = 0 := fun k ↦ by
    simpa [psiMap] using congrFun hC.2 (.inr (.inr k))
  rw [P.isUnit_dPsi_iff_hasASCS_and_isUnit_jointReducedBlock hC.1.2 hc,
    P.isUnit_jointReducedBlock_iff_hasJointLICQ_and_isUnit z]

end JointLICQ

/-! ### 4. Congruence `C ↔ K` and Repaired `cor:ndcrit` -/

section RepairedCorollary
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma couplingBlock_eq (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.couplingBlock xBar yBar = Matrix.fromBlocks P.Q12
        (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) ↥(activeY yBar) ℝ)) 0 0 := rfl
private lemma innerConstraintMat_eq (yBar : Fin m → ℝ) :
    P.innerConstraintMat yBar = Matrix.fromRows P.BI (activeYMat yBar) := rfl
private lemma outerSignedConstraintMat_eq (xBar : Fin n → ℝ) :
    P.outerSignedConstraintMat xBar = Matrix.fromRows P.AO (-activeXMat xBar) := rfl
private lemma activeXMat_apply (xBar : Fin n → ℝ) (i : ↥(activeX xBar)) (k : Fin n) :
    activeXMat xBar i k = if (i : Fin n) = k then 1 else 0 := rfl
private lemma activeYMat_apply (yBar : Fin m → ℝ) (j : ↥(activeY yBar)) (l : Fin m) :
    activeYMat yBar j l = if (j : Fin m) = l then 1 else 0 := rfl

private noncomputable def kcEquiv (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    ((Fin n ⊕ Fin m) ⊕ ((Fin p ⊕ Fin q) ⊕ ↥(activeZ (Sum.elim xBar yBar)))) ≃
      ((Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) ⊕ (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar)))) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl (.inl i)) => .inl (.inr (.inl i))
    | .inr (.inl (.inr j)) => .inr (.inr (.inl j))
    | .inr (.inr ⟨.inl i, hi⟩) => .inl (.inr (.inr ⟨i, (activeZ_sumElim_inl xBar yBar i).mp hi⟩))
    | .inr (.inr ⟨.inr j, hj⟩) => .inr (.inr (.inr ⟨j, (activeZ_sumElim_inr xBar yBar j).mp hj⟩))
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr (.inl i)) => .inr (.inl (.inl i))
    | .inl (.inr (.inr ⟨i, hi⟩)) =>
        .inr (.inr ⟨.inl i, (activeZ_sumElim_inl xBar yBar i).mpr hi⟩)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr (.inl j)) => .inr (.inl (.inr j))
    | .inr (.inr (.inr ⟨j, hj⟩)) =>
        .inr (.inr ⟨.inr j, (activeZ_sumElim_inr xBar yBar j).mpr hj⟩)
  left_inv := by rintro ((i | j) | (i | j) | ⟨i | j, h⟩) <;> rfl
  right_inv := by rintro ((i | i | ⟨i, h⟩) | (j | j | ⟨j, h⟩)) <;> rfl

private def kcSign (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    ((Fin n ⊕ Fin m) ⊕ ((Fin p ⊕ Fin q) ⊕ ↥(activeZ (Sum.elim xBar yBar)))) → ℝ
  | .inr (.inr ⟨.inl _, _⟩) => -1
  | _ => 1

private lemma kcSign_sq (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (b : (Fin n ⊕ Fin m) ⊕ ((Fin p ⊕ Fin q) ⊕ ↥(activeZ (Sum.elim xBar yBar)))) :
    kcSign xBar yBar b * kcSign xBar yBar b = 1 := by
  rcases b with (i | j) | (i | j) | ⟨i | j, _⟩ <;> norm_num [kcSign]

private lemma jointReducedBlock_eq_congr_fullBlockMat (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    (signedPermMat (kcEquiv xBar yBar) (kcSign xBar yBar))ᵀ *
        P.fullBlockMat xBar yBar * signedPermMat (kcEquiv xBar yBar) (kcSign xBar yBar) =
      P.jointReducedBlock (Sum.elim xBar yBar) := by
  classical
  ext r c; rw [signedPermMat_transpose_mul_mul]
  rcases r with (r | r) | (r | r) | ⟨r | r, hr⟩ <;>
    rcases c with (c | c) | (c | c) | ⟨c | c, hc⟩ <;>
    simp only [kcEquiv, Equiv.coe_fn_mk, kcSign, P.fullBlockMat_def, P.outerBlockMat_def,
      P.innerBlockMat_def, P.couplingBlock_eq, P.innerConstraintMat_eq,
      P.outerSignedConstraintMat_eq, jointReducedBlock, jointConstraintMat, P.jointQ_def,
      P.jointA_def, activeZMat, activeXMat_apply, activeYMat_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.transpose_apply, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, one_mul, mul_one,
      neg_one_mul, mul_neg, neg_neg, neg_zero]

private lemma isUnit_fullBlockMat_iff_isUnit_jointReducedBlock
    (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    IsUnit (P.fullBlockMat xBar yBar) ↔ IsUnit (P.jointReducedBlock (Sum.elim xBar yBar)) := by
  classical
  rw [← P.jointReducedBlock_eq_congr_fullBlockMat xBar yBar]
  exact isUnit_iff_isUnit_signedPerm_congr (kcEquiv xBar yBar) (kcSign_sq xBar yBar) _

private lemma signature_jointReducedBlock_eq_signature_fullBlockMat
    (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    (P.jointReducedBlock (Sum.elim xBar yBar)).signature =
      (P.fullBlockMat xBar yBar).signature := by
  classical
  rw [← P.jointReducedBlock_eq_congr_fullBlockMat xBar yBar]
  exact signature_signedPerm_congr (kcEquiv xBar yBar) (kcSign_sq xBar yBar) _

/-- Exact characterization of `IsNonDegenerateCriticalPointWith` at an inner non-degenerate pair
`(x̄, ȳ)` without assuming `s_O ≥ 0`: `(ASCS)` produces `HasOuterStrictCompl x̄ (fun i ↦ |s_O i|)`
(`cor:ndcrit` without sign constraints). -/
theorem isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate
    {xBar sO : Fin n → ℝ} {yBar sI : Fin m → ℝ} {lamO : Fin p → ℝ} {lamI : Fin q → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI) :
    P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
        (Sum.elim (-sO) sI) ↔
      P.IsCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI) (Sum.elim (-sO) sI) ∧
        P.IsOuterNonDegenerate xBar yBar (fun i ↦ |sO i|) := by
  have hK22 := P.isUnit_innerBlockMat_of_hasILICQ_of_hasISOSC hInn.2.1 hInn.2.2.2
  rw [IsNonDegenerateCriticalPointWith]
  refine and_congr_right fun hC ↦ ?_
  have hc : ∀ k, Sum.elim (-sO) sI k * Sum.elim xBar yBar k = 0 := fun k ↦ by
    simpa [psiMap] using congrFun hC.2 (.inr (.inr k))
  have hASCS_iff : HasASCS (Sum.elim xBar yBar) (Sum.elim (-sO) sI) ↔
      HasOuterStrictCompl xBar (fun i ↦ |sO i|) := by
    simp only [hasASCS_iff, hasOuterStrictCompl_iff]
    refine ⟨fun h i ↦ by simpa using h (.inl i), fun h ↦ ?_⟩
    rintro (i | j) <;> [simpa using h i;
      · rw [Sum.elim_inr, Sum.elim_inr, abs_of_nonneg (hInn.1.2.1 j)]; exact hInn.2.2.1 j]
  rw [P.isUnit_dPsi_iff_hasASCS_and_isUnit_jointReducedBlock hC.1.2 hc,
    ← P.isUnit_fullBlockMat_iff_isUnit_jointReducedBlock xBar yBar,
    P.isUnit_fullBlockMat_iff_hasOLICQ_and_hasOSORC hK22, P.isOuterNonDegenerate_iff, hASCS_iff]
  tauto

/-- **Repaired Corollary 2.20 (`cor:ndcrit`)**: when `ȳ ∈ S(x̄)` is inner non-degenerate,
`(x̄, ȳ)` is a non-degenerate critical point with multipliers `(λ_O, λ_I)` and `(-s_O, s_I)`
satisfying `s_O, s_I ≥ 0` if and only if `(x̄, ȳ)` is a critical point with `s_O, s_I ≥ 0` and
`x̄` is outer non-degenerate. -/
theorem isNonDegenerateCriticalPointWith_nonneg_iff_isOuterNonDegenerate
    {xBar sO : Fin n → ℝ} {yBar sI : Fin m → ℝ} {lamO : Fin p → ℝ} {lamI : Fin q → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI) :
    (P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
        (Sum.elim (-sO) sI) ∧ (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j)) ↔
      P.IsCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI) (Sum.elim (-sO) sI) ∧
        (∀ i, 0 ≤ sO i) ∧ (∀ j, 0 ≤ sI j) ∧ P.IsOuterNonDegenerate xBar yBar sO := by
  rw [P.isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate hInn]
  exact ⟨fun ⟨⟨hC, hOND⟩, hsO, hsI⟩ ↦ ⟨hC, hsO, hsI, (funext fun i ↦ abs_of_nonneg (hsO i)) ▸ hOND⟩,
    fun ⟨hC, hsO, hsI, hOND⟩ ↦ ⟨⟨hC, (funext fun i ↦ (abs_of_nonneg (hsO i)).symm) ▸ hOND⟩,
      hsO, hsI⟩⟩

end RepairedCorollary

/-! ### 5. Local Optimality Characterization via Linear and Quadratic Indices (`MinMax.tex:923`) -/

section LocalOptimality
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma two_dotProduct_add_mul_sq_nonneg {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 < μ)
    (a c : ι → ℝ) : -(μ * (c ⬝ᵥ c) + (1 / μ) * (a ⬝ᵥ a)) ≤ 2 * (a ⬝ᵥ c) := by
  have hsum : 0 ≤ ∑ i : ι, (μ * c i + a i) ^ 2 / μ :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) hμ.le
  have heq : ∑ i : ι, (μ * c i + a i) ^ 2 / μ =
      μ * (c ⬝ᵥ c) + 2 * (a ⬝ᵥ c) + (1 / μ) * (a ⬝ᵥ a) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hμ.ne']; ring
  linarith

private lemma exists_rightInv_of_rank_eq_card {τ ι : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype ι] (B : Matrix τ ι ℝ) (hB : B.rank = Fintype.card τ) :
    ∃ R : Matrix ι τ ℝ, B * R = 1 := by
  have hBT_rk : Bᵀ.rank = Fintype.card τ := by rwa [Matrix.rank_transpose]
  rw [Matrix.rank_eq_card_iff_mulVec_injective] at hBT_rk
  let G : Matrix τ τ ℝ := B * Bᵀ
  have hG_herm : G.IsHermitian :=
    (isSymm_iff_isHermitian G).mp (by simp [G, Matrix.IsSymm, Matrix.transpose_mul])
  have hG_pos : G.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hG_herm fun u hu ↦ by
    have hBTu : Bᵀ *ᵥ u ≠ 0 := fun h0 ↦ hu (hBT_rk (h0.trans (Matrix.mulVec_zero Bᵀ).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hBTu
    have hsq : 0 < (Bᵀ *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ u) := (mul_self_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
    simpa [G, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] using hsq
  refine ⟨Bᵀ * G⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit)

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (E : Matrix ι ι ℝ) (v : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ (∑ i : ι, ∑ j : ι, |E i j|) * C ^ 2 := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hrow : |(E *ᵥ v) i| ≤ (∑ j : ι, |E i j|) * C := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
  calc |v i * (E *ᵥ v) i| = |v i| * |(E *ᵥ v) i| := abs_mul _ _
    _ ≤ C * ((∑ j : ι, |E i j|) * C) := mul_le_mul (hv i) hrow (abs_nonneg _) hC
    _ = (∑ j : ι, |E i j|) * C ^ 2 := by ring

private lemma isLocalMinOn_qp_iff_of_nonDegenerate {n m p q : ℕ}
    (Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (hQ : Q.IsSymm)
    (c : Fin n ⊕ Fin m → ℝ) (A : Matrix (Fin p ⊕ Fin q) (Fin n ⊕ Fin m) ℝ)
    (b : Fin p ⊕ Fin q → ℝ) {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ}
    {sigma : Fin n ⊕ Fin m → ℝ}
    (hz : z ∈ {z' | A *ᵥ z' = b ∧ ∀ k, 0 ≤ z' k})
    (hstat : Q *ᵥ z + c + Aᵀ *ᵥ lam + sigma = 0) (hcomp : ∀ k, sigma k * z k = 0)
    (hASCS : HasASCS z sigma)
    (hLICQ : (Matrix.fromRows A (activeZMat z)).rank =
      Fintype.card ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)))
    (hM_unit : IsUnit ((kerBasisMatrix (Matrix.fromRows A (activeZMat z)))ᵀ * Q *
      kerBasisMatrix (Matrix.fromRows A (activeZMat z)))) :
    IsLocalMinOn (Optimization.qpObj Q c) {z' | A *ᵥ z' = b ∧ ∀ k, 0 ≤ z' k} z ↔
      linearIndexPos z sigma = 0 ∧
        (kerRestricted_isHermitian hQ (Matrix.fromRows A (activeZMat z))).negInertia = 0 := by
  classical
  let S : Set (Fin n ⊕ Fin m → ℝ) := {z' | A *ᵥ z' = b ∧ ∀ k, 0 ≤ z' k}
  let B : Matrix ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromRows A (activeZMat z)
  let N := kerBasisMatrix B; let M := Nᵀ * Q * N
  have hM_herm : M.IsHermitian := kerRestricted_isHermitian hQ B
  have hdiff_id : ∀ z' : Fin n ⊕ Fin m → ℝ, A *ᵥ z' = b →
      Optimization.qpObj Q c z' - Optimization.qpObj Q c z =
        ∑ k ∈ activeZ z, (-sigma k) * z' k + (1 / 2 : ℝ) * ((z' - z) ⬝ᵥ (Q *ᵥ (z' - z))) := by
    intro z' hz'; rw [Optimization.qpObj_sub_eq hQ c z z']
    have hcq : c + Q *ᵥ z = -(Aᵀ *ᵥ lam) - sigma := by
      ext k; have hk := congrFun hstat k; simp only [Pi.add_apply, Pi.zero_apply] at hk
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; linarith
    have hAlam : (Aᵀ *ᵥ lam) ⬝ᵥ (z' - z) = 0 := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, hz', hz.1,
        sub_self, dotProduct_zero]
    have hsub : (-sigma) ⬝ᵥ (z' - z) = ∑ k ∈ activeZ z, (-sigma k) * z' k := by
      have hsz : sigma ⬝ᵥ z = 0 := Finset.sum_eq_zero fun k _ ↦ hcomp k
      rw [neg_dotProduct, dotProduct_sub, hsz, sub_zero, dotProduct, ← Finset.sum_neg_distrib,
        show ∑ k : Fin n ⊕ Fin m, -(sigma k * z' k) = ∑ k, (-sigma k) * z' k from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp [(mul_eq_zero.mp (hcomp k)).resolve_right (mt mem_activeZ_iff.mpr hk)]).symm
    rw [hcq, sub_dotProduct, neg_dotProduct, hAlam, neg_zero, zero_sub, ← neg_dotProduct, hsub]
  obtain ⟨R, hBR⟩ := exists_rightInv_of_rank_eq_card B hLICQ
  constructor
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨ε, hε, hball⟩ := hmin
    have hsmul_mem : ∀ d : Fin n ⊕ Fin m → ℝ, A *ᵥ d = 0 → (∀ k ∈ activeZ z, 0 ≤ d k) →
        ∃ tmax : ℝ, 0 < tmax ∧ ∀ t : ℝ, 0 < t → t ≤ tmax →
          z + t • d ∈ S ∧ dist (z + t • d) z < ε := by
      intro d hAd hd_act
      let gap : Fin n ⊕ Fin m → ℝ := fun k ↦ if k ∈ activeZ z then 1 else z k / (‖d‖ + 1)
      let tmax := (insert (ε / (2 * (‖d‖ + 1))) (Finset.univ.image gap)).min'
        (Finset.insert_nonempty _ _)
      have htmax_pos : 0 < tmax := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy; · positivity
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; dsimp [gap]; split_ifs with hk
        · exact one_pos
        · have hzk : 0 < z k := lt_of_le_of_ne (hz.2 k) (Ne.symm (mt mem_activeZ_iff.mpr hk))
          positivity
      refine ⟨tmax, htmax_pos, fun t ht0 htle ↦ ⟨⟨?_, fun k ↦ ?_⟩, ?_⟩⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, smul_zero, add_zero, hz.1]
      · by_cases hk : k ∈ activeZ z
        · simp [mem_activeZ_iff.mp hk, mul_nonneg ht0.le (hd_act k hk)]
        · have htk : t ≤ z k / (‖d‖ + 1) := by
            have hgap : gap k = z k / (‖d‖ + 1) := by dsimp [gap]; split_ifs; rfl
            exact hgap ▸ htle.trans (Finset.min'_le _ _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ k))))
          have hnd : -d k ≤ ‖d‖ + 1 := by
            linarith [neg_le_abs (d k), Real.norm_eq_abs (d k) ▸ norm_le_pi_norm d k]
          have hneg : t * (-d k) ≤ z k := (mul_le_mul_of_nonneg_left hnd ht0.le).trans
            ((mul_le_mul_of_nonneg_right htk (by positivity)).trans_eq
              (div_mul_cancel₀ _ (by positivity)))
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · have hle_eps : tmax ≤ ε / (2 * (‖d‖ + 1)) :=
          Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have h1 : t * ‖d‖ ≤ (ε / (2 * (‖d‖ + 1))) * (‖d‖ + 1) :=
          mul_le_mul (htle.trans hle_eps) (by linarith) (norm_nonneg _) (by positivity)
        have h2 : (ε / (2 * (‖d‖ + 1))) * (‖d‖ + 1) = ε / 2 := by
          field_simp [show (‖d‖ + 1) ≠ 0 by positivity]
        linarith [half_lt_self hε]
    have hLI : linearIndexPos z sigma = 0 := by
      rw [linearIndexPos_eq_zero_iff]; intro k₀ hk₀; by_contra hgt; push Not at hgt
      let d : Fin n ⊕ Fin m → ℝ := R *ᵥ Pi.single (.inr ⟨k₀, hk₀⟩) 1
      have hBd : B *ᵥ d = Pi.single (.inr ⟨k₀, hk₀⟩) 1 := by
        dsimp [d]; rw [Matrix.mulVec_mulVec, hBR, Matrix.one_mulVec]
      have hAd : A *ᵥ d = 0 := funext fun i ↦ by
        simpa [B, Matrix.fromRows_mulVec] using congrFun hBd (.inl i)
      have hd_act : ∀ k (hk : k ∈ activeZ z), d k = if k = k₀ then 1 else 0 := fun k hk ↦ by
        simpa [B, Matrix.fromRows_mulVec, Sum.elim_inr, activeZMat_mulVec, Pi.single_apply,
          Sum.inr.injEq, Subtype.mk.injEq] using congrFun hBd (.inr ⟨k, hk⟩)
      obtain ⟨tmax, htmax_pos, htmax⟩ :=
        hsmul_mem d hAd (fun k hk ↦ by rw [hd_act k hk]; split_ifs <;> norm_num)
      let qd : ℝ := d ⬝ᵥ (Q *ᵥ d); let t : ℝ := min tmax (sigma k₀ / (|qd| + 1))
      have ht_pos : 0 < t := lt_min htmax_pos (by positivity)
      obtain ⟨hzt, hdist⟩ := htmax t ht_pos (min_le_left _ _)
      have hle := hball hdist hzt; have hobj := hdiff_id (z + t • d) hzt.1
      have hsum : ∑ k ∈ activeZ z, (-sigma k) * (z + t • d) k = (-sigma k₀) * t :=
        (Finset.sum_eq_single k₀ (fun k hk hne ↦ by simp [mem_activeZ_iff.mp hk, hd_act k hk, hne])
          fun h ↦ (h hk₀).elim).trans (by simp [mem_activeZ_iff.mp hk₀, hd_act k₀ hk₀])
      have hquad : (z + t • d - z) ⬝ᵥ (Q *ᵥ (z + t • d - z)) = t ^ 2 * qd := by
        rw [add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; dsimp [qd]; ring
      rw [hsum, hquad] at hobj
      have hqt : t * qd ≤ sigma k₀ := ((mul_le_mul_of_nonneg_left
        ((le_abs_self qd).trans (by linarith)) ht_pos.le).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))).trans_eq
        (div_mul_cancel₀ _ (by positivity))
      have hqt2 : t ^ 2 * qd ≤ sigma k₀ * t := by nlinarith
      linarith [mul_pos hgt ht_pos]
    have hQI : hM_herm.negInertia = 0 := by
      rw [negInertia_eq_zero_iff_posSemidef]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun c ↦ ?_
      let d := N *ᵥ c
      have hd_ker : B *ᵥ d = 0 := show d ∈ LinearMap.ker B.mulVecLin from
        (range_kerBasisMatrix_mulVecLin B) ▸ ⟨c, rfl⟩
      have hAd : A *ᵥ d = 0 := funext fun i ↦ by
        simpa [B, Matrix.fromRows_mulVec] using congrFun hd_ker (.inl i)
      have hd_act : ∀ k ∈ activeZ z, d k = 0 := fun k hk ↦ by
        simpa [B, Matrix.fromRows_mulVec, activeZMat_mulVec] using congrFun hd_ker (.inr ⟨k, hk⟩)
      obtain ⟨tmax, htmax_pos, htmax⟩ := hsmul_mem d hAd (fun k hk ↦ (hd_act k hk).ge)
      obtain ⟨hzt, hdist⟩ := htmax tmax htmax_pos le_rfl
      have hle := hball hdist hzt; have hobj := hdiff_id (z + tmax • d) hzt.1
      have hsum : ∑ k ∈ activeZ z, (-sigma k) * (z + tmax • d) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [mem_activeZ_iff.mp hk, hd_act k hk]
      have hquad : (z + tmax • d - z) ⬝ᵥ (Q *ᵥ (z + tmax • d - z)) =
          tmax ^ 2 * (star c ⬝ᵥ (M *ᵥ c)) := by
        rw [add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, star_trivial]; dsimp [M, d]; rw [dotProduct_transpose_mul_mulVec]; ring
      rw [hsum, hquad, zero_add] at hobj
      exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < (1 / 2 : ℝ) * tmax ^ 2)
    exact ⟨hLI, hQI⟩
  · rintro ⟨hLI, hQI⟩
    rw [linearIndexPos_eq_zero_iff] at hLI
    have hM_pos : M.PosDef := posDef_of_isHermitian_negInertia_zero_of_isUnit hM_herm hQI hM_unit
    obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hM_pos
    let mLin : ℝ := (insert 1 ((activeZ z).image fun k ↦ -sigma k)).min'
      (Finset.insert_nonempty _ _)
    have hmLin_pos : 0 < mLin := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy; · exact one_pos
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have hne : sigma k ≠ 0 := fun h0 ↦ by simpa [h0, mem_activeZ_iff.mp hk] using hASCS k
      linarith [lt_of_le_of_ne (hLI k hk) hne]
    have hmLin_le : ∀ k ∈ activeZ z, mLin ≤ -sigma k := fun k hk ↦
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
    let CR : ℝ := ∑ i : Fin n ⊕ Fin m, ∑ k : ↥(activeZ z), |R i (.inr k)|
    let T : Matrix (Fin B.nullity) (Fin n ⊕ Fin m) ℝ := Nᵀ * Q
    let E : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := (1 / μ) • (Tᵀ * T) - Q
    let CE : ℝ := ∑ i : Fin n ⊕ Fin m, ∑ j : Fin n ⊕ Fin m, |E i j|
    let K : ℝ := max ((1 / 2 : ℝ) * CE * CR ^ 2) 1
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    let r : ℝ := mLin / (((activeZ z).card : ℝ) + 1) / K
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, by positivity, fun {z'} hdist hz' ↦ ?_⟩
    have hobj := hdiff_id z' hz'.1
    let s : ℝ := ∑ k ∈ activeZ z, z' k
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hz'.2 k
    have hs_le : s ≤ ((activeZ z).card : ℝ) * r := by
      refine (Finset.sum_le_sum (g := fun _ ↦ r) fun k hk ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hnk : |z' k - z k| ≤ ‖z' - z‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (z' - z) k
      rw [mem_activeZ_iff.mp hk, sub_zero, abs_of_nonneg (hz'.2 k)] at hnk
      exact (hnk.trans_lt (dist_eq_norm z' z ▸ hdist)).le
    let w : ((Fin p ⊕ Fin q) ⊕ ↥(activeZ z)) → ℝ := B *ᵥ (z' - z)
    have hw_eq : w = Sum.elim (0 : Fin p ⊕ Fin q → ℝ) (fun k : ↥(activeZ z) ↦ z' k.1) := by
      ext (i | k)
      · change (A *ᵥ (z' - z)) i = 0; rw [Matrix.mulVec_sub, hz'.1, hz.1, sub_self]; rfl
      · change (activeZMat z *ᵥ (z' - z)) k = z' k.1
        rw [activeZMat_mulVec, Pi.sub_apply, mem_activeZ_iff.mp k.2, sub_zero]
    let v : Fin n ⊕ Fin m → ℝ := R *ᵥ w; let u : Fin n ⊕ Fin m → ℝ := (z' - z) - v
    have hu_ker : u ∈ LinearMap.ker B.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
      dsimp [v, w]; rw [Matrix.mulVec_mulVec, hBR, Matrix.one_mulVec, sub_self]
    obtain ⟨c, hc_eq⟩ : u ∈ LinearMap.range N.mulVecLin :=
      (range_kerBasisMatrix_mulVecLin B).symm ▸ hu_ker
    rw [Matrix.mulVecLin_apply] at hc_eq
    have hv_bound : ∀ i : Fin n ⊕ Fin m, |v i| ≤ CR * s := fun i ↦ by
      have hvi : v i = ∑ k : ↥(activeZ z), R i (.inr k) * z' k.1 := by
        dsimp [v]; rw [hw_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp
      have hle_sum : |v i| ≤ (∑ k : ↥(activeZ z), |R i (.inr k)|) * s := by
        rw [Finset.sum_mul, hvi]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hz'.2 k.1)]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := z') (fun k' _ ↦ hz'.2 k') k.2) (abs_nonneg _))
      exact hle_sum.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i' ↦ ∑ k : ↥(activeZ z), |R i' (.inr k)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hs_nn)
    let a : Fin B.nullity → ℝ := T *ᵥ v
    have hquad_exp : (z' - z) ⬝ᵥ (Q *ᵥ (z' - z)) =
        u ⬝ᵥ (Q *ᵥ u) + 2 * (a ⬝ᵥ c) + v ⬝ᵥ (Q *ᵥ v) := by
      have hcomm : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
      have ha_eq : a ⬝ᵥ c = v ⬝ᵥ (Q *ᵥ u) := by
        dsimp [a, T]; rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, hc_eq, hcomm]
      rw [show z' - z = u + v by dsimp [u]; abel, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
        dotProduct_add, hcomm, ha_eq]; ring
    have hquad_lb : -K * s ^ 2 ≤ (1 / 2 : ℝ) * ((z' - z) ⬝ᵥ (Q *ᵥ (z' - z))) := by
      have h1 : μ * (c ⬝ᵥ c) ≤ u ⬝ᵥ (Q *ᵥ u) := by
        rw [← hc_eq, ← dotProduct_transpose_mul_mulVec]; exact hray c
      have h2 := two_dotProduct_add_mul_sq_nonneg hμ a c
      have hE_eq : (1 / μ) * (a ⬝ᵥ a) - v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (E *ᵥ v) := by
        have haa : v ⬝ᵥ ((Tᵀ * T) *ᵥ v) = a ⬝ᵥ a := by
          dsimp [a]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        dsimp [E]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, haa]
      have hCR_nn : 0 ≤ CR := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hE_le : v ⬝ᵥ (E *ᵥ v) ≤ CE * CR ^ 2 * s ^ 2 := (le_abs_self _).trans
        ((abs_dotProduct_mulVec_le E v (mul_nonneg hCR_nn hs_nn) hv_bound).trans_eq (by ring))
      have hK_mul : (1 / 2 : ℝ) * (CE * CR ^ 2 * s ^ 2) ≤ K * s ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)).trans_eq' (by ring)
      linarith [hquad_exp]
    have hlin_lb : mLin * s ≤ ∑ k ∈ activeZ z, (-sigma k) * z' k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hmLin_le k hk) (hz'.2 k)
    have hKs_le : K * s ≤ mLin := by
      have h1 : K * s ≤ mLin * (((activeZ z).card : ℝ) / (((activeZ z).card : ℝ) + 1)) := by
        have h2 := mul_le_mul_of_nonneg_left hs_le hK_pos.le
        dsimp [r] at h2; field_simp [hK_pos.ne'] at h2 ⊢; linarith
      have h3 : (((activeZ z).card : ℝ) / (((activeZ z).card : ℝ) + 1)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      nlinarith
    have hcomb : 0 ≤ mLin * s - K * s ^ 2 := by nlinarith
    linarith

/-- Characterization of local minimal points among non-degenerate critical points via
`LI = 0` and `QI = 0` (`MinMax.tex:923`). -/
theorem localMin_iff_linearIndexPos_zero_and_quadraticIndex_zero
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {sigma : Fin n ⊕ Fin m → ℝ}
    (hz : P.IsNonDegenerateCriticalPointWith z lam sigma) :
    IsLocalMinOn P.jointObj P.jointSet z ↔
      linearIndexPos z sigma = 0 ∧ P.quadraticIndex z = 0 := by
  obtain ⟨hC, hASC, hL, hH⟩ := P.isNonDegenerateCriticalPointWith_iff.mp hz
  have hf_eq : P.jointObj = Optimization.qpObj P.jointQ P.jointC := funext P.jointObj_eq_qpObj
  have hstat : P.jointQ *ᵥ z + P.jointC + P.jointAᵀ *ᵥ lam + sigma = 0 := by
    ext k; exact congrFun hC.2 (.inl k)
  have hcomp : ∀ k, sigma k * z k = 0 := fun k ↦ by
    simpa [psiMap] using congrFun hC.2 (.inr (.inr k))
  rw [hf_eq, show P.jointSet = {z' | P.jointA *ᵥ z' = P.jointB ∧ ∀ k, 0 ≤ z' k} from rfl]
  exact isLocalMinOn_qp_iff_of_nonDegenerate P.jointQ P.jointQ_isSymm P.jointC P.jointA P.jointB
    hC.1 hstat hcomp hASC (P.hasJointLICQ_iff_jointConstraintMat_rank.mp hL) hH

/-- Characterization of local maximal points among non-degenerate critical points via
`LI = |I_z|` and `QI = (n + m) - (p + q + |I_z|)` (`MinMax.tex:923`). -/
theorem localMax_iff_linearIndexPos_eq_card_and_quadraticIndex_max
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {sigma : Fin n ⊕ Fin m → ℝ}
    (hz : P.IsNonDegenerateCriticalPointWith z lam sigma) :
    IsLocalMaxOn P.jointObj P.jointSet z ↔
      linearIndexPos z sigma = (activeZ z).card ∧
        P.quadraticIndex z = (n + m) - (p + q + (activeZ z).card) := by
  obtain ⟨hC, hASC, hL, hH⟩ := P.isNonDegenerateCriticalPointWith_iff.mp hz
  have hmax_min : IsLocalMaxOn P.jointObj P.jointSet z ↔
      IsLocalMinOn (Optimization.qpObj (-P.jointQ) (-P.jointC))
        {z' | P.jointA *ᵥ z' = P.jointB ∧ ∀ k, 0 ≤ z' k} z := by
    have hneg_eq : -P.jointObj = Optimization.qpObj (-P.jointQ) (-P.jointC) := by
      ext z'; rw [Pi.neg_apply, P.jointObj_eq_qpObj, Optimization.qpObj_def, Optimization.qpObj_def,
        Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]; ring
    rw [← hneg_eq, show P.jointSet = {z' | P.jointA *ᵥ z' = P.jointB ∧ ∀ k, 0 ≤ z' k} from rfl]
    simp only [IsLocalMaxOn, IsLocalMinOn, IsMaxFilter, IsMinFilter, Pi.neg_apply, neg_le_neg_iff]
  have hstat : (-P.jointQ) *ᵥ z + (-P.jointC) + P.jointAᵀ *ᵥ (-lam) + (-sigma) = 0 := by
    ext k; have hk := congrFun hC.2 (.inl k)
    simp only [psiMap, Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at hk
    simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    linarith
  have hcomp : ∀ k, (-sigma k) * z k = 0 := fun k ↦ by
    simpa [psiMap] using congrFun hC.2 (.inr (.inr k))
  have hNegM_eq : (kerBasisMatrix (P.jointConstraintMat z))ᵀ * (-P.jointQ) *
      kerBasisMatrix (P.jointConstraintMat z) = -P.jointRestrictedHessian z := by
    simp [jointRestrictedHessian]
  rw [hmax_min, isLocalMinOn_qp_iff_of_nonDegenerate (-P.jointQ) P.jointQ_isSymm.neg
    (-P.jointC) P.jointA P.jointB hC.1 hstat hcomp
    (fun k ↦ by simpa [HasASCS, Pi.neg_apply, abs_neg] using hASC k)
    (P.hasJointLICQ_iff_jointConstraintMat_rank.mp hL) (hNegM_eq ▸ hH.neg)]
  refine and_congr ?_ ?_
  · rw [linearIndexPos_eq_zero_iff, linearIndexPos_eq_card_iff]
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ by simp; linarith [h k hk]⟩
    have hne : sigma k ≠ 0 := fun h0 ↦ by simpa [h0, mem_activeZ_iff.mp hk] using hASC k
    exact lt_of_le_of_ne (by simpa using h k hk) hne.symm
  · have hM_herm := P.jointRestrictedHessian_isHermitian z
    have hNeg_eq : (kerRestricted_isHermitian P.jointQ_isSymm.neg
        (Matrix.fromRows P.jointA (activeZMat z))).negInertia = hM_herm.posInertia :=
      (negInertia_congr_eq _ hM_herm.neg hNegM_eq).trans hM_herm.negInertia_neg
    have hNullM := (P.jointRestrictedHessian z).nullity_eq_zero_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp hH).ne_zero
    have hSumM := hM_herm.posInertia_add_negInertia_add_nullity
    have hRkB := (P.hasJointLICQ_iff_jointConstraintMat_rank.mp hL) ▸
      (P.jointConstraintMat z).rank_add_nullity
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hRkB hSumM
    rw [hNullM, add_zero] at hSumM
    have hQuad : P.quadraticIndex z = hM_herm.negInertia := rfl
    rw [hNeg_eq, hQuad]; constructor <;> intro h <;> omega

end LocalOptimality

/-! ### 6. Saddle-Point Index Formula (`the:ndsaddle`) & Sufficiency (`cor:ndstat2`) -/

section SaddleIndexTheorem
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma tangentO_eq (xBar : Fin n → ℝ) :
    P.tangentO xBar = LinearMap.ker (P.outerConstraintMat xBar).mulVecLin := rfl

/-- Restriction `Q_11'|_{T(x̄, X)}` via the canonical kernel basis matrix of `[A_O; 1_{x̄}]`. -/
noncomputable def outerRestrictedHessian (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    Matrix (Fin (P.outerConstraintMat xBar).nullity)
      (Fin (P.outerConstraintMat xBar).nullity) ℝ :=
  (kerBasisMatrix (P.outerConstraintMat xBar))ᵀ * P.reducedHessian yBar *
    kerBasisMatrix (P.outerConstraintMat xBar)

/-- Hermiticity (symmetry) of `outerRestrictedHessian xBar yBar`. -/
theorem outerRestrictedHessian_isHermitian (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    (P.outerRestrictedHessian xBar yBar).IsHermitian :=
  kerRestricted_isHermitian (P.reducedHessian_isSymm yBar) (P.outerConstraintMat xBar)

/-- Number `ϱ` of negative eigenvalues of `Q_11'|_{T(x̄, X)}`. -/
noncomputable def outerNegInertia (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : ℕ :=
  (P.outerRestrictedHessian_isHermitian xBar yBar).negInertia

/-- Invariance of `outerNegInertia` under any injective basis matrix `N` spanning `T(x̄, X)`. -/
theorem outerNegInertia_eq_of_kerBasis {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {κ : Type*} [Fintype κ] {N : Matrix (Fin n) κ ℝ}
    (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = P.tangentO xBar)
    (hM : (Nᵀ * P.reducedHessian yBar * N).IsHermitian) :
    P.outerNegInertia xBar yBar = hM.negInertia := by
  classical
  obtain ⟨hC1, hM1, _, hn1, _, _⟩ := inertia_fromBlocks_saddle_gen (P.reducedHessian_isSymm yBar)
    (P.outerConstraintMat xBar) (kerBasisMatrix_mulVec_injective _)
    (range_kerBasisMatrix_mulVecLin _)
  obtain ⟨hC2, hM2, _, hn2, _, _⟩ := inertia_fromBlocks_saddle_gen (P.reducedHessian_isSymm yBar)
    (P.outerConstraintMat xBar) hN_inj (hN_range.trans (P.tangentO_eq xBar))
  have : hC1.negInertia = hC2.negInertia := rfl
  exact (show P.outerNegInertia xBar yBar = hM1.negInertia from rfl).trans
    (by rw [show hM.negInertia = hM2.negInertia from rfl]; omega)

/-- Under `(OSOSC)`, `Q_11'|_{T(x̄, X)}` is positive definite, so `outerNegInertia = 0`. -/
theorem outerNegInertia_eq_zero_of_hasOSOSC {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    (hOSOSC : P.HasOSOSC xBar yBar) : P.outerNegInertia xBar yBar = 0 := by
  rw [outerNegInertia, negInertia_eq_zero_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (P.outerRestrictedHessian_isHermitian xBar yBar) fun c ↦ ?_
  let N := kerBasisMatrix (P.outerConstraintMat xBar)
  by_cases hc : c = 0
  · subst hc; simp
  · have hmem : N *ᵥ c ∈ P.tangentO xBar := by
      rw [P.tangentO_eq, ← range_kerBasisMatrix_mulVecLin (P.outerConstraintMat xBar)]
      exact ⟨c, rfl⟩
    have hne : N *ᵥ c ≠ 0 := fun h ↦ hc
      (kerBasisMatrix_mulVec_injective (P.outerConstraintMat xBar)
        (h.trans (Matrix.mulVec_zero N).symm))
    rw [star_trivial]
    change 0 ≤ c ⬝ᵥ ((Nᵀ * P.reducedHessian yBar * N) *ᵥ c)
    rw [dotProduct_transpose_mul_mulVec]
    exact ((P.hasOSOSC_iff.mp hOSOSC) (N *ᵥ c) hmem hne).le

/-- **Theorem 2.24**: at an inner non-degenerate point `ȳ ∈ S(x̄)` and an
outer non-degenerate stationary point `x̄` with `ϱ = outerNegInertia x̄ ȳ` negative eigenvalues of
`Q_11'|_{T(x̄, X)}`, `z̄ = (x̄, ȳ)` is a non-degenerate critical point with `LI = |I_{ȳ}|` and
`QI = m - q - |I_{ȳ}| + ϱ`. -/
theorem nd_saddle_index_formula {xBar sO : Fin n → ℝ} {yBar sI : Fin m → ℝ}
    {lamO : Fin p → ℝ} {lamI : Fin q → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hOut : P.OuterKKT xBar yBar lamO sO lamI)
    (hOND : P.IsOuterNonDegenerate xBar yBar sO) :
    P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
        (Sum.elim (-sO) sI) ∧
      linearIndexPos (Sum.elim xBar yBar) (Sum.elim (-sO) sI) = (activeY yBar).card ∧
      P.quadraticIndex (Sum.elim xBar yBar) =
        m - q - (activeY yBar).card + P.outerNegInertia xBar yBar := by
  classical
  let z := Sum.elim xBar yBar; let lam := Sum.elim lamO lamI; let sigma := Sum.elim (-sO) sI
  have hNDCrit : P.IsNonDegenerateCriticalPointWith z lam sigma :=
    (P.isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate hInn).mpr
      ⟨(P.jointKKT_iff_isCriticalPointWith.mp ⟨hOut, hInn.1⟩).1,
        (funext fun i ↦ (abs_of_nonneg (hOut.2.1 i)).symm) ▸ hOND⟩
  have hLI := card_activeZ_pos_sigma_eq_activeY hOND.2.1 hInn.2.2.1
  obtain ⟨_, _, hJointLICQ, hJointUnit⟩ := P.isNonDegenerateCriticalPointWith_iff.mp hNDCrit
  have hSigCK := P.signature_jointReducedBlock_eq_signature_fullBlockMat xBar yBar
  have hK22_unit := P.isUnit_innerBlockMat_of_hasILICQ_of_hasISOSC hInn.2.1 hInn.2.2.2
  have hSigK : (P.fullBlockMat xBar yBar).signature = (P.innerBlockMat yBar).signature +
      (Matrix.fromBlocks (P.reducedHessian yBar) (P.outerSignedConstraintMat xBar)ᵀ
        (P.outerSignedConstraintMat xBar) 0).signature := by
    rw [P.fullBlockMat_def, Matrix.signature_fromBlocks_of_isUnit₂₂ (P.outerBlockMat xBar)
      (P.couplingBlock xBar yBar) (P.innerBlockMat_isSymm yBar) hK22_unit,
      P.schurComplement_fullBlockMat]
  obtain ⟨_, hJoint_herm, _, _, _, hSigC⟩ := inertia_fromBlocks_saddle_gen P.jointQ_isSymm
    (P.jointConstraintMat z) (kerBasisMatrix_mulVec_injective _) (range_kerBasisMatrix_mulVecLin _)
  change (P.jointReducedBlock z).signature = (P.jointRestrictedHessian z).signature at hSigC
  have hSigJoint : (P.jointRestrictedHessian z).signature =
      ((P.jointConstraintMat z).nullity : ℤ) - 2 * (P.quadraticIndex z : ℤ) := by
    have hni : P.quadraticIndex z = hJoint_herm.negInertia := rfl
    rw [hni, jointRestrictedHessian]
    simpa [Fintype.card_fin] using signature_eq_card_sub_two_mul_negInertia hJoint_herm hJointUnit
  let N2 := kerBasisMatrix (P.innerConstraintMat yBar); let M2 := N2ᵀ * (-P.Q22) * N2
  obtain ⟨_, hM2_herm, _, _, _, hSigK22⟩ := inertia_fromBlocks_saddle_gen P.Q22_isSymm.neg
    (P.innerConstraintMat yBar) (kerBasisMatrix_mulVec_injective _)
    (range_kerBasisMatrix_mulVecLin _)
  rw [← P.innerBlockMat_def yBar] at hSigK22
  have hM2_unit : IsUnit M2 := (P.hasISOSC_iff_isUnit_restricted
    (kerBasisMatrix_mulVec_injective _) (range_kerBasisMatrix_mulVecLin _)).mp hInn.2.2.2
  have hM2_pos0 : hM2_herm.posInertia = 0 := by
    rw [← hM2_herm.negInertia_neg, negInertia_eq_zero_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM2_herm.neg fun c ↦ ?_
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    change 0 ≤ -(c ⬝ᵥ ((N2ᵀ * (-P.Q22) * N2) *ᵥ c))
    rw [dotProduct_transpose_mul_mulVec, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
    simpa [star_trivial] using P.Q22_posSemidef.dotProduct_mulVec_nonneg (N2 *ᵥ c)
  have hM2_sum := hM2_herm.posInertia_add_negInertia_add_nullity
  rw [hM2_pos0, zero_add, M2.nullity_eq_zero_iff_det_ne_zero.mpr
    ((Matrix.isUnit_iff_isUnit_det M2).mp hM2_unit).ne_zero, add_zero, Fintype.card_fin] at hM2_sum
  have hSigM2 : M2.signature = -((P.innerConstraintMat yBar).nullity : ℤ) := by
    rw [← isHermitian_signature_eq hM2_herm, hM2_herm.signature_eq_posInertia_sub_negInertia,
      hM2_pos0, hM2_sum, Nat.cast_zero, zero_sub]
  obtain ⟨_, hM1_herm, _, _, _, hSigS⟩ := inertia_fromBlocks_saddle_gen
    (P.reducedHessian_isSymm yBar) (P.outerSignedConstraintMat xBar)
    (kerBasisMatrix_mulVec_injective (P.outerConstraintMat xBar))
    ((range_kerBasisMatrix_mulVecLin _).trans
      (P.ker_outerSignedConstraintMat_eq_tangentO xBar).symm)
  have hM1_unit : IsUnit (P.outerRestrictedHessian xBar yBar) := by
    rw [outerRestrictedHessian, ← P.hasOSORC_def]; exact hOND.2.2
  have hSigM1 : (P.outerRestrictedHessian xBar yBar).signature =
      ((P.outerConstraintMat xBar).nullity : ℤ) - 2 * (P.outerNegInertia xBar yBar : ℤ) := by
    have hni1 : P.outerNegInertia xBar yBar = hM1_herm.negInertia := rfl
    rw [hni1, outerRestrictedHessian]
    simpa [Fintype.card_fin] using signature_eq_card_sub_two_mul_negInertia hM1_herm hM1_unit
  change _ = (P.outerRestrictedHessian xBar yBar).signature at hSigS
  have hSig_eq : ((P.jointConstraintMat z).nullity : ℤ) - 2 * (P.quadraticIndex z : ℤ) =
      -((P.innerConstraintMat yBar).nullity : ℤ) +
        (((P.outerConstraintMat xBar).nullity : ℤ) - 2 * (P.outerNegInertia xBar yBar : ℤ)) := by
    rw [← hSigJoint, ← hSigC, hSigCK, hSigK, hSigK22, hSigM2, hSigS, hSigM1]
  have hRkZ := (P.hasJointLICQ_iff_jointConstraintMat_rank.mp hJointLICQ) ▸
    (P.jointConstraintMat z).rank_add_nullity
  have hRkI := (P.hasILICQ_iff_innerConstraintMat_rank.mp hInn.2.1) ▸
    (P.innerConstraintMat yBar).rank_add_nullity
  have hRkO := (P.hasOLICQ_iff_outerConstraintMat_rank.mp hOND.1) ▸
    (P.outerConstraintMat xBar).rank_add_nullity
  have hCardSum := card_activeZ_sumElim xBar yBar
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hRkZ hRkI hRkO
  dsimp only [z] at hSig_eq hRkZ; exact ⟨hNDCrit, hLI, by omega⟩

/-- **Corollary 2.25**: under the hypotheses of Theorem 2.24 together
with `(OSOSC)` (so `Q_11'|_{T(x̄, X)}` is positive definite, `ϱ = 0`), `z̄ = (x̄, ȳ)` is a local
saddle point of `f` on `Ω`. -/
theorem isLocalSaddlePoint_of_ososc {xBar sO : Fin n → ℝ} {yBar sI : Fin m → ℝ}
    {lamO : Fin p → ℝ} {lamI : Fin q → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI)
    (hOut : P.OuterKKT xBar yBar lamO sO lamI)
    (hLMP : P.IsNonDegenerateLocalMinimalPt xBar yBar sO) :
    P.IsLocalSaddlePoint (Sum.elim xBar yBar) := by
  obtain ⟨hNDCrit, hLI, hQI⟩ := P.nd_saddle_index_formula hInn hOut hLMP.isOuterNonDegenerate
  have hRho := P.outerNegInertia_eq_zero_of_hasOSOSC hLMP.2.2
  have hq_le : q + (activeY yBar).card ≤ m := by
    have h := (P.hasILICQ_iff_innerConstraintMat_rank.mp hInn.2.1) ▸
      (P.innerConstraintMat yBar).rank_add_nullity
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h; omega
  have hp_le : p + (activeX xBar).card ≤ n := by
    have h := (P.hasOLICQ_iff_outerConstraintMat_rank.mp hLMP.1) ▸
      (P.outerConstraintMat xBar).rank_add_nullity
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h; omega
  have hnotMin : ¬ IsLocalMinOn P.jointObj P.jointSet (Sum.elim xBar yBar) := fun hmin ↦ by
    obtain ⟨hLI0, hQI0⟩ :=
      (P.localMin_iff_linearIndexPos_zero_and_quadraticIndex_zero hNDCrit).mp hmin
    have hqm := P.q_lt_m; omega
  have hnotMax : ¬ IsLocalMaxOn P.jointObj P.jointSet (Sum.elim xBar yBar) := fun hmax ↦ by
    obtain ⟨hLImax, hQImax⟩ :=
      (P.localMax_iff_linearIndexPos_eq_card_and_quadraticIndex_max hNDCrit).mp hmax
    have hcard := card_activeZ_sumElim xBar yBar; have hpn := P.p_lt_n; omega
  exact ⟨⟨Sum.elim lamO lamI, Sum.elim (-sO) sI, hNDCrit.1⟩, hnotMin, hnotMax⟩

end SaddleIndexTheorem

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
