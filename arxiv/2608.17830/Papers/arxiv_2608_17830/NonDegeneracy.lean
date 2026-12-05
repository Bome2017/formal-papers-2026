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
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Degenerate Stationary Points

Formalization of Section 2.3 ("Non-degenerate stationary points") of Stefano Cipolla, Oliver Stein,
and Alain Zemkoho, *A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`),
building on Gould's inertia lemma (`Papers.arxiv_2608_17830.Inertia`):

- **Constraint qualifications, strict complementarity, and second-order conditions**: `activeX`,
  `activeY`, `activeXMat`, `activeYMat`, `HasOLICQ`, `HasILICQ`, multiplier uniqueness,
  `HasInnerStrictCompl` (`ISCS`), `HasOuterStrictCompl` (`OSCS`), `tangentI`, `tangentO`,
  `HasISOSC`, `HasOSOSC`, and `HasOSORC`.
- **KKT Jacobians and reduced Hessian**: `phiI`, `dPhiI` (`eq:DPhiI`), `phi`, `dPhi` (`eq:DPhi`),
  `innerBlockMat` (`K22`, `eq:M`), `fullBlockMat` (`K`, `eq:K`), and `reducedHessian` (`Q11'`).
- **Non-degeneracy characterizations**: `IsInnerNonDegenerate`, Lemma 2.14 (`lem:ynd`),
  Remark 2.15 (`rem:innerlinear`), Definitions 2.11 & 2.15 (`IsNonDegenerateStationaryTuple`,
  `IsNonDegenerateStationary`, `IsOuterNonDegenerate`, `IsNonDegenerateLocalMinimalPt`),
  Theorem 2.16 (`the:ndstat`), and Example 2.17 (`ex:running4`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_17830

section MatrixHelpers

private lemma isSymm_saddleBlock {ι τ : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix τ ι ℝ) : (Matrix.fromBlocks A Bᵀ B 0).IsSymm := by
  ext (i | i) (j | j)
  · exact congrFun₂ hA.eq i j
  · rfl
  · rfl
  · rfl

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

private lemma dotProduct_transpose_mul_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (N : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (c d : κ → ℝ) :
    c ⬝ᵥ ((Nᵀ * A * N) *ᵥ d) = (N *ᵥ c) ⬝ᵥ (A *ᵥ (N *ᵥ d)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end MatrixHelpers

/-! ### 2. Active Sets, Constraint Qualifications, Strict Complementarity, and ISOSC -/

section ActiveSets

private lemma activeSelector_mulVec {k : ℕ} (s : Finset (Fin k)) (v : Fin k → ℝ) (i : ↥s) :
    ((Matrix.of fun (a : ↥s) (l : Fin k) ↦ if (a : Fin k) = l then (1 : ℝ) else 0) *ᵥ v) i =
      v i.1 := by
  simp [Matrix.mulVec, dotProduct]

private lemma activeSelector_transpose_mulVec {k : ℕ} (s : Finset (Fin k)) (u : ↥s → ℝ)
    (l : Fin k) :
    ((Matrix.of fun (a : ↥s) (r : Fin k) ↦ if (a : Fin k) = r then (1 : ℝ) else 0)ᵀ *ᵥ u) l =
      if hl : l ∈ s then u ⟨l, hl⟩ else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with hl
  · rw [Finset.sum_eq_single ⟨l, hl⟩]
    · simp
    · intro b _ hne; have : (b : Fin k) ≠ l := fun h ↦ hne (Subtype.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have : (b : Fin k) ≠ l := fun h ↦ hl (h ▸ b.2); simp [this]

private lemma activeMat_transpose_mulVec_of_eq_zero {k : ℕ} {s : Finset (Fin k)}
    {M : Matrix ↥s (Fin k) ℝ}
    (hM : ∀ (u : ↥s → ℝ) (l : Fin k), (Mᵀ *ᵥ u) l = if hl : l ∈ s then u ⟨l, hl⟩ else 0)
    (v : Fin k → ℝ) (hv : ∀ i ∉ s, v i = 0) : Mᵀ *ᵥ (fun i : ↥s ↦ v i.1) = v := by
  ext i; rw [hM]; split_ifs with hi
  · rfl
  · exact (hv i hi).symm

private lemma compl_row_zero_of_active {k : ℕ} {r s dr : Fin k → ℝ} {act : Finset (Fin k)}
    {M : Matrix ↥act (Fin k) ℝ}
    (hM : ∀ (u : ↥act → ℝ) (l : Fin k), (Mᵀ *ᵥ u) l = if hl : l ∈ act then u ⟨l, hl⟩ else 0)
    (hact : ∀ i, i ∈ act ↔ r i = 0) (hc : ∀ i, r i * s i = 0) (du : ↥act → ℝ)
    (hdr : ∀ i ∈ act, dr i = 0) (i : Fin k) : s i * dr i + r i * (Mᵀ *ᵥ du) i = 0 := by
  by_cases hi : i ∈ act
  · rw [hdr i hi, (hact i).mp hi, mul_zero, zero_mul, add_zero]
  · have hs0 : s i = 0 := (mul_eq_zero.mp (hc i)).resolve_left (mt (hact i).mpr hi)
    rw [hs0, hM, dite_eq_right hi, zero_mul, mul_zero, add_zero]

private lemma active_vanish_of_compl_row {k : ℕ} {r s dr ds : Fin k → ℝ} {act : Finset (Fin k)}
    {M : Matrix ↥act (Fin k) ℝ}
    (hM : ∀ (u : ↥act → ℝ) (l : Fin k), (Mᵀ *ᵥ u) l = if hl : l ∈ act then u ⟨l, hl⟩ else 0)
    (hact : ∀ i, i ∈ act ↔ r i = 0) (hc : ∀ i, r i * s i = 0)
    (hsc : ∀ i, 0 < s i + r i) (hrow : ∀ i, s i * dr i + r i * ds i = 0) :
    (∀ i ∈ act, dr i = 0) ∧ Mᵀ *ᵥ (fun i : ↥act ↦ ds i.1) = ds := by
  have hdr : ∀ i ∈ act, dr i = 0 := fun i hi ↦ by
    have hr0 := (hact i).mp hi; have hs0 : s i ≠ 0 := by linarith [hsc i]
    have h0 := hrow i; rw [hr0, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hs0
  have hds : ∀ i ∉ act, ds i = 0 := fun i hi ↦ by
    have hr0 : r i ≠ 0 := mt (hact i).mpr hi
    have hs0 : s i = 0 := (mul_eq_zero.mp (hc i)).resolve_left hr0
    have h0 := hrow i; rw [hs0, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr0
  exact ⟨hdr, activeMat_transpose_mulVec_of_eq_zero hM ds hds⟩

/-- Active index set `I_{x̄} = {i | x̄_i = 0}` for `x ≥ 0`. -/
noncomputable def activeX {n : ℕ} (xBar : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ xBar i = 0

/-- Active index set `I_{ȳ} = {j | ȳ_j = 0}` for `y ≥ 0`. -/
noncomputable def activeY {m : ℕ} (yBar : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ yBar j = 0

@[simp]
theorem mem_activeX_iff {n : ℕ} {xBar : Fin n → ℝ} {i : Fin n} :
    i ∈ activeX xBar ↔ xBar i = 0 := by simp [activeX]

@[simp]
theorem mem_activeY_iff {m : ℕ} {yBar : Fin m → ℝ} {j : Fin m} :
    j ∈ activeY yBar ↔ yBar j = 0 := by simp [activeY]

/-- Selector matrix `mathds{1}_{x̄}` whose rows are `(e_i^n)ᵀ` for `i ∈ I_{x̄}`. -/
noncomputable def activeXMat {n : ℕ} (xBar : Fin n → ℝ) : Matrix ↥(activeX xBar) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if (i : Fin n) = k then 1 else 0

/-- Selector matrix `mathds{1}_{ȳ}` whose rows are `(e_j^m)ᵀ` for `j ∈ I_{ȳ}`. -/
noncomputable def activeYMat {m : ℕ} (yBar : Fin m → ℝ) : Matrix ↥(activeY yBar) (Fin m) ℝ :=
  Matrix.of fun j l ↦ if (j : Fin m) = l then 1 else 0

@[simp]
theorem activeXMat_mulVec {n : ℕ} (xBar v : Fin n → ℝ) (i : ↥(activeX xBar)) :
    (activeXMat xBar *ᵥ v) i = v i.1 := activeSelector_mulVec _ v i

@[simp]
theorem activeYMat_mulVec {m : ℕ} (yBar v : Fin m → ℝ) (j : ↥(activeY yBar)) :
    (activeYMat yBar *ᵥ v) j = v j.1 := activeSelector_mulVec _ v j

theorem activeXMat_transpose_mulVec {n : ℕ} (xBar : Fin n → ℝ) (u : ↥(activeX xBar) → ℝ)
    (i : Fin n) : ((activeXMat xBar)ᵀ *ᵥ u) i = if hi : i ∈ activeX xBar then u ⟨i, hi⟩ else 0 :=
  activeSelector_transpose_mulVec _ u i

theorem activeYMat_transpose_mulVec {m : ℕ} (yBar : Fin m → ℝ) (u : ↥(activeY yBar) → ℝ)
    (j : Fin m) : ((activeYMat yBar)ᵀ *ᵥ u) j = if hj : j ∈ activeY yBar then u ⟨j, hj⟩ else 0 :=
  activeSelector_transpose_mulVec _ u j

end ActiveSets

namespace QuadraticMinMaxProblem

section Conditions
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Active inner constraint matrix `[B_I; 1_{ȳ}]`. -/
noncomputable def innerConstraintMat (yBar : Fin m → ℝ) :
    Matrix (Fin q ⊕ ↥(activeY yBar)) (Fin m) ℝ := Matrix.fromRows P.BI (activeYMat yBar)

/-- Active outer constraint matrix `[A_O; 1_{x̄}]`. -/
noncomputable def outerConstraintMat (xBar : Fin n → ℝ) :
    Matrix (Fin p ⊕ ↥(activeX xBar)) (Fin n) ℝ := Matrix.fromRows P.AO (activeXMat xBar)

/-- Sign-adjusted active outer constraint matrix `[A_O; -1_{x̄}]` appearing in `K_11`. -/
noncomputable def outerSignedConstraintMat (xBar : Fin n → ℝ) :
    Matrix (Fin p ⊕ ↥(activeX xBar)) (Fin n) ℝ := Matrix.fromRows P.AO (-activeXMat xBar)

/-- Outer linear independence constraint qualification `(OLICQ)`:
`[A_Oᵀ, 1_{x̄}ᵀ]` has full column rank `p + |I_{x̄}|`. -/
def HasOLICQ (xBar : Fin n → ℝ) : Prop :=
  (Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ).rank = p + (activeX xBar).card

/-- Inner linear independence constraint qualification `(ILICQ)`:
`[B_Iᵀ, 1_{ȳ}ᵀ]` has full column rank `q + |I_{ȳ}|`. -/
def HasILICQ (yBar : Fin m → ℝ) : Prop :=
  (Matrix.fromCols P.BIᵀ (activeYMat yBar)ᵀ).rank = q + (activeY yBar).card

theorem hasOLICQ_iff_mulVec_injective {xBar : Fin n → ℝ} :
    P.HasOLICQ xBar ↔ Function.Injective (Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ).mulVec := by
  have hcard : Fintype.card (Fin p ⊕ ↥(activeX xBar)) = p + (activeX xBar).card := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  rw [HasOLICQ, ← hcard, Matrix.rank_eq_card_iff_mulVec_injective]

theorem hasILICQ_iff_mulVec_injective {yBar : Fin m → ℝ} :
    P.HasILICQ yBar ↔ Function.Injective (Matrix.fromCols P.BIᵀ (activeYMat yBar)ᵀ).mulVec := by
  have hcard : Fintype.card (Fin q ⊕ ↥(activeY yBar)) = q + (activeY yBar).card := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  rw [HasILICQ, ← hcard, Matrix.rank_eq_card_iff_mulVec_injective]

theorem hasILICQ_iff_innerConstraintMat_rank {yBar : Fin m → ℝ} :
    P.HasILICQ yBar ↔
      (P.innerConstraintMat yBar).rank = Fintype.card (Fin q ⊕ ↥(activeY yBar)) := by
  rw [HasILICQ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    ← Matrix.rank_transpose (P.innerConstraintMat yBar), innerConstraintMat,
    Matrix.transpose_fromRows]

theorem hasOLICQ_iff_outerConstraintMat_rank {xBar : Fin n → ℝ} :
    P.HasOLICQ xBar ↔
      (P.outerConstraintMat xBar).rank = Fintype.card (Fin p ⊕ ↥(activeX xBar)) := by
  rw [HasOLICQ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    ← Matrix.rank_transpose (P.outerConstraintMat xBar), outerConstraintMat,
    Matrix.transpose_fromRows]

theorem hasOLICQ_iff_outerSignedConstraintMat_rank {xBar : Fin n → ℝ} :
    P.HasOLICQ xBar ↔
      (P.outerSignedConstraintMat xBar).rank = Fintype.card (Fin p ⊕ ↥(activeX xBar)) := by
  classical
  let S : Matrix (Fin p ⊕ ↥(activeX xBar)) (Fin p ⊕ ↥(activeX xBar)) ℝ :=
    Matrix.fromBlocks 1 0 0 (-1)
  have hSu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (isUnit_iff_exists_inv.mpr ⟨S, by simp [S, Matrix.fromBlocks_multiply]⟩)
  have hEq : (P.outerSignedConstraintMat xBar)ᵀ = Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ * S := by
    rw [outerSignedConstraintMat, Matrix.transpose_fromRows, Matrix.transpose_neg,
      Matrix.fromCols_mul_fromBlocks]; simp
  rw [HasOLICQ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    ← Matrix.rank_transpose (P.outerSignedConstraintMat xBar), hEq,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hSu]

/-- Under `ILICQ`, the inner KKT multipliers `(λ_I, s_I)` are uniquely determined (§2.2). -/
theorem unique_inner_multipliers_of_hasILICQ {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI₁ lamI₂ : Fin q → ℝ} {sI₁ sI₂ : Fin m → ℝ} (hLICQ : P.HasILICQ yBar)
    (h₁ : P.InnerKKT xBar yBar lamI₁ sI₁) (h₂ : P.InnerKKT xBar yBar lamI₂ sI₂) :
    lamI₁ = lamI₂ ∧ sI₁ = sI₂ := by
  have hu : (activeYMat yBar)ᵀ *ᵥ (fun j : ↥(activeY yBar) ↦ (sI₁ - sI₂) j.1) = sI₁ - sI₂ :=
    activeMat_transpose_mulVec_of_eq_zero (activeYMat_transpose_mulVec yBar) (sI₁ - sI₂)
      fun j hj ↦ by
        have hy0 : yBar j ≠ 0 := by simpa using hj
        simp [(mul_eq_zero.mp (h₁.2.2.1 j)).resolve_left hy0,
          (mul_eq_zero.mp (h₂.2.2.1 j)).resolve_left hy0]
  have hdiff : Matrix.fromCols P.BIᵀ (activeYMat yBar)ᵀ *ᵥ
      Sum.elim (lamI₁ - lamI₂) (fun j : ↥(activeY yBar) ↦ (sI₁ - sI₂) j.1) = 0 := by
    rw [Matrix.fromCols_mulVec_sumElim, hu, Matrix.mulVec_sub]
    have hst := congrArg₂ (· - ·) h₁.2.2.2 h₂.2.2.2
    ext j; have hj := congrFun hst j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, sub_zero] at hj ⊢; linarith
  have hz := (P.hasILICQ_iff_mulVec_injective.mp hLICQ) (hdiff.trans (Matrix.mulVec_zero _).symm)
  exact ⟨funext fun i ↦ sub_eq_zero.mp (congrFun hz (Sum.inl i)), by
    rw [← sub_eq_zero, ← hu, show (fun j : ↥(activeY yBar) ↦ (sI₁ - sI₂) j.1) = 0 from
      funext fun j ↦ congrFun hz (Sum.inr j), Matrix.mulVec_zero]⟩

/-- Under fixed `λ_I`, `OLICQ` uniquely determines the outer multipliers `(λ_O, s_O)` (§2.2). -/
theorem unique_outer_multipliers_of_hasOLICQ {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO₁ lamO₂ : Fin p → ℝ} {sO₁ sO₂ : Fin n → ℝ} {lamI : Fin q → ℝ}
    (hLICQ : P.HasOLICQ xBar) (h₁ : P.OuterKKT xBar yBar lamO₁ sO₁ lamI)
    (h₂ : P.OuterKKT xBar yBar lamO₂ sO₂ lamI) :
    lamO₁ = lamO₂ ∧ sO₁ = sO₂ := by
  have hu : (activeXMat xBar)ᵀ *ᵥ (fun i : ↥(activeX xBar) ↦ -(sO₁ - sO₂) i.1) =
      -(sO₁ - sO₂) :=
    activeMat_transpose_mulVec_of_eq_zero (activeXMat_transpose_mulVec xBar) (-(sO₁ - sO₂))
      fun i hi ↦ by
        have hx0 : xBar i ≠ 0 := by simpa using hi
        simp [(mul_eq_zero.mp (h₁.2.2.1 i)).resolve_left hx0,
          (mul_eq_zero.mp (h₂.2.2.1 i)).resolve_left hx0]
  have hdiff : Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ *ᵥ
      Sum.elim (lamO₁ - lamO₂) (fun i : ↥(activeX xBar) ↦ -(sO₁ - sO₂) i.1) = 0 := by
    rw [Matrix.fromCols_mulVec_sumElim, hu, Matrix.mulVec_sub]
    have hst := congrArg₂ (· - ·) h₁.2.2.2 h₂.2.2.2
    ext i; have hi := congrFun hst i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, sub_zero] at hi ⊢; linarith
  have hz := (P.hasOLICQ_iff_mulVec_injective.mp hLICQ) (hdiff.trans (Matrix.mulVec_zero _).symm)
  exact ⟨funext fun i ↦ sub_eq_zero.mp (congrFun hz (Sum.inl i)), by
    rw [← sub_eq_zero, ← neg_eq_zero, ← hu,
      show (fun i : ↥(activeX xBar) ↦ -(sO₁ - sO₂) i.1) = 0 from
        funext fun i ↦ congrFun hz (Sum.inr i), Matrix.mulVec_zero]⟩

/-- Inner strict complementary slackness `(ISCS)`: `∀ j, 0 < s_I j + ȳ j`. -/
def HasInnerStrictCompl (yBar sI : Fin m → ℝ) : Prop := ∀ j, 0 < sI j + yBar j

theorem hasInnerStrictCompl_def (yBar sI : Fin m → ℝ) :
    HasInnerStrictCompl yBar sI = (∀ j, 0 < sI j + yBar j) := rfl

@[simp, grind =]
theorem hasInnerStrictCompl_iff {yBar sI : Fin m → ℝ} :
    HasInnerStrictCompl yBar sI ↔ ∀ j, 0 < sI j + yBar j := Iff.rfl

/-- Outer strict complementary slackness `(OSCS)`: `∀ i, 0 < s_O i + x̄ i`. -/
def HasOuterStrictCompl (xBar sO : Fin n → ℝ) : Prop := ∀ i, 0 < sO i + xBar i

theorem hasOuterStrictCompl_def (xBar sO : Fin n → ℝ) :
    HasOuterStrictCompl xBar sO = (∀ i, 0 < sO i + xBar i) := rfl

@[simp, grind =]
theorem hasOuterStrictCompl_iff {xBar sO : Fin n → ℝ} :
    HasOuterStrictCompl xBar sO ↔ ∀ i, 0 < sO i + xBar i := Iff.rfl

/-- Tangent space `T(ȳ, Y(x̄)) = ker [B_I; 1_{ȳ}]` (`eq:defTI`). -/
noncomputable def tangentI (yBar : Fin m → ℝ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.ker (P.innerConstraintMat yBar).mulVecLin

/-- Tangent space `T(x̄, X) = ker [A_O; 1_{x̄}]` (`eq:defTO`). -/
noncomputable def tangentO (xBar : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (P.outerConstraintMat xBar).mulVecLin

theorem mem_tangentI_iff {yBar η : Fin m → ℝ} :
    η ∈ P.tangentI yBar ↔ P.BI *ᵥ η = 0 ∧ ∀ j ∈ activeY yBar, η j = 0 := by
  simp only [tangentI, LinearMap.mem_ker, Matrix.mulVecLin_apply, innerConstraintMat,
    Matrix.fromRows_mulVec]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      fun j hj ↦ by simpa using congrFun h (Sum.inr ⟨j, hj⟩)⟩, fun ⟨hB, hA⟩ ↦ ?_⟩
  ext (i | j)
  · exact congrFun hB i
  · simp [hA j.1 j.2]

theorem mem_tangentO_iff {xBar d : Fin n → ℝ} :
    d ∈ P.tangentO xBar ↔ P.AO *ᵥ d = 0 ∧ ∀ i ∈ activeX xBar, d i = 0 := by
  simp only [tangentO, LinearMap.mem_ker, Matrix.mulVecLin_apply, outerConstraintMat,
    Matrix.fromRows_mulVec]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      fun i hi ↦ by simpa using congrFun h (Sum.inr ⟨i, hi⟩)⟩, fun ⟨hA, hX⟩ ↦ ?_⟩
  ext (i | i)
  · exact congrFun hA i
  · simp [hX i.1 i.2]

theorem ker_outerSignedConstraintMat_eq_tangentO (xBar : Fin n → ℝ) :
    LinearMap.ker (P.outerSignedConstraintMat xBar).mulVecLin = P.tangentO xBar := by
  ext d
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, outerSignedConstraintMat,
    Matrix.fromRows_mulVec, mem_tangentO_iff]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      fun i hi ↦ by simpa [Matrix.neg_mulVec] using congrFun h (Sum.inr ⟨i, hi⟩)⟩,
    fun ⟨hA, hX⟩ ↦ ?_⟩
  ext (i | i)
  · exact congrFun hA i
  · simp [Matrix.neg_mulVec, hX i.1 i.2]

/-- Inner second-order sufficiency condition `(ISOSC)`: `ηᵀ (-Q22) η < 0` on
`T(ȳ, Y(x̄)) \ {0}`. -/
def HasISOSC (yBar : Fin m → ℝ) : Prop :=
  ∀ η ∈ P.tangentI yBar, η ≠ 0 → η ⬝ᵥ ((-P.Q22) *ᵥ η) < 0

/-- Under `Q22 ⪰ 0`, `(ISOSC)` holds iff the restricted matrix `Nᵀ (-Q22) N` is invertible for
any kernel basis matrix `N` of `[B_I; 1_{ȳ}]`. -/
theorem hasISOSC_iff_isUnit_restricted {yBar : Fin m → ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : Matrix (Fin m) κ ℝ} (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = P.tangentI yBar) :
    P.HasISOSC yBar ↔ IsUnit (Nᵀ * (-P.Q22) * N) := by
  constructor
  · intro hISOSC; rw [isUnit_iff_forall_mulVec_eq_zero]; intro c hc
    have hquad : (N *ᵥ c) ⬝ᵥ ((-P.Q22) *ᵥ (N *ᵥ c)) = 0 := by
      rw [← dotProduct_transpose_mul_mulVec, hc, dotProduct_zero]
    by_contra hc0
    exact (hISOSC (N *ᵥ c) (hN_range ▸ ⟨c, rfl⟩)
      (fun h ↦ hc0 (hN_inj (h.trans (Matrix.mulVec_zero N).symm)))).ne hquad
  · intro hU η hmem hne
    obtain ⟨c, rfl⟩ := show η ∈ LinearMap.range N.mulVecLin from hN_range ▸ hmem
    have hc0 : c ≠ 0 := by rintro rfl; exact hne (Matrix.mulVec_zero N)
    have hmv : (Nᵀ * (-P.Q22) * N) *ᵥ c ≠ 0 :=
      fun h ↦ hc0 ((isUnit_iff_forall_mulVec_eq_zero _).mp hU c h)
    have hpos : 0 < (N *ᵥ c) ⬝ᵥ (P.Q22 *ᵥ (N *ᵥ c)) := by
      refine lt_of_le_of_ne (by simpa using P.Q22_posSemidef.dotProduct_mulVec_nonneg (N *ᵥ c))
        fun hzero ↦ hmv ?_
      have hQ0 : P.Q22 *ᵥ (N *ᵥ c) = 0 :=
        P.Q22_posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hzero.symm)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec,
        hQ0, neg_zero, Matrix.mulVec_zero]
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hpos

end Conditions

/-! ### 3. KKT Jacobians, Block Matrices, Reduced Hessian, OSOSC, and OSORC -/

section Jacobians
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Inner KKT equation map `Φ_I(x, y, λ_I, s_I)` (`eq:defPhiI`). -/
noncomputable def phiI (x : Fin n → ℝ) (y : Fin m → ℝ) (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    (Fin m ⊕ Fin q ⊕ Fin m) → ℝ :=
  Sum.elim (-(P.Q22 *ᵥ y) + P.Q12ᵀ *ᵥ x + P.cy + P.BIᵀ *ᵥ lamI + sI)
    (Sum.elim (P.AI *ᵥ x + P.BI *ᵥ y - P.bI) (sI * y))

theorem phiI_eq_zero_iff_innerKKT {x : Fin n → ℝ} {y : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) (hs : ∀ j, 0 ≤ sI j) :
    P.phiI x y lamI sI = 0 ↔ P.InnerKKT x y lamI sI := by
  constructor
  · intro h
    refine ⟨⟨sub_eq_zero.mp (funext fun i ↦ congrFun h (Sum.inr (Sum.inl i))), hy⟩, hs,
      fun j ↦ ?_, funext fun j ↦ congrFun h (Sum.inl j)⟩
    have h0 := congrFun h (Sum.inr (Sum.inr j))
    simp only [phiI, Sum.elim_inr, Pi.mul_apply, Pi.zero_apply] at h0; linarith
  · rintro ⟨⟨h2, _⟩, _, h3, h1⟩
    ext (j | i | j)
    · exact congrFun h1 j
    · simp [phiI, h2]
    · simp [phiI, mul_comm (sI j), h3 j]

/-- Jacobian `D_{(y, λ_I, s_I)} Φ_I(x̄, ȳ, λ̄_I, s̄_I)` (`eq:DPhiI`). -/
def dPhiI (yBar sI : Fin m → ℝ) : Matrix (Fin m ⊕ Fin q ⊕ Fin m) (Fin m ⊕ Fin q ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-P.Q22) (Matrix.fromCols P.BIᵀ (1 : Matrix (Fin m) (Fin m) ℝ))
    (Matrix.fromRows P.BI (Matrix.diagonal sI)) (Matrix.fromBlocks 0 0 0 (Matrix.diagonal yBar))

theorem dPhiI_def (yBar sI : Fin m → ℝ) :
    P.dPhiI yBar sI =
      Matrix.fromBlocks (-P.Q22) (Matrix.fromCols P.BIᵀ (1 : Matrix (Fin m) (Fin m) ℝ))
        (Matrix.fromRows P.BI (Matrix.diagonal sI))
        (Matrix.fromBlocks 0 0 0 (Matrix.diagonal yBar)) := rfl

/-- Joint outer+inner KKT equation map `Φ(x, λ_O, s_O, y, λ_I, s_I)` (§2.3). -/
noncomputable def phi (x : Fin n → ℝ) (lamO : Fin p → ℝ) (sO : Fin n → ℝ) (y : Fin m → ℝ)
    (lamI : Fin q → ℝ) (sI : Fin m → ℝ) :
    ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m)) → ℝ :=
  Sum.elim (Sum.elim (P.Q11 *ᵥ x + P.Q12 *ᵥ y + P.cx + P.AIᵀ *ᵥ lamI + P.AOᵀ *ᵥ lamO - sO)
    (Sum.elim (P.AO *ᵥ x - P.bO) (sO * x))) (P.phiI x y lamI sI)

theorem phi_eq_zero_iff_jointKKT {x : Fin n → ℝ} {lamO : Fin p → ℝ} {sO : Fin n → ℝ}
    {y : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsO : ∀ i, 0 ≤ sO i) (hy : ∀ j, 0 ≤ y j) (hsI : ∀ j, 0 ≤ sI j) :
    P.phi x lamO sO y lamI sI = 0 ↔ P.JointKKT x y lamO sO lamI sI := by
  constructor
  · intro h
    refine ⟨⟨⟨sub_eq_zero.mp (funext fun i ↦ congrFun h (Sum.inl (Sum.inr (Sum.inl i)))), hx⟩,
        hsO, fun i ↦ ?_, funext fun i ↦ congrFun h (Sum.inl (Sum.inl i))⟩,
      (P.phiI_eq_zero_iff_innerKKT hy hsI).mp (funext fun k ↦ congrFun h (Sum.inr k))⟩
    have h0 := congrFun h (Sum.inl (Sum.inr (Sum.inr i)))
    simp only [phi, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply, Pi.zero_apply] at h0; linarith
  · rintro ⟨⟨⟨hA, _⟩, _, hC, hO⟩, hI⟩
    have hI0 := (P.phiI_eq_zero_iff_innerKKT hy hsI).mpr hI
    ext ((i | i | i) | k)
    · exact congrFun hO i
    · simp [phi, hA]
    · simp [phi, mul_comm (sO i), hC i]
    · exact congrFun hI0 k

/-- Upper-left outer Jacobian block of `DΦ`. -/
def dPhiO (xBar sO : Fin n → ℝ) : Matrix (Fin n ⊕ Fin p ⊕ Fin n) (Fin n ⊕ Fin p ⊕ Fin n) ℝ :=
  Matrix.fromBlocks P.Q11 (Matrix.fromCols P.AOᵀ (-1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.fromRows P.AO (Matrix.diagonal sO)) (Matrix.fromBlocks 0 0 0 (Matrix.diagonal xBar))

theorem dPhiO_def (xBar sO : Fin n → ℝ) :
    P.dPhiO xBar sO =
      Matrix.fromBlocks P.Q11 (Matrix.fromCols P.AOᵀ (-1 : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.fromRows P.AO (Matrix.diagonal sO))
        (Matrix.fromBlocks 0 0 0 (Matrix.diagonal xBar)) := rfl

/-- Off-diagonal outer-inner coupling block of `DΦ`. -/
def dPhiCoupling : Matrix (Fin n ⊕ Fin p ⊕ Fin n) (Fin m ⊕ Fin q ⊕ Fin m) ℝ :=
  Matrix.fromBlocks P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) (Fin m) ℝ)) 0 0

theorem dPhiCoupling_def :
    P.dPhiCoupling =
      Matrix.fromBlocks P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) (Fin m) ℝ)) 0 0 := rfl

/-- Full joint KKT Jacobian `DΦ(x̄, λ̄_O, s̄_O, ȳ, λ̄_I, s̄_I)` (`eq:DPhi`). -/
def dPhi (xBar sO : Fin n → ℝ) (yBar sI : Fin m → ℝ) :
    Matrix ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m))
      ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m)) ℝ :=
  Matrix.fromBlocks (P.dPhiO xBar sO) P.dPhiCoupling P.dPhiCouplingᵀ (P.dPhiI yBar sI)

theorem dPhi_def (xBar sO : Fin n → ℝ) (yBar sI : Fin m → ℝ) :
    P.dPhi xBar sO yBar sI =
      Matrix.fromBlocks (P.dPhiO xBar sO) P.dPhiCoupling P.dPhiCouplingᵀ (P.dPhiI yBar sI) :=
  rfl

/-- Reduced inner KKT block matrix `K_22` (`eq:M`). -/
noncomputable def innerBlockMat (yBar : Fin m → ℝ) :
    Matrix (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))) (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))) ℝ :=
  Matrix.fromBlocks (-P.Q22) (P.innerConstraintMat yBar)ᵀ (P.innerConstraintMat yBar) 0

theorem innerBlockMat_def (yBar : Fin m → ℝ) :
    P.innerBlockMat yBar =
      Matrix.fromBlocks (-P.Q22) (P.innerConstraintMat yBar)ᵀ (P.innerConstraintMat yBar) 0 := rfl

/-- Reduced outer KKT block matrix `K_11` (`eq:K`). -/
noncomputable def outerBlockMat (xBar : Fin n → ℝ) :
    Matrix (Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) (Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) ℝ :=
  Matrix.fromBlocks P.Q11 (P.outerSignedConstraintMat xBar)ᵀ (P.outerSignedConstraintMat xBar) 0

theorem outerBlockMat_def (xBar : Fin n → ℝ) :
    P.outerBlockMat xBar =
      Matrix.fromBlocks P.Q11 (P.outerSignedConstraintMat xBar)ᵀ
        (P.outerSignedConstraintMat xBar) 0 := rfl

/-- Top row `[Q_12, A_Iᵀ, 0]` of `K_12`. -/
noncomputable def couplingTopBlock (yBar : Fin m → ℝ) :
    Matrix (Fin n) (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))) ℝ :=
  Matrix.fromCols P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) ↥(activeY yBar) ℝ))

theorem couplingTopBlock_def (yBar : Fin m → ℝ) :
    P.couplingTopBlock yBar =
      Matrix.fromCols P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) ↥(activeY yBar) ℝ)) := rfl

/-- Reduced outer-inner coupling block `K_12` (`eq:K`). -/
noncomputable def couplingBlock (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    Matrix (Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))) ℝ :=
  Matrix.fromBlocks P.Q12 (Matrix.fromCols P.AIᵀ (0 : Matrix (Fin n) ↥(activeY yBar) ℝ)) 0 0

/-- Reduced joint KKT block matrix `K = [[K_11, K_12], [K_12ᵀ, K_22]]` (`eq:K`). -/
noncomputable def fullBlockMat (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    Matrix ((Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) ⊕ (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar))))
      ((Fin n ⊕ (Fin p ⊕ ↥(activeX xBar))) ⊕ (Fin m ⊕ (Fin q ⊕ ↥(activeY yBar)))) ℝ :=
  Matrix.fromBlocks (P.outerBlockMat xBar) (P.couplingBlock xBar yBar)
    (P.couplingBlock xBar yBar)ᵀ (P.innerBlockMat yBar)

theorem fullBlockMat_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.fullBlockMat xBar yBar =
      Matrix.fromBlocks (P.outerBlockMat xBar) (P.couplingBlock xBar yBar)
        (P.couplingBlock xBar yBar)ᵀ (P.innerBlockMat yBar) := rfl

/-- Reduced outer Hessian `Q_11' = Q_11 - [Q_12, A_Iᵀ, 0] K_22⁻¹ [Q_12ᵀ; A_I; 0]` (`eq:D2phi`). -/
noncomputable def reducedHessian (yBar : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.Q11 - P.couplingTopBlock yBar * (P.innerBlockMat yBar)⁻¹ * (P.couplingTopBlock yBar)ᵀ

theorem reducedHessian_def (yBar : Fin m → ℝ) :
    P.reducedHessian yBar =
      P.Q11 - P.couplingTopBlock yBar * (P.innerBlockMat yBar)⁻¹ * (P.couplingTopBlock yBar)ᵀ :=
  rfl

theorem innerBlockMat_isSymm (yBar : Fin m → ℝ) : (P.innerBlockMat yBar).IsSymm :=
  isSymm_saddleBlock P.Q22_isSymm.neg _

theorem outerBlockMat_isSymm (xBar : Fin n → ℝ) : (P.outerBlockMat xBar).IsSymm :=
  isSymm_saddleBlock P.Q11_isSymm _

theorem reducedHessian_isSymm (yBar : Fin m → ℝ) : (P.reducedHessian yBar).IsSymm := by
  have hKinv : (P.innerBlockMat yBar)⁻¹.IsSymm := (P.innerBlockMat_isSymm yBar).inv
  simp [reducedHessian, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
    P.Q11_isSymm.eq, hKinv.eq, Matrix.mul_assoc]

theorem schurComplement_fullBlockMat (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.outerBlockMat xBar -
        P.couplingBlock xBar yBar * (P.innerBlockMat yBar)⁻¹ * (P.couplingBlock xBar yBar)ᵀ =
      Matrix.fromBlocks (P.reducedHessian yBar) (P.outerSignedConstraintMat xBar)ᵀ
        (P.outerSignedConstraintMat xBar) 0 := by
  have hK : P.couplingBlock xBar yBar = Matrix.fromRows (P.couplingTopBlock yBar) 0 := by
    ext (i | i) (j | (j | j)) <;> rfl
  rw [hK, Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.mul_fromCols]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero]
  ext (i | i) (j | j) <;> simp [outerBlockMat, reducedHessian, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

/-- Outer second-order sufficiency condition `(OSOSC)`: `dᵀ Q_11' d > 0` on
`T(x̄, X) \ {0}` (`eq:OSOSC`). -/
def HasOSOSC (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Prop :=
  ∀ d ∈ P.tangentO xBar, d ≠ 0 → 0 < d ⬝ᵥ (P.reducedHessian yBar *ᵥ d)

theorem hasOSOSC_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.HasOSOSC xBar yBar ↔
      ∀ d ∈ P.tangentO xBar, d ≠ 0 → 0 < d ⬝ᵥ (P.reducedHessian yBar *ᵥ d) := Iff.rfl

/-- Outer second-order regularity condition `(OSORC)`: `Q_11'|_{T(x̄, X)}` is non-singular
(`eq:OSORC`). -/
noncomputable def HasOSORC (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Prop :=
  IsUnit ((kerBasisMatrix (P.outerConstraintMat xBar))ᵀ * P.reducedHessian yBar *
    kerBasisMatrix (P.outerConstraintMat xBar))

theorem hasOSORC_def (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) :
    P.HasOSORC xBar yBar =
      IsUnit ((kerBasisMatrix (P.outerConstraintMat xBar))ᵀ * P.reducedHessian yBar *
        kerBasisMatrix (P.outerConstraintMat xBar)) := rfl

private lemma isUnit_restrict_of_same_range {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂] (H : Matrix ι ι ℝ)
    {M₁ : Matrix ι κ₁ ℝ} {M₂ : Matrix ι κ₂ ℝ} (h2 : Function.Injective M₂.mulVec)
    (hr : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
    IsUnit (M₁ᵀ * H * M₁) → IsUnit (M₂ᵀ * H * M₂) := by
  intro hU; rw [isUnit_iff_forall_mulVec_eq_zero] at hU ⊢; intro c hc
  obtain ⟨d, hd⟩ : M₂ *ᵥ c ∈ LinearMap.range M₁.mulVecLin := hr ▸ ⟨c, rfl⟩
  rw [Matrix.mulVecLin_apply] at hd
  have hd0 : (M₁ᵀ * H * M₁) *ᵥ d = 0 := by
    ext j
    obtain ⟨e, he⟩ : M₁ *ᵥ Pi.single j 1 ∈ LinearMap.range M₂.mulVecLin := hr.symm ▸ ⟨_, rfl⟩
    rw [Matrix.mulVecLin_apply] at he
    calc ((M₁ᵀ * H * M₁) *ᵥ d) j = Pi.single j 1 ⬝ᵥ ((M₁ᵀ * H * M₁) *ᵥ d) := by simp
      _ = (M₁ *ᵥ Pi.single j 1) ⬝ᵥ (H *ᵥ (M₁ *ᵥ d)) := dotProduct_transpose_mul_mulVec _ _ _ _
      _ = (M₂ *ᵥ e) ⬝ᵥ (H *ᵥ (M₂ *ᵥ c)) := by rw [he, hd]
      _ = e ⬝ᵥ ((M₂ᵀ * H * M₂) *ᵥ c) := (dotProduct_transpose_mul_mulVec _ _ _ _).symm
      _ = 0 := by rw [hc, dotProduct_zero]
  exact h2 (by rw [← hd, hU d hd0, Matrix.mulVec_zero, Matrix.mulVec_zero])

theorem hasOSORC_iff_of_kerBasis {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {N : Matrix (Fin n) κ ℝ} (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = P.tangentO xBar) :
    P.HasOSORC xBar yBar ↔ IsUnit (Nᵀ * P.reducedHessian yBar * N) := by
  have hr : LinearMap.range (kerBasisMatrix (P.outerConstraintMat xBar)).mulVecLin =
      LinearMap.range N.mulVecLin := (range_kerBasisMatrix_mulVecLin _).trans hN_range.symm
  exact ⟨isUnit_restrict_of_same_range _ hN_inj hr,
    isUnit_restrict_of_same_range _ (kerBasisMatrix_mulVec_injective _) hr.symm⟩

theorem HasOSOSC.hasOSORC {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} (h : P.HasOSOSC xBar yBar) :
    P.HasOSORC xBar yBar := by
  rw [HasOSORC, isUnit_iff_forall_mulVec_eq_zero]
  let N := kerBasisMatrix (P.outerConstraintMat xBar)
  intro c hc
  have hquad : (N *ᵥ c) ⬝ᵥ (P.reducedHessian yBar *ᵥ (N *ᵥ c)) = 0 := by
    rw [← dotProduct_transpose_mul_mulVec, hc, dotProduct_zero]
  have hmem : N *ᵥ c ∈ P.tangentO xBar := by
    rw [tangentO, ← range_kerBasisMatrix_mulVecLin]; exact ⟨c, rfl⟩
  by_contra hc0
  exact (h (N *ᵥ c) hmem
    (fun hz ↦ hc0 (kerBasisMatrix_mulVec_injective _ (hz.trans (Matrix.mulVec_zero N).symm)))).ne'
    hquad

end Jacobians

/-! ### 4. Inner and Outer Non-Degeneracy, Lemma 2.14, Remark 2.15, and Theorem 2.16 -/

section NonDegeneracy
variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

theorem isUnit_innerBlockMat_iff_hasILICQ_hasISOSC {yBar : Fin m → ℝ} :
    IsUnit (P.innerBlockMat yBar) ↔ P.HasILICQ yBar ∧ P.HasISOSC yBar := by
  have hS := isUnit_saddleBlock_iff P.Q22_isSymm.neg (P.innerConstraintMat yBar)
    (kerBasisMatrix_mulVec_injective _) (range_kerBasisMatrix_mulVecLin _)
  change IsUnit (P.innerBlockMat yBar) ↔ _ at hS
  rw [hS, ← P.hasILICQ_iff_innerConstraintMat_rank,
    ← P.hasISOSC_iff_isUnit_restricted (kerBasisMatrix_mulVec_injective _)
      (range_kerBasisMatrix_mulVecLin _)]

theorem isUnit_innerBlockMat_of_hasILICQ_of_hasISOSC {yBar : Fin m → ℝ}
    (hILICQ : P.HasILICQ yBar) (hISOSC : P.HasISOSC yBar) :
    IsUnit (P.innerBlockMat yBar) :=
  P.isUnit_innerBlockMat_iff_hasILICQ_hasISOSC.mpr ⟨hILICQ, hISOSC⟩

/-- Inner non-degeneracy of `(ȳ, λ̄_I, s̄_I)` at `x̄`: `InnerKKT`, `(ILICQ)`, `(ISCS)`, and
`(ISOSC)` (§2.3). -/
def IsInnerNonDegenerate (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (lamI : Fin q → ℝ)
    (sI : Fin m → ℝ) : Prop :=
  P.InnerKKT xBar yBar lamI sI ∧ P.HasILICQ yBar ∧ HasInnerStrictCompl yBar sI ∧ P.HasISOSC yBar

theorem isInnerNonDegenerate_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ}
    {sI : Fin m → ℝ} :
    P.IsInnerNonDegenerate xBar yBar lamI sI ↔
      P.InnerKKT xBar yBar lamI sI ∧ P.HasILICQ yBar ∧ HasInnerStrictCompl yBar sI ∧
        P.HasISOSC yBar := Iff.rfl

private lemma fromBlocks_mulVec_elim {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (u : γ → ℝ) (v : δ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v = Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  rw [Matrix.fromBlocks_mulVec]; rfl

private lemma dPhiI_mulVec_elim (yBar sI dy ds : Fin m → ℝ) (dlam : Fin q → ℝ) :
    P.dPhiI yBar sI *ᵥ Sum.elim dy (Sum.elim dlam ds) =
      Sum.elim (-P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlam + ds))
        (Sum.elim (P.BI *ᵥ dy) (fun j ↦ sI j * dy j + yBar j * ds j)) := by
  rw [dPhiI, fromBlocks_mulVec_elim, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec,
    Matrix.fromRows_mulVec, fromBlocks_mulVec_elim]
  ext (j | i | j)
  · rfl
  · simp [Matrix.zero_mulVec]
  · simp [Matrix.zero_mulVec, Matrix.mulVec_diagonal]

private lemma innerBlockMat_mulVec_elim (yBar dy : Fin m → ℝ) (dlam : Fin q → ℝ)
    (du : ↥(activeY yBar) → ℝ) :
    P.innerBlockMat yBar *ᵥ Sum.elim dy (Sum.elim dlam du) =
      Sum.elim (-P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlam + (activeYMat yBar)ᵀ *ᵥ du))
        (Sum.elim (P.BI *ᵥ dy) (activeYMat yBar *ᵥ dy)) := by
  rw [innerBlockMat, innerConstraintMat, fromBlocks_mulVec_elim, Matrix.transpose_fromRows,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, Matrix.zero_mulVec, add_zero]

theorem isUnit_dPhiI_iff_hasInnerStrictCompl_and_isUnit_innerBlockMat {yBar sI : Fin m → ℝ}
    (hy : ∀ j, 0 ≤ yBar j) (hs : ∀ j, 0 ≤ sI j) (hcomp : ∀ j, yBar j * sI j = 0) :
    IsUnit (P.dPhiI yBar sI) ↔ HasInnerStrictCompl yBar sI ∧ IsUnit (P.innerBlockMat yBar) := by
  constructor
  · intro hD
    have hSC : HasInnerStrictCompl yBar sI := fun j₀ ↦ by
      by_contra hle
      have hy0 : yBar j₀ = 0 := by linarith [hy j₀, hs j₀]
      have hs0 : sI j₀ = 0 := by linarith [hy j₀, hs j₀]
      have hDT : IsUnit (P.dPhiI yBar sI)ᵀ := by simpa [Matrix.isUnit_iff_isUnit_det] using hD
      let e : (Fin m ⊕ Fin q ⊕ Fin m) → ℝ := Sum.elim 0 (Sum.elim 0 (Pi.single j₀ 1))
      have he0 : (P.dPhiI yBar sI)ᵀ *ᵥ e = 0 := by
        ext (j | i | j)
        · by_cases hj : j = j₀
          · subst hj
            simp [dPhiI, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromRows,
              Matrix.mulVec_single, hs0]
          · simp [hj, dPhiI, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromRows,
              Matrix.mulVec_single]
        · simp [dPhiI, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromCols]
        · by_cases hj : j = j₀
          · subst hj
            simp [dPhiI, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromCols,
              Matrix.mulVec_single, hy0]
          · simp [hj, dPhiI, Matrix.fromBlocks_transpose, e, Matrix.transpose_fromCols,
              Matrix.mulVec_single]
      simpa [e] using congrFun ((isUnit_iff_forall_mulVec_eq_zero _).mp hDT e he0)
        (Sum.inr (Sum.inr j₀))
    refine ⟨hSC, ?_⟩
    rw [isUnit_iff_forall_mulVec_eq_zero]
    intro w hw
    let dy := w ∘ Sum.inl
    let dlam : Fin q → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
    let du : ↥(activeY yBar) → ℝ := fun j ↦ w (Sum.inr (Sum.inr j))
    have hw_eq : w = Sum.elim dy (Sum.elim dlam du) := by ext (j | i | j) <;> rfl
    rw [hw_eq, P.innerBlockMat_mulVec_elim] at hw
    have h1 : -P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlam + (activeYMat yBar)ᵀ *ᵥ du) = 0 :=
      funext fun j ↦ congrFun hw (Sum.inl j)
    have h2 : P.BI *ᵥ dy = 0 := funext fun i ↦ congrFun hw (Sum.inr (Sum.inl i))
    have h3 : ∀ j ∈ activeY yBar, dy j = 0 := fun j hj ↦ by
      simpa [activeYMat_mulVec] using congrFun hw (Sum.inr (Sum.inr ⟨j, hj⟩))
    have hDw : P.dPhiI yBar sI *ᵥ Sum.elim dy (Sum.elim dlam ((activeYMat yBar)ᵀ *ᵥ du)) = 0 := by
      rw [P.dPhiI_mulVec_elim, h1, h2]; ext (j | i | j)
      · rfl
      · rfl
      · exact compl_row_zero_of_active (activeYMat_transpose_mulVec yBar)
          (fun _ ↦ mem_activeY_iff) hcomp du h3 j
    have hz := (isUnit_iff_forall_mulVec_eq_zero _).mp hD _ hDw
    ext (j | i | j)
    · exact congrFun hz (Sum.inl j)
    · exact congrFun hz (Sum.inr (Sum.inl i))
    · simpa [activeYMat_transpose_mulVec, j.2] using congrFun hz (Sum.inr (Sum.inr j.1))
  · rintro ⟨hSC, hK22⟩
    rw [isUnit_iff_forall_mulVec_eq_zero]; intro z hz
    let dy := z ∘ Sum.inl
    let dlam : Fin q → ℝ := fun i ↦ z (Sum.inr (Sum.inl i))
    let ds : Fin m → ℝ := fun j ↦ z (Sum.inr (Sum.inr j))
    have hz_eq : z = Sum.elim dy (Sum.elim dlam ds) := by ext (j | i | j) <;> rfl
    rw [hz_eq, P.dPhiI_mulVec_elim] at hz
    obtain ⟨hdy_act, hds_eq⟩ := active_vanish_of_compl_row (activeYMat_transpose_mulVec yBar)
      (fun _ ↦ mem_activeY_iff) hcomp hSC (fun j ↦ congrFun hz (Sum.inr (Sum.inr j)))
    have hKw : P.innerBlockMat yBar *ᵥ Sum.elim dy (Sum.elim dlam (fun j ↦ ds j.1)) = 0 := by
      rw [P.innerBlockMat_mulVec_elim, hds_eq]; ext (j | i | j)
      · exact congrFun hz (Sum.inl j)
      · exact congrFun hz (Sum.inr (Sum.inl i))
      · simp [hdy_act j.1 j.2]
    have hwz := (isUnit_iff_forall_mulVec_eq_zero _).mp hK22 _ hKw
    ext (j | i | j)
    · exact congrFun hwz (Sum.inl j)
    · exact congrFun hwz (Sum.inr (Sum.inl i))
    · by_cases hj : j ∈ activeY yBar
      · exact congrFun hwz (Sum.inr (Sum.inr ⟨j, hj⟩))
      · simpa [activeYMat_transpose_mulVec, hj] using congrFun hds_eq.symm j

/-- **Lemma 2.14 (`lem:ynd`)**: at an inner KKT tuple `(x̄, ȳ, λ̄_I, s̄_I)`, `ȳ` is inner
non-degenerate iff `D_{(y, λ_I, s_I)} Φ_I(x̄, ȳ, λ̄_I, s̄_I)` is non-singular. -/
theorem isUnit_dPhiI_iff_isInnerNonDegenerate {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI) :
    IsUnit (P.dPhiI yBar sI) ↔ P.IsInnerNonDegenerate xBar yBar lamI sI := by
  rw [P.isUnit_dPhiI_iff_hasInnerStrictCompl_and_isUnit_innerBlockMat hkkt.1.2 hkkt.2.1
    hkkt.2.2.1, P.isUnit_innerBlockMat_iff_hasILICQ_hasISOSC, IsInnerNonDegenerate]
  tauto

/-- **Remark 2.15 (`rem:innerlinear`)**: when the inner problem is linear (`Q22 = 0`), inner
non-degeneracy forces `T(ȳ, Y(x̄)) = {0}`, `|I_{ȳ}| = m - q`, and `s_I > 0` on `I_{ȳ}`. -/
theorem innerLinear_nondegenerate_properties {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hQ22 : P.Q22 = 0)
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI) :
    P.tangentI yBar = ⊥ ∧ (activeY yBar).card = m - q ∧ ∀ j ∈ activeY yBar, 0 < sI j := by
  have htan : P.tangentI yBar = ⊥ := by
    rw [eq_bot_iff]; intro η hη; rw [Submodule.mem_bot]
    by_contra hne; have hlt := hInn.2.2.2 η hη hne; simp [hQ22] at hlt
  have hnull : (P.innerConstraintMat yBar).nullity = 0 := by
    rw [Matrix.nullity_def, show LinearMap.ker (P.innerConstraintMat yBar).mulVecLin =
      P.tangentI yBar from rfl, htan, finrank_bot]
  have hrk : (P.innerConstraintMat yBar).rank = m := by
    have h := (P.innerConstraintMat yBar).rank_add_nullity
    rw [hnull, add_zero, Fintype.card_fin] at h; exact h
  have hcard : (activeY yBar).card = m - q := by
    have hL := P.hasILICQ_iff_innerConstraintMat_rank.mp hInn.2.1
    rw [hrk, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hL; omega
  exact ⟨htan, hcard, fun j hj ↦ by have hy0 := mem_activeY_iff.mp hj; linarith [hInn.2.2.1 j]⟩

/-- Non-degenerate joint KKT tuple `(x̄, ȳ, λ̄_O, λ̄_I, s̄_O, s̄_I)` (`def:ndstat`). -/
def IsNonDegenerateStationaryTuple (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (lamO : Fin p → ℝ) (lamI : Fin q → ℝ) (sO : Fin n → ℝ) (sI : Fin m → ℝ) : Prop :=
  yBar ∈ P.innerOptSet xBar ∧ P.JointKKT xBar yBar lamO sO lamI sI ∧
    IsUnit (P.dPhi xBar sO yBar sI)

theorem isNonDegenerateStationaryTuple_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamO : Fin p → ℝ} {lamI : Fin q → ℝ} {sO : Fin n → ℝ} {sI : Fin m → ℝ} :
    P.IsNonDegenerateStationaryTuple xBar yBar lamO lamI sO sI ↔
      yBar ∈ P.innerOptSet xBar ∧ P.JointKKT xBar yBar lamO sO lamI sI ∧
        IsUnit (P.dPhi xBar sO yBar sI) := Iff.rfl

/-- **Definition 2.11 (`def:ndstat`)**: `x̄` with `ȳ ∈ S(x̄)` is a non-degenerate stationary point
if `(x̄, ȳ)` is stationary and multipliers exist making `DΦ` non-singular. -/
def IsNonDegenerateStationary (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) : Prop :=
  P.IsStationaryWith xBar yBar ∧
    ∃ lamO sO lamI sI, P.IsNonDegenerateStationaryTuple xBar yBar lamO lamI sO sI

theorem isNonDegenerateStationary_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} :
    P.IsNonDegenerateStationary xBar yBar ↔
      P.IsStationaryWith xBar yBar ∧
        ∃ lamO sO lamI sI, P.IsNonDegenerateStationaryTuple xBar yBar lamO lamI sO sI := Iff.rfl

/-- **Definition 2.15 (`def:outernd`)**: outer non-degeneracy `(OLICQ)`, `(OSCS)`, `(OSORC)`. -/
def IsOuterNonDegenerate (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sO : Fin n → ℝ) : Prop :=
  P.HasOLICQ xBar ∧ HasOuterStrictCompl xBar sO ∧ P.HasOSORC xBar yBar

theorem isOuterNonDegenerate_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {sO : Fin n → ℝ} :
    P.IsOuterNonDegenerate xBar yBar sO ↔
      P.HasOLICQ xBar ∧ HasOuterStrictCompl xBar sO ∧ P.HasOSORC xBar yBar := Iff.rfl

/-- **Definition 2.15 (`def:outernd`)**: non-degenerate local minimal point `(OLICQ)`, `(OSCS)`,
`(OSOSC)`. -/
def IsNonDegenerateLocalMinimalPt (xBar : Fin n → ℝ) (yBar : Fin m → ℝ) (sO : Fin n → ℝ) : Prop :=
  P.HasOLICQ xBar ∧ HasOuterStrictCompl xBar sO ∧ P.HasOSOSC xBar yBar

theorem isNonDegenerateLocalMinimalPt_iff {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {sO : Fin n → ℝ} :
    P.IsNonDegenerateLocalMinimalPt xBar yBar sO ↔
      P.HasOLICQ xBar ∧ HasOuterStrictCompl xBar sO ∧ P.HasOSOSC xBar yBar := Iff.rfl

theorem IsNonDegenerateLocalMinimalPt.isOuterNonDegenerate {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {sO : Fin n → ℝ} (h : P.IsNonDegenerateLocalMinimalPt xBar yBar sO) :
    P.IsOuterNonDegenerate xBar yBar sO :=
  ⟨h.1, h.2.1, h.2.2.hasOSORC⟩

private lemma dPhi_mulVec_elim (xBar sO : Fin n → ℝ) (yBar sI : Fin m → ℝ)
    (dx dsO : Fin n → ℝ) (dlamO : Fin p → ℝ) (dy dsI : Fin m → ℝ) (dlamI : Fin q → ℝ) :
    P.dPhi xBar sO yBar sI *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO dsO)) (Sum.elim dy (Sum.elim dlamI dsI)) =
      Sum.elim
        (Sum.elim (P.Q11 *ᵥ dx + (P.AOᵀ *ᵥ dlamO + (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ dsO) +
            (P.Q12 *ᵥ dy + (P.AIᵀ *ᵥ dlamI + (0 : Matrix (Fin n) (Fin m) ℝ) *ᵥ dsI)))
          (Sum.elim (P.AO *ᵥ dx) (fun i ↦ sO i * dx i + xBar i * dsO i)))
        (Sum.elim (P.Q12ᵀ *ᵥ dx + (-P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlamI + dsI)))
          (Sum.elim (P.AI *ᵥ dx + P.BI *ᵥ dy) (fun j ↦ sI j * dy j + yBar j * dsI j))) := by
  rw [dPhi, fromBlocks_mulVec_elim, dPhiO, fromBlocks_mulVec_elim, dPhiCoupling,
    fromBlocks_mulVec_elim, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
    Matrix.transpose_zero, fromBlocks_mulVec_elim, P.dPhiI_mulVec_elim,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec,
    fromBlocks_mulVec_elim]
  ext ((i | i | i) | (j | j | j)) <;>
    simp [Matrix.transpose_zero, Matrix.zero_mulVec, Matrix.mulVec_diagonal, Matrix.fromRows_mulVec]

private lemma fullBlockMat_mulVec_elim (xBar : Fin n → ℝ) (yBar : Fin m → ℝ)
    (dx : Fin n → ℝ) (dlamO : Fin p → ℝ) (duO : ↥(activeX xBar) → ℝ)
    (dy : Fin m → ℝ) (dlamI : Fin q → ℝ) (duI : ↥(activeY yBar) → ℝ) :
    P.fullBlockMat xBar yBar *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO duO)) (Sum.elim dy (Sum.elim dlamI duI)) =
      Sum.elim
        (Sum.elim (P.Q11 *ᵥ dx + (P.AOᵀ *ᵥ dlamO + -(activeXMat xBar)ᵀ *ᵥ duO) +
            (P.Q12 *ᵥ dy + (P.AIᵀ *ᵥ dlamI + (0 : Matrix (Fin n) ↥(activeY yBar) ℝ) *ᵥ duI)))
          (Sum.elim (P.AO *ᵥ dx) (-activeXMat xBar *ᵥ dx)))
        (Sum.elim (P.Q12ᵀ *ᵥ dx + (-P.Q22 *ᵥ dy + (P.BIᵀ *ᵥ dlamI + (activeYMat yBar)ᵀ *ᵥ duI)))
          (Sum.elim (P.AI *ᵥ dx + P.BI *ᵥ dy) (activeYMat yBar *ᵥ dy))) := by
  rw [fullBlockMat, fromBlocks_mulVec_elim, outerBlockMat, outerSignedConstraintMat,
    fromBlocks_mulVec_elim, Matrix.transpose_fromRows, Matrix.transpose_neg,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, couplingBlock, fromBlocks_mulVec_elim,
    Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, Matrix.transpose_zero,
    fromBlocks_mulVec_elim, P.innerBlockMat_mulVec_elim, Matrix.fromCols_mulVec_sumElim,
    Matrix.transpose_zero, Matrix.transpose_transpose, Matrix.fromRows_mulVec]
  ext ((i | i | i) | (j | j | j)) <;> simp [Matrix.zero_mulVec]

private lemma isUnit_dPhi_iff_strictCompl_and_isUnit_fullBlockMat {xBar sO : Fin n → ℝ}
    {yBar sI : Fin m → ℝ} (hx : ∀ i, 0 ≤ xBar i) (hsO : ∀ i, 0 ≤ sO i)
    (hcO : ∀ i, xBar i * sO i = 0) (hy : ∀ j, 0 ≤ yBar j) (hsI : ∀ j, 0 ≤ sI j)
    (hcI : ∀ j, yBar j * sI j = 0) :
    IsUnit (P.dPhi xBar sO yBar sI) ↔
      HasOuterStrictCompl xBar sO ∧ HasInnerStrictCompl yBar sI ∧
        IsUnit (P.fullBlockMat xBar yBar) := by
  constructor
  · intro hD
    have hDT : IsUnit (P.dPhi xBar sO yBar sI)ᵀ := by simpa [Matrix.isUnit_iff_isUnit_det] using hD
    have hOSC : HasOuterStrictCompl xBar sO := fun i₀ ↦ by
      by_contra hle
      have hx0 : xBar i₀ = 0 := by linarith [hx i₀, hsO i₀]
      have hs0 : sO i₀ = 0 := by linarith [hx i₀, hsO i₀]
      let e : ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m)) → ℝ :=
        Sum.elim (Sum.elim 0 (Sum.elim 0 (Pi.single i₀ 1))) 0
      have he0 : (P.dPhi xBar sO yBar sI)ᵀ *ᵥ e = 0 := by
        ext ((i | i | i) | (j | j | j))
        · by_cases hi : i = i₀
          · subst hi
            simp [dPhi, dPhiO, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
              Matrix.mulVec_single, e, hs0]
          · simp [hi, dPhi, dPhiO, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
              Matrix.mulVec_single, e]
        · simp [dPhi, dPhiO, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · by_cases hi : i = i₀
          · subst hi
            simp [dPhi, dPhiO, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
              Matrix.mulVec_single, e, hx0]
          · simp [hi, dPhi, dPhiO, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
              Matrix.mulVec_single, e]
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, e]
      simpa [e] using congrFun ((isUnit_iff_forall_mulVec_eq_zero _).mp hDT e he0)
        (Sum.inl (Sum.inr (Sum.inr i₀)))
    have hISC : HasInnerStrictCompl yBar sI := fun j₀ ↦ by
      by_contra hle
      have hy0 : yBar j₀ = 0 := by linarith [hy j₀, hsI j₀]
      have hs0 : sI j₀ = 0 := by linarith [hy j₀, hsI j₀]
      let e : ((Fin n ⊕ Fin p ⊕ Fin n) ⊕ (Fin m ⊕ Fin q ⊕ Fin m)) → ℝ :=
        Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Pi.single j₀ 1)))
      have he0 : (P.dPhi xBar sO yBar sI)ᵀ *ᵥ e = 0 := by
        ext ((i | i | i) | (j | j | j))
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · simp [dPhi, dPhiCoupling, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · by_cases hj : j = j₀
          · subst hj
            simp [dPhi, dPhiI, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
              Matrix.mulVec_single, e, hs0]
          · simp [hj, dPhi, dPhiI, Matrix.fromBlocks_transpose, Matrix.transpose_fromRows,
              Matrix.mulVec_single, e]
        · simp [dPhi, dPhiI, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols, e]
        · by_cases hj : j = j₀
          · subst hj
            simp [dPhi, dPhiI, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
              Matrix.mulVec_single, e, hy0]
          · simp [hj, dPhi, dPhiI, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
              Matrix.mulVec_single, e]
      simpa [e] using congrFun ((isUnit_iff_forall_mulVec_eq_zero _).mp hDT e he0)
        (Sum.inr (Sum.inr (Sum.inr j₀)))
    refine ⟨hOSC, hISC, ?_⟩
    rw [isUnit_iff_forall_mulVec_eq_zero]; intro w hw
    let dx := fun i ↦ w (Sum.inl (Sum.inl i))
    let dlamO := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
    let duO := fun i ↦ w (Sum.inl (Sum.inr (Sum.inr i)))
    let dy := fun j ↦ w (Sum.inr (Sum.inl j))
    let dlamI := fun j ↦ w (Sum.inr (Sum.inr (Sum.inl j)))
    let duI := fun j ↦ w (Sum.inr (Sum.inr (Sum.inr j)))
    have hw_eq : w = Sum.elim (Sum.elim dx (Sum.elim dlamO duO))
        (Sum.elim dy (Sum.elim dlamI duI)) := by ext ((i | i | i) | (j | j | j)) <;> rfl
    rw [hw_eq, P.fullBlockMat_mulVec_elim] at hw
    have hdx : ∀ i ∈ activeX xBar, dx i = 0 := fun i hi ↦ by
      simpa [Matrix.neg_mulVec, activeXMat_mulVec] using
        congrFun hw (Sum.inl (Sum.inr (Sum.inr ⟨i, hi⟩)))
    have hdy : ∀ j ∈ activeY yBar, dy j = 0 := fun j hj ↦ by
      simpa [activeYMat_mulVec] using congrFun hw (Sum.inr (Sum.inr (Sum.inr ⟨j, hj⟩)))
    have hDv : P.dPhi xBar sO yBar sI *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO ((activeXMat xBar)ᵀ *ᵥ duO)))
          (Sum.elim dy (Sum.elim dlamI ((activeYMat yBar)ᵀ *ᵥ duI))) = 0 := by
      rw [P.dPhi_mulVec_elim]; ext ((i | i | i) | (j | j | j))
      · simpa [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.transpose_neg] using
          congrFun hw (Sum.inl (Sum.inl i))
      · exact congrFun hw (Sum.inl (Sum.inr (Sum.inl i)))
      · exact compl_row_zero_of_active (activeXMat_transpose_mulVec xBar)
          (fun _ ↦ mem_activeX_iff) hcO duO hdx i
      · exact congrFun hw (Sum.inr (Sum.inl j))
      · exact congrFun hw (Sum.inr (Sum.inr (Sum.inl j)))
      · exact compl_row_zero_of_active (activeYMat_transpose_mulVec yBar)
          (fun _ ↦ mem_activeY_iff) hcI duI hdy j
    have hz := (isUnit_iff_forall_mulVec_eq_zero _).mp hD _ hDv
    ext ((i | i | i) | (j | j | j))
    · exact congrFun hz (Sum.inl (Sum.inl i))
    · exact congrFun hz (Sum.inl (Sum.inr (Sum.inl i)))
    · simpa [activeXMat_transpose_mulVec, i.2] using congrFun hz (Sum.inl (Sum.inr (Sum.inr i.1)))
    · exact congrFun hz (Sum.inr (Sum.inl j))
    · exact congrFun hz (Sum.inr (Sum.inr (Sum.inl j)))
    · simpa [activeYMat_transpose_mulVec, j.2] using congrFun hz (Sum.inr (Sum.inr (Sum.inr j.1)))
  · rintro ⟨hOSC, hISC, hK⟩
    rw [isUnit_iff_forall_mulVec_eq_zero]; intro v hv
    let dx := fun i ↦ v (Sum.inl (Sum.inl i))
    let dlamO := fun i ↦ v (Sum.inl (Sum.inr (Sum.inl i)))
    let dsO := fun i ↦ v (Sum.inl (Sum.inr (Sum.inr i)))
    let dy := fun j ↦ v (Sum.inr (Sum.inl j))
    let dlamI := fun j ↦ v (Sum.inr (Sum.inr (Sum.inl j)))
    let dsI := fun j ↦ v (Sum.inr (Sum.inr (Sum.inr j)))
    have hv_eq : v = Sum.elim (Sum.elim dx (Sum.elim dlamO dsO))
        (Sum.elim dy (Sum.elim dlamI dsI)) := by ext ((i | i | i) | (j | j | j)) <;> rfl
    rw [hv_eq, P.dPhi_mulVec_elim] at hv
    obtain ⟨hdx_act, hdsO_eq⟩ := active_vanish_of_compl_row (activeXMat_transpose_mulVec xBar)
      (fun _ ↦ mem_activeX_iff) hcO hOSC (fun i ↦ congrFun hv (Sum.inl (Sum.inr (Sum.inr i))))
    obtain ⟨hdy_act, hdsI_eq⟩ := active_vanish_of_compl_row (activeYMat_transpose_mulVec yBar)
      (fun _ ↦ mem_activeY_iff) hcI hISC (fun j ↦ congrFun hv (Sum.inr (Sum.inr (Sum.inr j))))
    have hKw : P.fullBlockMat xBar yBar *ᵥ
        Sum.elim (Sum.elim dx (Sum.elim dlamO (fun i ↦ dsO i.1)))
          (Sum.elim dy (Sum.elim dlamI (fun j ↦ dsI j.1))) = 0 := by
      rw [P.fullBlockMat_mulVec_elim, Matrix.neg_mulVec, hdsO_eq, hdsI_eq]
      ext ((i | i | i) | (j | j | j))
      · simpa [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.transpose_neg] using
          congrFun hv (Sum.inl (Sum.inl i))
      · exact congrFun hv (Sum.inl (Sum.inr (Sum.inl i)))
      · simp [Matrix.neg_mulVec, hdx_act i.1 i.2]
      · exact congrFun hv (Sum.inr (Sum.inl j))
      · exact congrFun hv (Sum.inr (Sum.inr (Sum.inl j)))
      · simp [hdy_act j.1 j.2]
    have hwz := (isUnit_iff_forall_mulVec_eq_zero _).mp hK _ hKw
    ext ((i | i | i) | (j | j | j))
    · exact congrFun hwz (Sum.inl (Sum.inl i))
    · exact congrFun hwz (Sum.inl (Sum.inr (Sum.inl i)))
    · by_cases hi : i ∈ activeX xBar
      · exact congrFun hwz (Sum.inl (Sum.inr (Sum.inr ⟨i, hi⟩)))
      · simpa [activeXMat_transpose_mulVec, hi] using congrFun hdsO_eq.symm i
    · exact congrFun hwz (Sum.inr (Sum.inl j))
    · exact congrFun hwz (Sum.inr (Sum.inr (Sum.inl j)))
    · by_cases hj : j ∈ activeY yBar
      · exact congrFun hwz (Sum.inr (Sum.inr (Sum.inr ⟨j, hj⟩)))
      · simpa [activeYMat_transpose_mulVec, hj] using congrFun hdsI_eq.symm j

theorem isUnit_fullBlockMat_iff_hasOLICQ_and_hasOSORC {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    (hK22 : IsUnit (P.innerBlockMat yBar)) :
    IsUnit (P.fullBlockMat xBar yBar) ↔ P.HasOLICQ xBar ∧ P.HasOSORC xBar yBar := by
  have hK22det : IsUnit (P.innerBlockMat yBar).det := (Matrix.isUnit_iff_isUnit_det _).mp hK22
  have hB : P.couplingBlock xBar yBar * (P.innerBlockMat yBar)⁻¹ * P.innerBlockMat yBar =
      P.couplingBlock xBar yBar := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK22det, Matrix.mul_one]
  have hdet := Matrix.det_fromBlocks_of_mul_eq_left₂₂ (P.outerBlockMat xBar)
    (P.couplingBlock xBar yBar)ᵀ hB
  have hschur : IsUnit (P.fullBlockMat xBar yBar) ↔
      IsUnit (Matrix.fromBlocks (P.reducedHessian yBar) (P.outerSignedConstraintMat xBar)ᵀ
        (P.outerSignedConstraintMat xBar) 0) := by
    rw [← P.schurComplement_fullBlockMat xBar yBar, Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_iff_isUnit_det]
    change IsUnit (Matrix.fromBlocks (P.outerBlockMat xBar) (P.couplingBlock xBar yBar)
      (P.couplingBlock xBar yBar)ᵀ (P.innerBlockMat yBar)).det ↔ _
    rw [hdet, IsUnit.mul_iff, and_iff_right hK22det]
  have hS := isUnit_saddleBlock_iff (P.reducedHessian_isSymm yBar) (P.outerSignedConstraintMat xBar)
    (kerBasisMatrix_mulVec_injective (P.outerConstraintMat xBar))
    ((range_kerBasisMatrix_mulVecLin _).trans
      (P.ker_outerSignedConstraintMat_eq_tangentO xBar).symm)
  rw [hschur, hS, ← P.hasOLICQ_iff_outerSignedConstraintMat_rank]; rfl

/-- **Theorem 2.16 (`the:ndstat`)**: for an inner non-degenerate point `ȳ ∈ S(x̄)`, `x̄` is a
non-degenerate stationary point iff `x̄` is stationary and outer non-degenerate. -/
theorem isNonDegenerateStationary_iff_isStationaryWith_and_isOuterNonDegenerate
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hInn : P.IsInnerNonDegenerate xBar yBar lamI sI) :
    P.IsNonDegenerateStationary xBar yBar ↔
      P.IsStationaryWith xBar yBar ∧
        ∃ lamO sO, P.OuterKKT xBar yBar lamO sO lamI ∧ P.IsOuterNonDegenerate xBar yBar sO := by
  have hK22 : IsUnit (P.innerBlockMat yBar) :=
    P.isUnit_innerBlockMat_of_hasILICQ_of_hasISOSC hInn.2.1 hInn.2.2.2
  constructor
  · rintro ⟨hStat, lamO, sO, lamI', sI', -, hJ, hD⟩
    obtain ⟨rfl, rfl⟩ := P.unique_inner_multipliers_of_hasILICQ hInn.2.1 hInn.1 hJ.2
    have hD' := (P.isUnit_dPhi_iff_strictCompl_and_isUnit_fullBlockMat hJ.1.1.2 hJ.1.2.1
      hJ.1.2.2.1 hJ.2.1.2 hJ.2.2.1 hJ.2.2.2.1).mp hD
    have hOut := (P.isUnit_fullBlockMat_iff_hasOLICQ_and_hasOSORC hK22).mp hD'.2.2
    exact ⟨hStat, lamO, sO, hJ.1, hOut.1, hD'.1, hOut.2⟩
  · rintro ⟨hStat, lamO, sO, hOut, hOND⟩
    refine ⟨hStat, lamO, sO, lamI, sI, P.mem_innerOptSet_of_innerKKT hInn.1, ⟨hOut, hInn.1⟩, ?_⟩
    rw [P.isUnit_dPhi_iff_strictCompl_and_isUnit_fullBlockMat hOut.1.2 hOut.2.1 hOut.2.2.1
      hInn.1.1.2 hInn.1.2.1 hInn.1.2.2.1, P.isUnit_fullBlockMat_iff_hasOLICQ_and_hasOSORC hK22]
    exact ⟨hOND.2.1, hInn.2.2.1, hOND.1, hOND.2.2⟩

end NonDegeneracy

/-! ### 5. Running Example Non-Degeneracy (Example 2.17) -/

section RunningExampleND

private lemma runningExample_Q11 (d : ℝ) : (runningExample d).Q11 = !![1, 0; 0, 0] := rfl
private lemma runningExample_Q22 (d : ℝ) :
    (runningExample d).Q22 = !![4 / 3, 0, 0; 0, 0, 0; 0, 0, 0] := rfl
private lemma runningExample_Q12 (d : ℝ) : (runningExample d).Q12 = 0 := rfl
private lemma runningExample_cx (d : ℝ) : (runningExample d).cx = ![-d, 0] := rfl
private lemma runningExample_cy (d : ℝ) : (runningExample d).cy = ![8 / 3, 0, 0] := rfl
private lemma runningExample_AO (d : ℝ) : (runningExample d).AO = !![1, 1] := rfl
private lemma runningExample_bO (d : ℝ) : (runningExample d).bO = fun _ ↦ 4 := rfl
private lemma runningExample_AI (d : ℝ) : (runningExample d).AI = !![1, 0; -1, 0] := rfl
private lemma runningExample_BI (d : ℝ) : (runningExample d).BI = !![-1, 1, 0; 1, 0, 1] := rfl
private lemma runningExample_bI (d : ℝ) : (runningExample d).bI = ![0, 1] := rfl

theorem runningExample_activeX : activeX (![4, 0] : Fin 2 → ℝ) = {1} := by
  ext i; fin_cases i <;> simp

theorem runningExample_activeY : activeY (![4, 0, 1] : Fin 3 → ℝ) = {1} := by
  ext j; fin_cases j <;> simp

theorem runningExample_tangentO_eq_bot (delta : ℝ) :
    (runningExample delta).tangentO ![4, 0] = ⊥ := by
  rw [eq_bot_iff]; intro d hd; rw [mem_tangentO_iff] at hd
  have hA := congrFun hd.1 0; have h1 := hd.2 1 (by simp); rw [runningExample_AO] at hA
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, Pi.zero_apply] at hA h1
  ext i; fin_cases i
  · simp; linarith
  · simpa using h1

theorem runningExample_tangentI_eq_bot (delta : ℝ) :
    (runningExample delta).tangentI ![4, 0, 1] = ⊥ := by
  rw [eq_bot_iff]; intro η hη; rw [mem_tangentI_iff] at hη
  have h0 := congrFun hη.1 0; have h2 := congrFun hη.1 1; have h1 := hη.2 1 (by simp)
  rw [runningExample_BI] at h0 h2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h2 h1
  ext j; fin_cases j
  · simp; linarith
  · simpa using h1
  · simp; linarith

theorem runningExample_hasOLICQ (delta : ℝ) : (runningExample delta).HasOLICQ ![4, 0] := by
  rw [hasOLICQ_iff_mulVec_injective]; intro u₁ u₂ hu
  have h0 : Matrix.fromCols (runningExample delta).AOᵀ (activeXMat ![4, 0])ᵀ *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  rw [Matrix.fromCols_mulVec, runningExample_AO] at h0
  have hi0 := congrFun h0 0; have hi1 := congrFun h0 1
  rw [Pi.add_apply, activeXMat_transpose_mulVec] at hi0 hi1
  rw [dite_eq_right (by simp)] at hi0; rw [dite_eq_left (by simp)] at hi1
  simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Function.comp_apply,
    add_zero] at hi0 hi1
  have huL : ∀ i : Fin 1, (u₁ - u₂) (Sum.inl i) = 0 := fun i ↦ by fin_cases i; exact hi0
  have huR : ∀ i : ↥(activeX (![4, 0] : Fin 2 → ℝ)), (u₁ - u₂) (Sum.inr i) = 0 := fun ⟨i, hi⟩ ↦ by
    rw [mem_activeX_iff] at hi; fin_cases i
    · simp at hi
    · dsimp at *; linarith [huL 0]
  ext (i | i) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR i)]

theorem runningExample_hasILICQ (delta : ℝ) : (runningExample delta).HasILICQ ![4, 0, 1] := by
  rw [hasILICQ_iff_mulVec_injective]; intro u₁ u₂ hu
  have h0 : Matrix.fromCols (runningExample delta).BIᵀ (activeYMat ![4, 0, 1])ᵀ *ᵥ
      (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
  rw [Matrix.fromCols_mulVec, runningExample_BI] at h0
  have hj0 := congrFun h0 0; have hj1 := congrFun h0 1; have hj2 := congrFun h0 2
  rw [Pi.add_apply, activeYMat_transpose_mulVec] at hj0 hj1 hj2
  rw [dite_eq_right (by simp)] at hj0
  rw [dite_eq_left (by simp)] at hj1
  rw [dite_eq_right (by simp)] at hj2
  simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Function.comp_apply, add_zero] at hj0 hj1 hj2
  have huL : ∀ i : Fin 2, (u₁ - u₂) (Sum.inl i) = 0 := fun i ↦ by
    fin_cases i
    · change (u₁ - u₂) (Sum.inl 0) = 0; linarith
    · change (u₁ - u₂) (Sum.inl 1) = 0; linarith
  have huR : ∀ j : ↥(activeY (![4, 0, 1] : Fin 3 → ℝ)), (u₁ - u₂) (Sum.inr j) = 0 :=
    fun ⟨j, hj⟩ ↦ by
      rw [mem_activeY_iff] at hj; fin_cases j
      · simp at hj
      · dsimp at *; linarith [huL 0]
      · simp at hj
  ext (i | j) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR j)]

theorem runningExample_nonDegenerate {delta : ℝ} (hdelta : 4 / 3 < delta) :
    let P := runningExample delta
    P.IsInnerNonDegenerate ![4, 0] ![4, 0, 1] ![-8 / 3, 0] ![0, 8 / 3, 0] ∧
      P.IsOuterNonDegenerate ![4, 0] ![4, 0, 1] ![0, delta - 4 / 3] ∧
      P.IsNonDegenerateLocalMinimalPt ![4, 0] ![4, 0, 1] ![0, delta - 4 / 3] ∧
      P.IsNonDegenerateStationary ![4, 0] ![4, 0, 1] := by
  intro P
  have hInnKKT : P.InnerKKT ![4, 0] ![4, 0, 1] ![-8 / 3, 0] ![0, 8 / 3, 0] := by
    refine ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, funext fun j ↦ ?_⟩
    · rw [runningExample_AI, runningExample_BI, runningExample_bI]
      fin_cases i <;> simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
    · simp only [P, runningExample_Q22, runningExample_Q12, runningExample_cy, runningExample_BI]
      fin_cases j <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Matrix.transpose_apply, Matrix.zero_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  have hOutKKT : P.OuterKKT ![4, 0] ![4, 0, 1] ![delta - 4 / 3] ![0, delta - 4 / 3]
      ![-8 / 3, 0] := by
    refine ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [runningExample_AO, runningExample_bO]; fin_cases i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · fin_cases i <;> norm_num
    · fin_cases i
      · simp
      · simp; linarith
    · fin_cases i <;> norm_num
    · simp only [P, runningExample_Q11, runningExample_Q12, runningExample_cx, runningExample_AI,
        runningExample_AO]
      fin_cases i <;> simp only [Pi.add_apply, Pi.sub_apply, Matrix.transpose_apply,
        Matrix.zero_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  have hISCS : HasInnerStrictCompl ![4, 0, 1] ![0, 8 / 3, 0] := fun j ↦ by
    fin_cases j <;> norm_num
  have hISOSC : P.HasISOSC ![4, 0, 1] := fun η hη hne ↦ by
    rw [runningExample_tangentI_eq_bot, Submodule.mem_bot] at hη; exact (hne hη).elim
  have hOSCS : HasOuterStrictCompl ![4, 0] ![0, delta - 4 / 3] := fun i ↦ by
    fin_cases i
    · simp
    · simp; linarith
  have hOSOSC : P.HasOSOSC ![4, 0] ![4, 0, 1] := fun d hd hne ↦ by
    rw [runningExample_tangentO_eq_bot, Submodule.mem_bot] at hd; exact (hne hd).elim
  have hInn : P.IsInnerNonDegenerate ![4, 0] ![4, 0, 1] ![-8 / 3, 0] ![0, 8 / 3, 0] :=
    ⟨hInnKKT, runningExample_hasILICQ delta, hISCS, hISOSC⟩
  have hLMP : P.IsNonDegenerateLocalMinimalPt ![4, 0] ![4, 0, 1] ![0, delta - 4 / 3] :=
    ⟨runningExample_hasOLICQ delta, hOSCS, hOSOSC⟩
  have hOND := hLMP.isOuterNonDegenerate
  exact ⟨hInn, hOND, hLMP,
    (P.isNonDegenerateStationary_iff_isStationaryWith_and_isOuterNonDegenerate hInn).mpr
      ⟨runningExample_stationary hdelta, ![delta - 4 / 3], ![0, delta - 4 / 3], hOutKKT, hOND⟩⟩

end RunningExampleND

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
