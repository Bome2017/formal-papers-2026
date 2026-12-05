module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NormRank
public import PaperLib.LinearAlgebra.Matrix.RankUltraproduct
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2602_05039.Defs
public import Papers.arxiv_2602_05039.LinearSoficApprox
public import Papers.arxiv_2602_05039.MainTheorem

import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Stability Definitions, Padding, Restriction, and Amplification

This module formalizes the representation-building operators, stability definitions, ultraproduct
lifting equivalence, and Kronecker amplification proposition from Section 6 (`\label{sec:Weak}`,
lines 748–824) of Benjamin Bachner, *Linear sofic representations of amenable algebras*
(`arXiv:2602.05039v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Block-padding, Kronecker amplification, and unit-range restriction**:
   - `nonUnitalAlgHomToLinearMap`: canonical underlying `K`-linear map of a `NonUnitalAlgHom`.
   - `padZeroNonUnitalAlgHom` and `rank_padZeroNonUnitalAlgHom`: zero-padding
     `A →ₙₐ[K] M_m(K)` to `M_n(K)` (`m ≤ n`).
   - `trivGroupAlgHom` and `padTrivGroupAlgHom`: trivial-representation padding preserving
     unitality for group algebras `MonoidAlgebra K Γ →ₐ[K] M_n(K)`.
   - `amplifyPadNonUnitalAlgHom` and `rank_amplifyPadNonUnitalAlgHom`: Kronecker amplification
     `(ψ a ⊗ I_c) ⊕ 0_r` with exact rank formula `c * (ψ a).rank`.
   - `nonUnitalGroupRepToLinearGL`, `nonUnitalGroupRepToGL`,
     `nonUnitalGroupRepToLinearGL_eq_one_iff`, and `rank_nonUnitalGroupRepToGL_sub_one_eq`:
     restriction onto `LinearMap.range (ψ 1).mulVecLin`.
2. **Weak stability, ultraproduct lifting, and rank stability**:
   - `IsWeaklyStable`, `isWeaklyStable_def`, `isWeaklyStable_iff`,
     `isWeaklyStable_iff_forall_lift`.
   - `IsRankStable`, `isRankStable_def`, `IsRankStableOn`, `isRankStableOn_def`,
     `IsRankStable.isRankStableOn`, `isRankStableOn_forall_of_one_mem`.
3. **Amplification proposition (`\label{prop:amplification}`)**:
   - `amplifyPad_isDApprox_of_isDApprox`, `exists_isLinearSoficApprox_of_tendsto_atTop`.

## Main declarations

- `Papers.«arxiv-2602.05039».nonUnitalAlgHomToLinearMap`,
  `Papers.«arxiv-2602.05039».padZeroNonUnitalAlgHom`,
  `Papers.«arxiv-2602.05039».trivGroupAlgHom`, `Papers.«arxiv-2602.05039».padTrivGroupAlgHom`,
  `Papers.«arxiv-2602.05039».amplifyPadNonUnitalAlgHom`,
  `Papers.«arxiv-2602.05039».nonUnitalGroupRepToLinearGL`,
  `Papers.«arxiv-2602.05039».nonUnitalGroupRepToGL`
- `Papers.«arxiv-2602.05039».IsWeaklyStable`,
  `Papers.«arxiv-2602.05039».isWeaklyStable_iff_forall_lift`,
  `Papers.«arxiv-2602.05039».IsRankStable`, `Papers.«arxiv-2602.05039».IsRankStableOn`
- `Papers.«arxiv-2602.05039».amplifyPad_isDApprox_of_isDApprox`,
  `Papers.«arxiv-2602.05039».exists_isLinearSoficApprox_of_tendsto_atTop`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Remark (lines 762–773): `padZeroNonUnitalAlgHom`, `trivGroupAlgHom`, `padTrivGroupAlgHom`.
- Definition and lifting characterization (lines 777–789): `IsWeaklyStable`,
  `isWeaklyStable_iff_forall_lift`.
- Proposition `\label{prop:amplification}` (lines 796–824):
  `exists_isLinearSoficApprox_of_tendsto_atTop`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix
open scoped Kronecker

/-! ### 1. Linear Maps, Padding, Amplification, and Unit-Range Restriction -/

section PaddingAndRestriction

/-- View a `K`-linear non-unital algebra homomorphism `ψ : A →ₙₐ[K] B` as a `K`-linear map
`A →ₗ[K] B`. -/
def nonUnitalAlgHomToLinearMap {K A B : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [NonUnitalNonAssocSemiring B] [Module K B]
    (ψ : A →ₙₐ[K] B) : A →ₗ[K] B where
  toFun := ψ
  map_add' := ψ.map_add
  map_smul' := ψ.map_smul

/-- Definitional unfolding of `nonUnitalAlgHomToLinearMap`. -/
@[simp]
theorem nonUnitalAlgHomToLinearMap_apply {K A B : Type*} [Semiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [NonUnitalNonAssocSemiring B] [Module K B]
    (ψ : A →ₙₐ[K] B) (a : A) : nonUnitalAlgHomToLinearMap ψ a = ψ a :=
  (rfl)

/-- Index equivalence `(Fin m ⊕ Fin (n - m)) ≃ Fin n` for `m ≤ n`. -/
def finPadEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

private def padZeroFromBlocks {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] :
    Matrix α α K →ₙₐ[K] Matrix (α ⊕ β) (α ⊕ β) K where
  toFun M := Matrix.fromBlocks M 0 0 0
  map_zero' := by simp [Matrix.fromBlocks_zero]
  map_add' M₁ M₂ := by simp [Matrix.fromBlocks_add]
  map_smul' r M := by simp [Matrix.fromBlocks_smul]
  map_mul' M₁ M₂ := by simp [Matrix.fromBlocks_multiply]

private def algEquivToNonUnitalAlgHom {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) : A →ₙₐ[R] B :=
  e.toAlgHom.toNonUnitalAlgHom

/-- Pad a non-unital matrix representation `ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K` by zeros
to `Matrix (Fin n) (Fin n) K` when `m ≤ n`. -/
noncomputable def padZeroNonUnitalAlgHom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (hmn : m ≤ n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K) :
    A →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
  ((algEquivToNonUnitalAlgHom (Matrix.reindexAlgEquiv K K (finPadEquiv hmn))).comp
    padZeroFromBlocks).comp ψ

/-- Pointwise evaluation of `padZeroNonUnitalAlgHom`. -/
@[simp]
theorem padZeroNonUnitalAlgHom_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (hmn : m ≤ n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K) (a : A) :
    padZeroNonUnitalAlgHom hmn ψ a =
      Matrix.reindex (finPadEquiv hmn) (finPadEquiv hmn) (Matrix.fromBlocks (ψ a) 0 0 0) :=
  (rfl)

/-- Exact rank preservation under zero-block padding `padZeroNonUnitalAlgHom`. -/
theorem rank_padZeroNonUnitalAlgHom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (hmn : m ≤ n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K) (a : A) :
    (padZeroNonUnitalAlgHom hmn ψ a).rank = (ψ a).rank := by
  rw [padZeroNonUnitalAlgHom_apply, Matrix.rank_reindex, Matrix.rank_fromBlocks_zero,
    Matrix.rank_zero, add_zero]

/-- Trivial `r`-dimensional representation of a group algebra `MonoidAlgebra K Γ`, sending every
`g : Γ` to the identity matrix `1 : Matrix (Fin r) (Fin r) K`. -/
noncomputable def trivGroupAlgHom (K Γ : Type*) [Field K] [Group Γ] (r : ℕ) :
    MonoidAlgebra K Γ →ₐ[K] Matrix (Fin r) (Fin r) K :=
  MonoidAlgebra.lift K (Matrix (Fin r) (Fin r) K) Γ (1 : Γ →* Matrix (Fin r) (Fin r) K)

/-- `trivGroupAlgHom` maps `MonoidAlgebra.of K Γ g` to `1`. -/
theorem trivGroupAlgHom_of (K Γ : Type*) [Field K] [Group Γ] (r : ℕ) (g : Γ) :
    trivGroupAlgHom K Γ r (MonoidAlgebra.of K Γ g) = 1 := by
  simp [trivGroupAlgHom]

/-- Pad a unital group-algebra representation `ψ : MonoidAlgebra K Γ →ₐ[K] Matrix (Fin m) (Fin m) K`
with `n - m` copies of the trivial representation, preserving unitality (`MonoidAlgebra K Γ →ₐ[K]
Matrix (Fin n) (Fin n) K`). -/
noncomputable def padTrivGroupAlgHom {K Γ : Type*} [Field K] [Group Γ] {m n : ℕ} (hmn : m ≤ n)
    (ψ : MonoidAlgebra K Γ →ₐ[K] Matrix (Fin m) (Fin m) K) :
    MonoidAlgebra K Γ →ₐ[K] Matrix (Fin n) (Fin n) K :=
  let φ_blk :
      MonoidAlgebra K Γ →ₐ[K] Matrix (Fin m ⊕ Fin (n - m)) (Fin m ⊕ Fin (n - m)) K :=
    { toFun a := Matrix.fromBlocks (ψ a) 0 0 (trivGroupAlgHom K Γ (n - m) a)
      map_one' := by simp [Matrix.fromBlocks_one]
      map_mul' a b := by simp [Matrix.fromBlocks_multiply]
      map_zero' := by simp [Matrix.fromBlocks_zero]
      map_add' a b := by simp [Matrix.fromBlocks_add]
      commutes' c := by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        rw [show Matrix.fromBlocks (c • (1 : Matrix (Fin m) (Fin m) K)) 0 0
              (c • (1 : Matrix (Fin (n - m)) (Fin (n - m)) K)) =
            c • Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) K) 0 0
              (1 : Matrix (Fin (n - m)) (Fin (n - m)) K) by
          rw [Matrix.fromBlocks_smul]; simp only [smul_zero], Matrix.fromBlocks_one] }
  (Matrix.reindexAlgEquiv K K (finPadEquiv hmn)).toAlgHom.comp φ_blk

/-- Kronecker amplification by `I_c`: maps `M : Matrix (Fin m) (Fin m) K` to `M ⊗ₖ I_c`. -/
private noncomputable def kroneckerIdHom {K : Type*} [Field K] (m c : ℕ) :
    Matrix (Fin m) (Fin m) K →ₙₐ[K] Matrix (Fin m × Fin c) (Fin m × Fin c) K where
  toFun A := A ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_smul' r A := Matrix.smul_kronecker r A _
  map_mul' A B := by
    rw [← Matrix.mul_kronecker_mul A B (1 : Matrix (Fin c) (Fin c) K) 1, one_mul]

/-- Index equivalence `((Fin m × Fin c) ⊕ Fin r) ≃ Fin n` when `c * m + r = n`. -/
def finAmplifyPadEquiv {m c r n : ℕ} (h : c * m + r = n) :
    (Fin m × Fin c) ⊕ Fin r ≃ Fin n :=
  ((finProdFinEquiv.sumCongr (Equiv.refl (Fin r))).trans finSumFinEquiv).trans
    (finCongr (by nlinarith [mul_comm m c]))

/-- Amplify a non-unital representation `ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K` to
`(ψ a ⊗ I_c) ⊕ 0_r : Matrix (Fin n) (Fin n) K` when `c * m + r = n`. -/
noncomputable def amplifyPadNonUnitalAlgHom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (c r : ℕ) (h : c * m + r = n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K) :
    A →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
  ((algEquivToNonUnitalAlgHom (Matrix.reindexAlgEquiv K K (finAmplifyPadEquiv h))).comp
    (padZeroFromBlocks.comp (kroneckerIdHom m c))).comp ψ

/-- Pointwise evaluation of `amplifyPadNonUnitalAlgHom`. -/
@[simp]
theorem amplifyPadNonUnitalAlgHom_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (c r : ℕ) (h : c * m + r = n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K) (a : A) :
    amplifyPadNonUnitalAlgHom c r h ψ a =
      Matrix.reindex (finAmplifyPadEquiv h) (finAmplifyPadEquiv h)
        (Matrix.fromBlocks (ψ a ⊗ₖ (1 : Matrix (Fin c) (Fin c) K)) 0 0 0) :=
  (rfl)

/-- Exact rank formula for `amplifyPadNonUnitalAlgHom`:
`(amplifyPadNonUnitalAlgHom c r h ψ a).rank = c * (ψ a).rank`. -/
theorem rank_amplifyPadNonUnitalAlgHom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m n : ℕ} (c r : ℕ) (h : c * m + r = n) (ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K)
    (a : A) :
    (amplifyPadNonUnitalAlgHom c r h ψ a).rank = c * (ψ a).rank := by
  rw [amplifyPadNonUnitalAlgHom_apply, Matrix.rank_reindex, Matrix.rank_fromBlocks_zero,
    Matrix.rank_zero, add_zero, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin,
    mul_comm]

/-- Given a non-unital representation `ψ : MonoidAlgebra K Γ →ₙₐ[K] Matrix (Fin n) (Fin n) K`,
restrict the action of `Γ` via `g ↦ ψ (MonoidAlgebra.of K Γ g)` to the `K`-subspace
`W = LinearMap.range (ψ 1).mulVecLin`, producing a true group homomorphism into
`LinearMap.GeneralLinearGroup K W`. -/
noncomputable def nonUnitalGroupRepToLinearGL {K Γ : Type*} [Field K] [Group Γ] {n : ℕ}
    (ψ : MonoidAlgebra K Γ →ₙₐ[K] Matrix (Fin n) (Fin n) K) :
    Γ →* LinearMap.GeneralLinearGroup K (LinearMap.range (ψ 1).mulVecLin) :=
  let e := ψ 1
  let W := LinearMap.range e.mulVecLin
  have he_idem : e * e = e := by rw [← map_mul ψ 1 1, one_mul]
  have he_mulVec : ∀ w : W, e *ᵥ w.1 = w.1 := fun ⟨_, v, rfl⟩ ↦ by
    change e *ᵥ (e *ᵥ v) = e *ᵥ v
    rw [Matrix.mulVec_mulVec, he_idem]
  let act (g : Γ) : W →ₗ[K] W :=
    { toFun w := ⟨ψ (MonoidAlgebra.of K Γ g) *ᵥ w.1, by
        have h1g : e * ψ (MonoidAlgebra.of K Γ g) = ψ (MonoidAlgebra.of K Γ g) := by
          rw [← map_mul ψ 1 (MonoidAlgebra.of K Γ g), one_mul]
        rw [← h1g, ← Matrix.mulVec_mulVec]
        exact ⟨ψ (MonoidAlgebra.of K Γ g) *ᵥ w.1, rfl⟩⟩
      map_add' x y := Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
      map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ c x.1) }
  have hact_one : act 1 = 1 := LinearMap.ext fun w ↦ Subtype.ext <| by
    change ψ (MonoidAlgebra.of K Γ 1) *ᵥ w.1 = w.1
    rw [map_one]
    exact he_mulVec w
  have hact_mul (g h : Γ) : act (g * h) = act g * act h := LinearMap.ext fun w ↦ Subtype.ext <| by
    change ψ (MonoidAlgebra.of K Γ (g * h)) *ᵥ w.1 =
      ψ (MonoidAlgebra.of K Γ g) *ᵥ (ψ (MonoidAlgebra.of K Γ h) *ᵥ w.1)
    rw [map_mul, map_mul, Matrix.mulVec_mulVec]
  { toFun g := ⟨act g, act g⁻¹,
      by rw [← hact_mul, mul_inv_cancel, hact_one],
      by rw [← hact_mul, inv_mul_cancel, hact_one]⟩
    map_one' := Units.ext hact_one
    map_mul' g h := Units.ext (hact_mul g h) }

/-- Matrix-basis version of `nonUnitalGroupRepToLinearGL` mapping into
`GL (Fin (Module.finrank K ↥(LinearMap.range (ψ 1).mulVecLin))) K`. -/
noncomputable def nonUnitalGroupRepToGL {K Γ : Type*} [Field K] [Group Γ] {n : ℕ}
    (ψ : MonoidAlgebra K Γ →ₙₐ[K] Matrix (Fin n) (Fin n) K) :
    Γ →* GL (Fin (Module.finrank K ↥(LinearMap.range (ψ 1).mulVecLin))) K :=
  let W := LinearMap.range (ψ 1).mulVecLin
  let bW := Module.finBasis K W
  let toMat : LinearMap.GeneralLinearGroup K W →*
      GL (Fin (Module.finrank K W)) K :=
    Units.map (LinearMap.toMatrixAlgEquiv bW).toMonoidHom
  toMat.comp (nonUnitalGroupRepToLinearGL ψ)

/-- `nonUnitalGroupRepToLinearGL ψ g = 1` iff `ψ (MonoidAlgebra.of K Γ g) = ψ 1`. -/
theorem nonUnitalGroupRepToLinearGL_eq_one_iff {K Γ : Type*} [Field K] [Group Γ] {n : ℕ}
    (ψ : MonoidAlgebra K Γ →ₙₐ[K] Matrix (Fin n) (Fin n) K) (g : Γ) :
    nonUnitalGroupRepToLinearGL ψ g = 1 ↔ ψ (MonoidAlgebra.of K Γ g) = ψ 1 := by
  let e := ψ 1
  have hg1 : ψ (MonoidAlgebra.of K Γ g) * e = ψ (MonoidAlgebra.of K Γ g) := by
    rw [← map_mul ψ (MonoidAlgebra.of K Γ g) 1, mul_one]
  have he1 : e * e = e := by rw [← map_mul ψ 1 1, one_mul]
  constructor
  · intro h1
    ext i j
    let v : Fin n → K := Pi.single j 1
    have hact : ((nonUnitalGroupRepToLinearGL ψ g).1 ⟨e *ᵥ v, ⟨v, rfl⟩⟩).1 = e *ᵥ v :=
      congrArg (fun f : LinearMap.GeneralLinearGroup K (LinearMap.range e.mulVecLin) ↦
        (f.1 ⟨e *ᵥ v, ⟨v, rfl⟩⟩).1) h1
    change ψ (MonoidAlgebra.of K Γ g) *ᵥ (e *ᵥ v) = e *ᵥ v at hact
    rw [Matrix.mulVec_mulVec, hg1] at hact
    simpa [v] using congrFun hact i
  · intro heq
    apply Units.ext; refine LinearMap.ext fun w ↦ Subtype.ext ?_
    change ψ (MonoidAlgebra.of K Γ g) *ᵥ w.1 = w.1
    rw [heq]
    obtain ⟨v, hv⟩ := w.2
    rw [← hv]
    change e *ᵥ (e *ᵥ v) = e *ᵥ v
    rw [Matrix.mulVec_mulVec, he1]

/-- Exact rank equality relating `(ψ (MonoidAlgebra.of K Γ g) - ψ 1).rank` to
`((nonUnitalGroupRepToGL ψ g).1 - 1).rank`. -/
theorem rank_nonUnitalGroupRepToGL_sub_one_eq {K Γ : Type*} [Field K] [Group Γ] {n : ℕ}
    (ψ : MonoidAlgebra K Γ →ₙₐ[K] Matrix (Fin n) (Fin n) K) (g : Γ) :
    ((nonUnitalGroupRepToGL ψ g).1 - 1).rank = (ψ (MonoidAlgebra.of K Γ g) - ψ 1).rank := by
  let e := ψ 1
  let W := LinearMap.range e.mulVecLin
  let bW := Module.finBasis K W
  let T_W : W →ₗ[K] W := (nonUnitalGroupRepToLinearGL ψ g).1 - 1
  have he_idem : e * e = e := by rw [← map_mul ψ 1 1, one_mul]
  have hg1 : ψ (MonoidAlgebra.of K Γ g) * e = ψ (MonoidAlgebra.of K Γ g) := by
    rw [← map_mul ψ _ 1, mul_one]
  have hrange_eq : LinearMap.range (ψ (MonoidAlgebra.of K Γ g) - e).mulVecLin =
      Submodule.map W.subtype (LinearMap.range T_W) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨T_W ⟨e *ᵥ v, ⟨v, rfl⟩⟩, ⟨⟨e *ᵥ v, ⟨v, rfl⟩⟩, rfl⟩, ?_⟩
      change ψ (MonoidAlgebra.of K Γ g) *ᵥ (e *ᵥ v) - e *ᵥ v =
        (ψ (MonoidAlgebra.of K Γ g) - e) *ᵥ v
      rw [Matrix.mulVec_mulVec, hg1, Matrix.sub_mulVec]
    · rintro _ ⟨_, ⟨⟨val, v, hv⟩, rfl⟩, rfl⟩
      refine ⟨e *ᵥ v, ?_⟩
      have hv_eq : val = e *ᵥ v := hv.symm
      have hact : ((nonUnitalGroupRepToLinearGL ψ g).1 ⟨val, ⟨v, hv⟩⟩).1 =
          ψ (MonoidAlgebra.of K Γ g) *ᵥ val := rfl
      have hres : W.subtype (T_W ⟨val, ⟨v, hv⟩⟩) = ψ (MonoidAlgebra.of K Γ g) *ᵥ val - val := by
        simpa [T_W] using congrArg (· - val) hact
      rw [hres, hv_eq, Matrix.mulVecLin_apply, Matrix.sub_mulVec]
      simp_rw [Matrix.mulVec_mulVec, he_idem]
  have hdim_TW : Module.finrank K ↥(LinearMap.range T_W) =
      (ψ (MonoidAlgebra.of K Γ g) - ψ 1).rank :=
    (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.trans
      (by rw [← hrange_eq]; rfl)
  have hmat_eq : (nonUnitalGroupRepToGL ψ g).1 - 1 = LinearMap.toMatrix bW bW T_W := by
    have h1 : (nonUnitalGroupRepToGL ψ g).1 - 1 =
        LinearMap.toMatrix bW bW (nonUnitalGroupRepToLinearGL ψ g).1 -
          LinearMap.toMatrix bW bW (1 : W →ₗ[K] W) := by
      change LinearMap.toMatrix bW bW (nonUnitalGroupRepToLinearGL ψ g).1 - 1 = _
      rw [show (1 : W →ₗ[K] W) = LinearMap.id from rfl, LinearMap.toMatrix_id]
    rw [h1, ← map_sub]
  rw [hmat_eq, LinearMap.rank_toMatrix, hdim_TW]

end PaddingAndRestriction

/-! ### 2. Weak Stability, Ultraproduct Lifting, and Rank Stability -/

section WeakStabilityDefs

/-- A finitely generated `K`-algebra `A` with finite generating set `S` is *weakly stable* if for
every `ε > 0`, there is a `d > 0` such that every `d`-approximation `φ : A →ₗ[K] M_n(K)` lies
within `ε` in normalized rank on `S` of a true representation `ψ : A →ₙₐ[K] M_n(K)`. -/
def IsWeaklyStable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
    ∀ {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K), IsDApprox K S d φ →
      ∃ ψ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K,
        ∀ s ∈ S, (φ s - ψ s).normRank < ε

/-- Definitional unfolding of `IsWeaklyStable`. -/
theorem isWeaklyStable_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    IsWeaklyStable K S =
      (∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
        ∀ {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K), IsDApprox K S d φ →
          ∃ ψ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K,
            ∀ s ∈ S, (φ s - ψ s).normRank < ε) :=
  (rfl)

/-- Logical characterization of `IsWeaklyStable`. -/
@[simp]
theorem isWeaklyStable_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    IsWeaklyStable K S ↔
      ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
        ∀ {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K), IsDApprox K S d φ →
          ∃ ψ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K,
            ∀ s ∈ S, (φ s - ψ s).normRank < ε :=
  Iff.rfl

/-- A `K`-algebra `A` is *rank stable* if every asymptotic homomorphism `φ k : A →ₗ[K] M_{n_k}(K)`
is asymptotically close in normalized rank (pointwise on `A`) to a sequence of true representations
`ψ k : A →ₙₐ[K] M_{n_k}(K)`. -/
def IsRankStable (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∀ {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
    IsAsymptoticHom n φ →
    ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      ∀ a : A, Filter.Tendsto (fun k ↦ (φ k a - ψ k a).normRank) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsRankStable`. -/
theorem isRankStable_def (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsRankStable K A =
      (∀ {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
        IsAsymptoticHom n φ →
        ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
          ∀ a : A, Filter.Tendsto (fun k ↦ (φ k a - ψ k a).normRank) Filter.atTop (nhds 0)) :=
  (rfl)

/-- Generator-set formulation of rank stability for unital asymptotic homomorphisms. -/
def IsRankStableOn (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) : Prop :=
  ∀ {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
    IsUnitalAsymptoticHom n φ →
    ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      ∀ s ∈ S, Filter.Tendsto (fun k ↦ (φ k s - ψ k s).normRank) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsRankStableOn`. -/
theorem isRankStableOn_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    IsRankStableOn K S =
      (∀ {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
        IsUnitalAsymptoticHom n φ →
        ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
          ∀ s ∈ S, Filter.Tendsto (fun k ↦ (φ k s - ψ k s).normRank) Filter.atTop (nhds 0)) :=
  (rfl)

/-- `IsRankStable K A` implies `IsRankStableOn K S` for every finite subset `S`. -/
theorem IsRankStable.isRankStableOn {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : IsRankStable K A) (S : Finset A) : IsRankStableOn K S := by
  intro n φ hφ
  obtain ⟨h1, hasymp⟩ := (isUnitalAsymptoticHom_iff n φ).mp hφ
  obtain ⟨ψ, hψ⟩ := h φ hasymp
  exact ⟨ψ, fun s _ ↦ hψ s⟩

/-- From generatorwise normalized rank convergence of `φ k - ψ k`, deduce convergence on all `a ∈ A`
when `φ` is a unital asymptotic homomorphism and `S` generates `A`. -/
theorem tendsto_normRank_sub_zero_of_adjoin {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    {ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ)
    (h1 : Filter.Tendsto (fun k ↦ (φ k 1 - ψ k 1).normRank) Filter.atTop (nhds 0))
    (hgen : ∀ s ∈ S, Filter.Tendsto (fun k ↦ (φ k s - ψ k s).normRank) Filter.atTop (nhds 0)) :
    ∀ a : A, Filter.Tendsto (fun k ↦ (φ k a - ψ k a).normRank) Filter.atTop (nhds 0) := by
  intro a
  obtain ⟨_, hasymp⟩ := (isUnitalAsymptoticHom_iff n φ).mp hφ
  rw [isAsymptoticHom_iff] at hasymp
  have ha : a ∈ Algebra.adjoin K (S : Set A) := by rw [hS]; trivial
  refine Algebra.adjoin_induction (p := fun x _ ↦
      Filter.Tendsto (fun k ↦ (φ k x - ψ k x).normRank) Filter.atTop (nhds 0))
    (fun s hs ↦ hgen s hs)
    (fun c ↦ ?_)
    (fun x y _ _ hx hy ↦ ?_)
    (fun x y _ _ hx hy ↦ ?_) ha
  · have hbound : ∀ k, (φ k (algebraMap K A c) - ψ k (algebraMap K A c)).normRank ≤
        (φ k 1 - ψ k 1).normRank := fun k ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ← smul_sub]
      by_cases hc : c = 0
      · subst hc; simp [Matrix.normRank_nonneg]
      · exact (Matrix.normRank_smul hc _).le
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound h1
  · have hbound : ∀ k, (φ k (x + y) - ψ k (x + y)).normRank ≤
        (φ k x - ψ k x).normRank + (φ k y - ψ k y).normRank := fun k ↦ by
      have hdecomp : φ k (x + y) - ψ k (x + y) = (φ k x - ψ k x) + (φ k y - ψ k y) := by
        rw [map_add, map_add]; abel
      rw [hdecomp]
      exact Matrix.normRank_add_le _ _
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound (by simpa using hx.add hy)
  · have hbound : ∀ k, (φ k (x * y) - ψ k (x * y)).normRank ≤
        (φ k (x * y) - φ k x * φ k y).normRank + (φ k y - ψ k y).normRank +
          (φ k x - ψ k x).normRank := fun k ↦ by
      have hdecomp : φ k (x * y) - ψ k (x * y) =
          (φ k (x * y) - φ k x * φ k y) + φ k x * (φ k y - ψ k y) +
            (φ k x - ψ k x) * ψ k y := by
        rw [map_mul (ψ k), mul_sub, sub_mul]; abel
      rw [hdecomp]
      refine (Matrix.normRank_add_le _ _).trans ?_
      refine add_le_add ((Matrix.normRank_add_le _ _).trans (add_le_add le_rfl
        (Matrix.normRank_mul_le_right _ _))) (Matrix.normRank_mul_le_left _ _)
    exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound
      (by simpa using ((hasymp x y).add hy).add hx)

/-- On any generating set `S` containing `1`, `IsRankStableOn K S` implies agreement on all `a : A`
for every unital asymptotic homomorphism. -/
theorem isRankStableOn_forall_of_one_mem {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (h1S : (1 : A) ∈ S)
    (hst : IsRankStableOn K S) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) (hφ : IsUnitalAsymptoticHom n φ) :
    ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      ∀ a : A, Filter.Tendsto (fun k ↦ (φ k a - ψ k a).normRank) Filter.atTop (nhds 0) :=
  let ⟨ψ, hψ⟩ := hst φ hφ
  ⟨ψ, tendsto_normRank_sub_zero_of_adjoin hS hφ (hψ 1 h1S) hψ⟩

/-- From `IsWeaklyStable K S` and a linear sofic approximation `(φ k)`, extract a sequence of true
representations `ψ k` converging to `φ k` in normalized rank on `S`. -/
theorem exists_approx_nonUnital_of_isWeaklyStable {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} (hWS : IsWeaklyStable K S) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K} (hφ : IsLinearSoficApprox K S φ) :
    ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      ∀ s ∈ S, Filter.Tendsto (fun k ↦ (φ k s - ψ k s).normRank) Filter.atTop (nhds 0) := by
  classical
  have hstep : ∀ m : ℕ, ∃ d : ℕ, 0 < d ∧
      ∀ {r : ℕ} (f : A →ₗ[K] Matrix (Fin r) (Fin r) K), IsDApprox K S d f →
        ∃ ψ : A →ₙₐ[K] Matrix (Fin r) (Fin r) K,
          ∀ s ∈ S, (f s - ψ s).normRank < 1 / ((m : ℝ) + 1) :=
    fun m ↦ hWS (1 / ((m : ℝ) + 1)) (by positivity)
  choose d hd_pos hd using hstep
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, IsDApprox K S (d m) (φ k) :=
    fun m ↦ Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S φ).mp hφ (d m) (hd_pos m))
  choose N₀ hN₀ using hN_ex
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun m acc ↦ max (acc + 1) (N₀ (m + 1))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦ by
    change N m < max (N m + 1) (N₀ (m + 1)); omega
  have hN_ge : ∀ m, N₀ m ≤ N m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let T (k : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun m ↦ N m ≤ k) (fun m ↦ Nat.decLe (N m) k) (Finset.range (k + 1))
  have hT_mem (k m : ℕ) : m ∈ T k ↔ m ∈ Finset.range (k + 1) ∧ N m ≤ k :=
    @Finset.mem_filter ℕ (fun m ↦ N m ≤ k) (fun m ↦ Nat.decLe (N m) k) (Finset.range (k + 1)) m
  let level (k : ℕ) : ℕ :=
    if h : (T k).Nonempty then (T k).max' h else 0
  have hlevel_mem : ∀ k ≥ N 0, level k ∈ T k := by
    intro k hk
    have hT : (T k).Nonempty := ⟨0, (hT_mem k 0).mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hk⟩⟩
    simpa only [level, dite_eq_left_of_eq_true (eq_true hT)] using (T k).max'_mem hT
  have hlevel_ge : ∀ {M k : ℕ}, N M ≤ k → M ≤ level k := by
    intro M k hk
    have hle_k : M ≤ N M := hN_strict.id_le M
    have hM_mem : M ∈ T k := (hT_mem k M).mpr
      ⟨Finset.mem_range.mpr (by omega), hk⟩
    have hT : (T k).Nonempty := ⟨M, hM_mem⟩
    simpa only [level, dite_eq_left_of_eq_true (eq_true hT)] using (T k).le_max' M hM_mem
  have hpick_ex : ∀ k : ℕ, ∃ ψ : A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      N 0 ≤ k → ∀ s ∈ S, (φ k s - ψ s).normRank < 1 / ((level k : ℝ) + 1) := by
    intro k
    rcases le_or_gt (N 0) k with hk0 | hlt
    · have hm_N : N (level k) ≤ k := ((hT_mem k (level k)).mp (hlevel_mem k hk0)).2
      obtain ⟨ψ, hψ⟩ := hd (level k) (φ k) (hN₀ (level k) k ((hN_ge (level k)).trans hm_N))
      exact ⟨ψ, fun _ ↦ hψ⟩
    · exact ⟨0, fun hle ↦ absurd hle (not_le_of_gt hlt)⟩
  choose ψ hψ_spec using hpick_ex
  refine ⟨ψ, fun s hs ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨N M, fun k hk ↦ ?_⟩
  have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.normRank_nonneg _)]
  have hlt1 := hψ_spec k hk0 s hs
  have hle2 : (1 : ℝ) / ((level k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hlevel_ge hk) 1)
  exact hlt1.trans_le (hle2.trans (by simpa using hM.le))

/-- Ultraproduct lifting equivalence for weak stability (TeX lines 785–789): when `1 ∈ S` generates
`A`, `IsWeaklyStable K S` holds iff every linear sofic approximation `φ` induces a homomorphism
into `Matrix.Ultraproduct ω n K` lifting to a true representation sequence `ψ` into `∏_k M_{n_k}`.
-/
theorem isWeaklyStable_iff_forall_lift {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (h1S : (1 : A) ∈ S) :
    IsWeaklyStable K S ↔
      ∀ (n : ℕ → ℕ) (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
        IsLinearSoficApprox K S φ → ∀ (ω : Ultrafilter ℕ), ω.IsFree →
          ∃ ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
            ∀ a : A, (Matrix.Ultraproduct.mk (fun k ↦ ψ k a) : Matrix.Ultraproduct ω n K) =
              Matrix.Ultraproduct.mk (fun k ↦ φ k a) := by
  constructor
  · intro hWS n φ hφ ω hω
    obtain ⟨ψ, hψ⟩ := exists_approx_nonUnital_of_isWeaklyStable hWS hφ
    have htend : ∀ a : A,
        Filter.Tendsto (fun k ↦ (φ k a - ψ k a).normRank) Filter.atTop (nhds 0) :=
      tendsto_normRank_sub_zero_of_adjoin hS (hφ.isUnitalAsymptoticHom hS) (hψ 1 h1S) hψ
    refine ⟨ψ, fun a ↦ ?_⟩
    rw [eq_comm, Matrix.Ultraproduct.mk_eq_mk_iff]
    exact tendsto_nhds_unique (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
      ((htend a).mono_left hω.le_atTop)
  · intro hLift
    rw [isWeaklyStable_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hstep : ∀ k : ℕ, ∃ (n : ℕ) (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K),
        IsDApprox K S (k + 1) φ ∧
          ∀ ψ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K, ∃ s ∈ S, ε ≤ (φ s - ψ s).normRank :=
      fun k ↦ hbad (k + 1) (Nat.succ_pos k)
    choose n φ hD hcounter using hstep
    have hφ : IsLinearSoficApprox K S φ := by
      rw [isLinearSoficApprox_iff]
      intro d hd
      exact Filter.eventually_atTop.mpr ⟨d, fun k hk ↦ (hD k).mono hd (by omega)⟩
    obtain ⟨ω, hω⟩ := Ultrafilter.exists_isFree_nat
    obtain ⟨ψ, hψ⟩ := hLift n φ hφ ω hω
    have hev_S : ∀ᶠ k in (ω : Filter ℕ), ∀ s ∈ S, (φ k s - ψ k s).normRank < ε := by
      refine (Filter.eventually_all_finset S).mpr fun s _ ↦ ?_
      have heq : (Matrix.Ultraproduct.mk (fun k ↦ φ k s) : Matrix.Ultraproduct ω n K) =
          Matrix.Ultraproduct.mk (fun k ↦ ψ k s) := (hψ s).symm
      rw [Matrix.Ultraproduct.mk_eq_mk_iff] at heq
      have htend := Matrix.Ultraproduct.tendsto_seqNormRank ω (fun k ↦ φ k s - ψ k s)
      have heq' : Matrix.Ultraproduct.seqNormRank ω (fun k ↦ φ k s - ψ k s) = 0 := heq
      rw [heq'] at htend
      exact htend.eventually (gt_mem_nhds hε)
    obtain ⟨k, hk⟩ := hev_S.exists
    obtain ⟨s, hs, hge⟩ := hcounter k (ψ k)
    linarith [hk s hs]

end WeakStabilityDefs

/-! ### 3. Amplification Proposition (`prop:amplification`) -/

section Amplification

/-- Amplification step preserving `IsDApprox`: if `ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K` is a
`(2 * d)`-approximation with `0 < d`, `0 < m`, `2 * d ≤ c`, `r < m`, and `c * m + r = n`, then
`amplifyPadNonUnitalAlgHom c r h ψ` is a `d`-approximation into `Matrix (Fin n) (Fin n) K`. -/
theorem amplifyPad_isDApprox_of_isDApprox {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d m c r n : ℕ} (hd : 0 < d) (hm : 0 < m) (hc : 2 * d ≤ c) (hr : r < m)
    (h : c * m + r = n) {ψ : A →ₙₐ[K] Matrix (Fin m) (Fin m) K}
    (hψ : IsDApprox K S (2 * d) (nonUnitalAlgHomToLinearMap ψ)) :
    IsDApprox K S d (nonUnitalAlgHomToLinearMap (amplifyPadNonUnitalAlgHom c r h ψ)) := by
  obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S (2 * d) _).mp hψ
  have hn_pos : 0 < n := by
    have hcm : 0 < c * m := Nat.mul_pos (by omega) hm
    omega
  refine (isDApprox_iff K S d _).mpr ⟨hd, ⊤, ?_, ?_, ?_⟩
  · intro x _ y _ u _
    change amplifyPadNonUnitalAlgHom c r h ψ (x * y) *ᵥ u =
      (amplifyPadNonUnitalAlgHom c r h ψ x * amplifyPadNonUnitalAlgHom c r h ψ y) *ᵥ u
    rw [map_mul]
  · rw [finrank_top, Module.finrank_fin_fun]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hle1 : 1 - 1 / (d : ℝ) ≤ 1 := by linarith [one_div_pos.mpr hd_pos]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) hle1
  · intro a ha ha0
    have ha' : a ∈ wordSubmodule K S (2 * d) := wordSubmodule_mono K S (by omega) ha
    have hrk := hrank a ha' ha0
    change 1 - 1 / ((2 * d : ℕ) : ℝ) ≤ (ψ a).normRank at hrk
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hψ_rank : (1 - 1 / (2 * (d : ℝ))) * (m : ℝ) ≤ ((ψ a).rank : ℝ) := by
      rw [Matrix.normRank_def, le_div_iff₀ hm_pos] at hrk
      simpa using hrk
    have hn_lt : (n : ℝ) < ((c : ℝ) + 1) * (m : ℝ) := by
      have hnat : n < (c + 1) * m := by
        calc n = c * m + r := h.symm
          _ < c * m + m := Nat.add_lt_add_left hr _
          _ = (c + 1) * m := by ring
      exact_mod_cast hnat
    have hc_real : 2 * (d : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcc1 : 1 - 1 / (2 * (d : ℝ)) ≤ (c : ℝ) / ((c : ℝ) + 1) := by
      have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      rw [sub_div' h2d_pos.ne', div_le_div_iff₀ h2d_pos hc1_pos]
      nlinarith
    have hsq : 1 - 1 / (d : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) := by
      have hnonneg : 0 ≤ 1 / (4 * (d : ℝ) ^ 2) := by positivity
      have hid : (1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) =
          1 - 1 / (d : ℝ) + 1 / (4 * (d : ℝ) ^ 2) := by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp [hd_ne]; ring
      linarith
    have hrank_amp : ((amplifyPadNonUnitalAlgHom c r h ψ a).rank : ℝ) =
        (c : ℝ) * ((ψ a).rank : ℝ) := by
      exact_mod_cast rank_amplifyPadNonUnitalAlgHom c r h ψ a
    change 1 - 1 / (d : ℝ) ≤ (amplifyPadNonUnitalAlgHom c r h ψ a).normRank
    rw [Matrix.normRank_def, le_div_iff₀ hn_pos', hrank_amp]
    have h1d_nonneg : 0 ≤ 1 - 1 / (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
      linarith
    have hprod_le :
        (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ (1 - 1 / (d : ℝ)) * (((c : ℝ) + 1) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_lt.le h1d_nonneg
    have h2d1_nonneg : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hc_prod : (1 - 1 / (2 * (d : ℝ))) * (((c : ℝ) + 1) * (m : ℝ)) ≤ (c : ℝ) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcc1 (by positivity : 0 ≤ ((c : ℝ) + 1) * (m : ℝ))
      have hrew : ((c : ℝ) / ((c : ℝ) + 1)) * (((c : ℝ) + 1) * (m : ℝ)) = (c : ℝ) * (m : ℝ) := by
        have hne : (c : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hchain1 :
        (1 - 1 / (2 * (d : ℝ))) * ((1 - 1 / (2 * (d : ℝ))) * (((c : ℝ) + 1) * (m : ℝ))) ≤
          (1 - 1 / (2 * (d : ℝ))) * ((c : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hc_prod h2d1_nonneg
    have hchain2 :
        (1 - 1 / (2 * (d : ℝ))) * ((c : ℝ) * (m : ℝ)) ≤ (c : ℝ) * ((ψ a).rank : ℝ) := by
      have := mul_le_mul_of_nonneg_left hψ_rank (Nat.cast_nonneg c)
      linarith [show (1 - 1 / (2 * (d : ℝ))) * ((c : ℝ) * (m : ℝ)) =
        (c : ℝ) * ((1 - 1 / (2 * (d : ℝ))) * (m : ℝ)) by ring]
    have hchain0 : (1 - 1 / (d : ℝ)) * (((c : ℝ) + 1) * (m : ℝ)) ≤
        (1 - 1 / (2 * (d : ℝ))) * ((1 - 1 / (2 * (d : ℝ))) * (((c : ℝ) + 1) * (m : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((c : ℝ) + 1) * (m : ℝ))
      linarith [show
        ((1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ)))) * (((c : ℝ) + 1) * (m : ℝ)) =
          (1 - 1 / (2 * (d : ℝ))) * ((1 - 1 / (2 * (d : ℝ))) * (((c : ℝ) + 1) * (m : ℝ))) by
        ring]
    exact hprod_le.trans (hchain0.trans (hchain1.trans hchain2))

/-- **Amplification Proposition (`\label{prop:amplification}`, TeX lines 796–824)**:
if `(ψ j)` is a sequence of true representations `A →ₙₐ[K] M_{m_j}(K)` forming a linear sofic
approximation of `(A, S)`, then for every sequence `n k → ∞`, there exists a sequence of true
representations `ρ k : A →ₙₐ[K] M_{n_k}(K)` forming a linear sofic approximation of `(A, S)`. -/
theorem exists_isLinearSoficApprox_of_tendsto_atTop
    {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A] {S : Finset A}
    {m : ℕ → ℕ} (ψ : ∀ j, A →ₙₐ[K] Matrix (Fin (m j)) (Fin (m j)) K)
    (hψ : IsLinearSoficApprox K S (fun j ↦ nonUnitalAlgHomToLinearMap (ψ j)))
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    ∃ ρ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K,
      IsLinearSoficApprox K S (fun k ↦ nonUnitalAlgHomToLinearMap (ρ k)) := by
  classical
  have hN_ex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, j * m j < n k :=
    fun j ↦ Filter.eventually_atTop.mp (hn.eventually_gt_atTop (j * m j))
  choose N₀ hN₀ using hN_ex
  let i : ℕ → ℕ := Nat.rec (N₀ 0) fun j acc ↦ max (acc + 1) (N₀ (j + 1))
  have hi_strict : StrictMono i := strictMono_nat_of_lt_succ fun j ↦ by
    change i j < max (i j + 1) (N₀ (j + 1)); omega
  have hi_gt : ∀ j k, i j ≤ k → j * m j < n k := fun j k hk ↦ by
    cases j with
    | zero => exact hN₀ 0 k hk
    | succ j => exact hN₀ (j + 1) k ((le_max_right _ _).trans hk)
  let T (k : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun j ↦ i j ≤ k) (fun j ↦ Nat.decLe (i j) k) (Finset.range (k + 1))
  have hT_mem (k j : ℕ) : j ∈ T k ↔ j ∈ Finset.range (k + 1) ∧ i j ≤ k :=
    @Finset.mem_filter ℕ (fun j ↦ i j ≤ k) (fun j ↦ Nat.decLe (i j) k) (Finset.range (k + 1)) j
  let level (k : ℕ) : ℕ := if h : (T k).Nonempty then (T k).max' h else 0
  have hlevel_i : ∀ k ≥ i 0, i (level k) ≤ k := fun k hk ↦ by
    have hT : (T k).Nonempty := ⟨0, (hT_mem k 0).mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hk⟩⟩
    have hlev : level k = (T k).max' hT := dite_eq_left_of_eq_true (eq_true hT)
    exact ((hT_mem k (level k)).mp (hlev ▸ (T k).max'_mem hT)).2
  have hlevel_ge : ∀ {J k : ℕ}, i J ≤ k → J ≤ level k := fun {J k} hk ↦ by
    have hJ_le : J ≤ i J := hi_strict.id_le J
    have hJ_mem : J ∈ T k := (hT_mem k J).mpr
      ⟨Finset.mem_range.mpr (by omega), hk⟩
    have hT : (T k).Nonempty := ⟨J, hJ_mem⟩
    simpa only [level, dite_eq_left_of_eq_true (eq_true hT)] using (T k).le_max' J hJ_mem
  let ρ (k : ℕ) : A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K :=
    if hm : 0 < m (level k) then
      let j := level k
      let c := n k / m j
      let r := n k % m j
      amplifyPadNonUnitalAlgHom c r (by
        have hdm := Nat.div_add_mod (n k) (m j)
        rw [mul_comm c (m j)]
        exact hdm) (ψ j)
    else 0
  refine ⟨ρ, ?_⟩
  rw [isLinearSoficApprox_iff]
  intro d hd
  obtain ⟨J₁, hJ₁⟩ :=
    Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S _).mp hψ (2 * d) (by omega))
  let J := max (2 * d) J₁
  refine Filter.eventually_atTop.mpr ⟨i J, fun k hk ↦ ?_⟩
  have hk0 : i 0 ≤ k := (hi_strict.monotone (Nat.zero_le J)).trans hk
  have hj_ge_J : J ≤ level k := hlevel_ge hk
  have hj_2d : 2 * d ≤ level k := (le_max_left _ _).trans hj_ge_J
  have hj_J1 : J₁ ≤ level k := (le_max_right _ _).trans hj_ge_J
  have hψ_j : IsDApprox K S (2 * d) (nonUnitalAlgHomToLinearMap (ψ (level k))) :=
    hJ₁ (level k) hj_J1
  have hm_pos : 0 < m (level k) := by
    by_contra hm0
    have hm_eq : m (level k) = 0 := Nat.eq_zero_of_not_pos hm0
    obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S (2 * d) _).mp hψ_j
    have hr1 := hrank 1 (one_mem_wordSubmodule K S (2 * d)) one_ne_zero
    change 1 - 1 / ((2 * d : ℕ) : ℝ) ≤ (ψ (level k) 1).normRank at hr1
    have hr1_eq : (ψ (level k) 1).normRank = 0 := by
      rw [Matrix.normRank_def, show (m (level k) : ℝ) = 0 by exact_mod_cast hm_eq, div_zero]
    rw [hr1_eq] at hr1
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / ((2 * d : ℕ) : ℝ) ≤ 1 / 2 := by
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hnk_gt : level k * m (level k) < n k := hi_gt (level k) k (hlevel_i k hk0)
  have hc_ge : level k ≤ n k / m (level k) := by
    by_contra hlt
    have hle : n k / m (level k) + 1 ≤ level k := by omega
    have hlt_mul : n k < (n k / m (level k) + 1) * m (level k) := by
      have hdm := Nat.div_add_mod (n k) (m (level k))
      have hmod := Nat.mod_lt (n k) hm_pos
      nlinarith
    have h1 : (n k / m (level k) + 1) * m (level k) ≤ level k * m (level k) :=
      Nat.mul_le_mul_right _ hle
    omega
  change IsDApprox K S d (nonUnitalAlgHomToLinearMap (ρ k))
  dsimp only [ρ]
  rw [dite_eq_left_of_eq_true (eq_true hm_pos)]
  exact amplifyPad_isDApprox_of_isDApprox hd hm_pos (hj_2d.trans hc_ge)
    (Nat.mod_lt (n k) hm_pos) _ hψ_j

end Amplification

end Papers.arxiv_2602_05039
