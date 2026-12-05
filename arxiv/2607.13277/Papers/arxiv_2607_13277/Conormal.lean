module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.RingTheory.Jacobian.PolyImageDim
public import Papers.arxiv_2607_13277.CriticalIdeal

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Affine Conormal Varieties, Parameterized Critical Ideals, and Fiber-Degree Theorem

This module formalizes the parameterized Euclidean distance degree theory via affine conormal
varieties and kernel syzygy matrices from Huang and Rodriguez (2026), Subsection 2.4
(`arXiv:2607.13277v1`), together with the fiber-multiplicity repair of the parameterized
critical-ideal degree formula.

## Main declarations

- `Papers.arxiv_2607_13277.paramEvalMap`, `Papers.arxiv_2607_13277.paramVariety`,
  `Papers.arxiv_2607_13277.paramCriticalLocus`,
  `Papers.arxiv_2607_13277.IsKernelSyzygyMatrix`,
  `Papers.arxiv_2607_13277.conormalParamPoly`,
  `Papers.arxiv_2607_13277.conormalParamMap`,
  `Papers.arxiv_2607_13277.affineConormalVariety`,
  `Papers.arxiv_2607_13277.exists_simultaneous_full_rank_of_isKernelSyzygyMatrix`,
  `Papers.arxiv_2607_13277.maxJacobianRank_conormalParamPoly_eq`,
  `Papers.arxiv_2607_13277.ringKrullDim_quotient_vanishingIdeal_conormalParamPoly_eq`,
  `Papers.arxiv_2607_13277.ringKrullDim_affineConormalVariety_eq`.
- `Papers.arxiv_2607_13277.sum_paramCritical_eq_zero_iff_transpose_jacobiMatrixAt_mulVec_eq_zero`,
  `Papers.arxiv_2607_13277.transpose_jacobiMatrixAt_mulVec_eq_zero_iff_existsUnique_mulVec`,
  `Papers.arxiv_2607_13277.paramCriticalPoly`,
  `Papers.arxiv_2607_13277.paramCriticalIdeal`,
  `Papers.arxiv_2607_13277.paramCriticalSet`,
  `Papers.arxiv_2607_13277.ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet`,
  `Papers.arxiv_2607_13277.ncard_paramCriticalSet_eq_ncard_weightedEDCriticalSet`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection 2.4, Eqs. (8)–(13):
  `paramEvalMap`, `paramVariety`, `paramCriticalLocus`, `IsKernelSyzygyMatrix`,
  `conormalParamPoly`, `conormalParamMap`, `affineConormalVariety`,
  `ringKrullDim_affineConormalVariety_eq`, `paramCriticalPoly`, `paramCriticalIdeal`,
  `paramCriticalSet`, `ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet`,
  `ncard_paramCriticalSet_eq_ncard_weightedEDCriticalSet`.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped Matrix

/-! ### Part 1: Parameterizations, kernel syzygy matrices, and affine conormal varieties -/

section ParameterizationRing
variable {R : Type*} {d n : ℕ} [CommRing R] (φ : Fin n → MvPolynomial (Fin d) R)
  (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) R))

/-- Evaluation map `x ↦ (φ₁(x), …, φₙ(x))` of `φ : Fin n → MvPolynomial (Fin d) R`. -/
def paramEvalMap (x : Fin d → R) : Fin n → R := fun i ↦ eval x (φ i)
theorem paramEvalMap_def (x : Fin d → R) : paramEvalMap φ x = fun i ↦ eval x (φ i) := rfl
@[simp, grind =] theorem paramEvalMap_apply (x : Fin d → R) (i : Fin n) :
    paramEvalMap φ x i = eval x (φ i) := rfl
/-- `Set.range (paramEvalMap φ)` coincides with `polyImage φ`. -/
theorem range_paramEvalMap_eq_polyImage : Set.range (paramEvalMap φ) = polyImage φ := by
  rw [polyImage_def]; rfl
/-- Polynomial family defining the parametric conormal map `(x, λ) ↦ (φ(x), M(x) · λ)`. -/
noncomputable def conormalParamPoly : Fin n ⊕ Fin n → MvPolynomial (Fin d ⊕ Fin (n - d)) R :=
  Sum.elim (fun i ↦ rename Sum.inl (φ i))
    (fun i ↦ ∑ a : Fin (n - d), rename Sum.inl (M i a) * X (Sum.inr a))
theorem conormalParamPoly_def : conormalParamPoly φ M = Sum.elim (fun i ↦ rename Sum.inl (φ i))
    (fun i ↦ ∑ a : Fin (n - d), rename Sum.inl (M i a) * X (Sum.inr a)) := rfl
@[simp, grind =] theorem conormalParamPoly_inl (i : Fin n) :
    conormalParamPoly φ M (Sum.inl i) = rename Sum.inl (φ i) := rfl
@[simp, grind =] theorem conormalParamPoly_inr (i : Fin n) : conormalParamPoly φ M (Sum.inr i) =
    ∑ a : Fin (n - d), rename Sum.inl (M i a) * X (Sum.inr a) := rfl
@[grind =] theorem eval_conormalParamPoly_inl (z : Fin d ⊕ Fin (n - d) → R) (i : Fin n) :
    eval z (conormalParamPoly φ M (Sum.inl i)) = paramEvalMap φ (z ∘ Sum.inl) i := by
  rw [conormalParamPoly_inl, eval_rename, paramEvalMap_apply]
@[grind =] theorem eval_conormalParamPoly_inr (z : Fin d ⊕ Fin (n - d) → R) (i : Fin n) :
    eval z (conormalParamPoly φ M (Sum.inr i)) =
      (M.map (eval (z ∘ Sum.inl))).mulVec (z ∘ Sum.inr) i := by
  simp [conormalParamPoly_inr, eval_rename, Matrix.mulVec, dotProduct]
/-- Evaluation map `(x, λ) ↦ (φ(x), M(x) · λ)` of the parametric conormal construction. -/
def conormalParamMap (p : (Fin d → R) × (Fin (n - d) → R)) : (Fin n → R) × (Fin n → R) :=
  (paramEvalMap φ p.1, (M.map (eval p.1)).mulVec p.2)
theorem conormalParamMap_def (p : (Fin d → R) × (Fin (n - d) → R)) :
    conormalParamMap φ M p = (paramEvalMap φ p.1, (M.map (eval p.1)).mulVec p.2) := rfl
@[simp, grind =] theorem conormalParamMap_fst (p : (Fin d → R) × (Fin (n - d) → R)) :
    (conormalParamMap φ M p).1 = paramEvalMap φ p.1 := rfl
@[simp, grind =] theorem conormalParamMap_snd (p : (Fin d → R) × (Fin (n - d) → R)) :
    (conormalParamMap φ M p).2 = (M.map (eval p.1)).mulVec p.2 := rfl

private lemma pderiv_inr_rename_inl {m : ℕ} (g : MvPolynomial (Fin d) R) (b : Fin m) :
    pderiv (Sum.inr b : Fin d ⊕ Fin m) (rename Sum.inl g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ _ ih => simp [map_mul, rename_X, ih, pderiv_X]

/-- At `λ = 0`, `TauCeti.jacobiMatrixAt (conormalParamPoly φ M) (Sum.elim y 0)` is block-diagonal
with diagonal blocks `TauCeti.jacobiMatrixAt φ y` and `M.map (eval y)`. -/
theorem jacobiMatrixAt_conormalParamPoly_zero (y : Fin d → R) :
    TauCeti.jacobiMatrixAt (conormalParamPoly φ M) (Sum.elim y 0) =
      Matrix.fromBlocks (TauCeti.jacobiMatrixAt φ y) 0 0 (M.map (eval y)) := by
  ext r c; have hinl : (Sum.elim y (0 : Fin (n - d) → R)) ∘ Sum.inl = y := funext fun _ ↦ rfl
  cases r with
  | inl i => cases c with
    | inl j =>
      rw [TauCeti.jacobiMatrixAt_apply, conormalParamPoly_inl, pderiv_rename Sum.inl_injective,
        eval_rename, hinl]; simp [TauCeti.jacobiMatrixAt_apply]
    | inr b => rw [TauCeti.jacobiMatrixAt_apply, conormalParamPoly_inl, pderiv_inr_rename_inl]; simp
  | inr i => cases c with
    | inl j =>
      rw [TauCeti.jacobiMatrixAt_apply, conormalParamPoly_inr, map_sum, map_sum]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans rfl; rw [pderiv_mul, pderiv_X]; simp
    | inr b =>
      classical
      rw [TauCeti.jacobiMatrixAt_apply, conormalParamPoly_inr, map_sum, map_sum,
        Finset.sum_eq_single b]
      · simp [pderiv_inr_rename_inl, eval_rename, hinl]
      · intro a _ hab
        have hne : (Sum.inr a : Fin d ⊕ Fin (n - d)) ≠ Sum.inr b := fun h ↦ hab (Sum.inr.inj h)
        simp [pderiv_inr_rename_inl, Pi.single_eq_of_ne hne]
      · exact fun hb ↦ (hb (Finset.mem_univ b)).elim
end ParameterizationRing

section ParameterizationFieldDefs
variable {K : Type*} {d n : ℕ} [Field K]

/-- The parameterized affine variety `zariskiClosure K (range (paramEvalMap φ))` in `Fin n → K`. -/
def paramVariety (φ : Fin n → MvPolynomial (Fin d) K) : Set (Fin n → K) :=
  zariskiClosure K (Set.range (paramEvalMap φ))
theorem paramVariety_def (φ : Fin n → MvPolynomial (Fin d) K) :
    paramVariety φ = zariskiClosure K (Set.range (paramEvalMap φ)) := rfl
/-- The critical locus `{y : Fin d → K | rank J_φ(y) < d}` of a polynomial parameterization `φ`. -/
def paramCriticalLocus (φ : Fin n → MvPolynomial (Fin d) K) : Set (Fin d → K) :=
  {y : Fin d → K | (TauCeti.jacobiMatrixAt φ y).rank < d}
theorem paramCriticalLocus_def (φ : Fin n → MvPolynomial (Fin d) K) :
    paramCriticalLocus φ = {y : Fin d → K | (TauCeti.jacobiMatrixAt φ y).rank < d} := rfl
@[simp, grind =] theorem mem_paramCriticalLocus_iff {φ : Fin n → MvPolynomial (Fin d) K}
    {y : Fin d → K} : y ∈ paramCriticalLocus φ ↔ (TauCeti.jacobiMatrixAt φ y).rank < d := Iff.rfl
/-- `IsKernelSyzygyMatrix φ M` holds when `(jacobianMatrix φ)ᵀ * M = 0` and `M` evaluates to full
column rank `n - d` at some parameter `y : Fin d → K`. -/
def IsKernelSyzygyMatrix (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)) : Prop :=
  (jacobianMatrix φ)ᵀ * M = 0 ∧ ∃ y : Fin d → K, (M.map (eval y)).rank = n - d
theorem isKernelSyzygyMatrix_def (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)) : IsKernelSyzygyMatrix φ M =
    ((jacobianMatrix φ)ᵀ * M = 0 ∧ ∃ y : Fin d → K, (M.map (eval y)).rank = n - d) := rfl
@[simp, grind =] theorem isKernelSyzygyMatrix_iff {φ : Fin n → MvPolynomial (Fin d) K}
    {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)} : IsKernelSyzygyMatrix φ M ↔
    (jacobianMatrix φ)ᵀ * M = 0 ∧ ∃ y : Fin d → K, (M.map (eval y)).rank = n - d := Iff.rfl
/-- The affine conormal variety `zariskiClosure K (polyImage (conormalParamPoly φ M))`. -/
noncomputable def affineConormalVariety (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)) : Set (Fin n ⊕ Fin n → K) :=
  zariskiClosure K (polyImage (conormalParamPoly φ M))
theorem affineConormalVariety_def (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)) :
    affineConormalVariety φ M = zariskiClosure K (polyImage (conormalParamPoly φ M)) := rfl
end ParameterizationFieldDefs

section ParameterizationFieldLemmas
variable {K : Type*} {d n : ℕ} [Field K] {φ : Fin n → MvPolynomial (Fin d) K}
  {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)}

private lemma transpose_jacobiMatrixAt_mul_map_eval (hsyz : (jacobianMatrix φ)ᵀ * M = 0)
    (x : Fin d → K) : (TauCeti.jacobiMatrixAt φ x)ᵀ * M.map (eval x) = 0 := by
  ext j a; have h := congrArg (eval x) (congrFun (congrFun hsyz j) a)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply,
    TauCeti.jacobiMatrixAt_apply, Matrix.map_apply, Matrix.zero_apply, map_sum, map_mul,
    map_zero] using h

/-- At any `y` with `(jacobiMatrixAt φ y).rank = d` and `(M.map (eval y)).rank = n - d` (`d ≤ n`),
`jacobiMatrixAt (conormalParamPoly φ M) (Sum.elim y 0)` has rank `n`. -/
theorem rank_jacobiMatrixAt_conormalParamPoly_zero_eq {y : Fin d → K} (hdn : d ≤ n)
    (hJ : (TauCeti.jacobiMatrixAt φ y).rank = d) (hM : (M.map (eval y)).rank = n - d) :
    (TauCeti.jacobiMatrixAt (conormalParamPoly φ M) (Sum.elim y 0)).rank = n := by
  have hJ_inj :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp (hJ.trans (Fintype.card_fin d).symm)
  have hM_inj :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp (hM.trans (Fintype.card_fin (n - d)).symm)
  have hinj : Function.Injective
      (TauCeti.jacobiMatrixAt (conormalParamPoly φ M) (Sum.elim y 0)).mulVec := by
    rw [jacobiMatrixAt_conormalParamPoly_zero]; intro u v huv
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at huv
    simp only [Matrix.zero_mulVec, add_zero, zero_add] at huv
    have h1 := hJ_inj (funext fun i ↦ congrFun huv (Sum.inl i))
    have h2 := hM_inj (funext fun i ↦ congrFun huv (Sum.inr i))
    ext s; cases s with | inl j => exact congrFun h1 j | inr b => exact congrFun h2 b
  rw [(Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Nat.add_sub_of_le hdn]

/-- Over an infinite field `K`, if `jacobiMatrixAt φ` attains rank `d` and
`IsKernelSyzygyMatrix φ M` holds, there exists `y₀` where `(jacobiMatrixAt φ y₀).rank = d` and
`(M.map (eval y₀)).rank = n - d`. -/
theorem exists_simultaneous_full_rank_of_isKernelSyzygyMatrix [Infinite K]
    (hφ : ∃ y₁ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₁).rank = d)
    (hM : IsKernelSyzygyMatrix φ M) :
    ∃ y₀ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₀).rank = d ∧ (M.map (eval y₀)).rank = n - d := by
  obtain ⟨y₁, hy₁⟩ := hφ; obtain ⟨-, y₂, hy₂⟩ := hM
  obtain ⟨r₁, c₁, hdet₁⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hy₁.ge
  obtain ⟨r₂, c₂, hdet₂⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hy₂.ge
  let δ₁ := ((jacobianMatrix φ).submatrix r₁ c₁).det; let δ₂ := (M.submatrix r₂ c₂).det
  have hev₁ (y : Fin d → K) : eval y δ₁ = ((TauCeti.jacobiMatrixAt φ y).submatrix r₁ c₁).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_eval_jacobianMatrix]
  have hev₂ (y : Fin d → K) : eval y δ₂ = ((M.map (eval y)).submatrix r₂ c₂).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
  have hδ₁ : δ₁ ≠ 0 := fun h0 ↦ hdet₁ (by simpa [hev₁] using congrArg (eval y₁) h0)
  have hδ₂ : δ₂ ≠ 0 := fun h0 ↦ hdet₂ (by simpa [hev₂] using congrArg (eval y₂) h0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin d → K, eval y₀ (δ₁ * δ₂) ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero hδ₁ hδ₂ (MvPolynomial.funext fun y ↦ by simpa using hall y)
  rw [map_mul, mul_ne_zero_iff] at hy₀
  exact ⟨y₀,
    le_antisymm ((TauCeti.jacobiMatrixAt φ y₀).rank_le_card_width.trans_eq (Fintype.card_fin d))
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r₁, c₁, hev₁ y₀ ▸ hy₀.1⟩),
    le_antisymm ((M.map (eval y₀)).rank_le_card_width.trans_eq (Fintype.card_fin (n - d)))
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r₂, c₂, hev₂ y₀ ▸ hy₀.2⟩)⟩

/-- Over an infinite field `K` with `d < n`, if `jacobiMatrixAt φ` attains rank `d` and
`IsKernelSyzygyMatrix φ M` holds, `maxJacobianRank (conormalParamPoly φ M) = n`. -/
theorem maxJacobianRank_conormalParamPoly_eq [Infinite K] (hdn : d < n)
    (hφ : ∃ y₁ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₁).rank = d)
    (hM : IsKernelSyzygyMatrix φ M) : maxJacobianRank (conormalParamPoly φ M) = n := by
  obtain ⟨y₀, hJ₀, hM₀⟩ := exists_simultaneous_full_rank_of_isKernelSyzygyMatrix hφ hM
  refine le_antisymm ?_
    ((rank_jacobiMatrixAt_conormalParamPoly_zero_eq hdn.le hJ₀ hM₀).symm.le.trans
      (rank_jacobiMatrixAt_le_maxJacobianRank (conormalParamPoly φ M) (Sum.elim y₀ 0)))
  refine (maxJacobianRank_le_card_right (conormalParamPoly φ M)).trans_eq ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hdn.le]
end ParameterizationFieldLemmas

section ConormalKrullDim
variable {K : Type*} {d n : ℕ} [Field K] [CharZero K] {φ : Fin n → MvPolynomial (Fin d) K}
  {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)}

/-- In characteristic zero, if `jacobiMatrixAt φ` attains rank `d`, the coordinate ring of
`paramVariety φ` has Krull dimension `d`. -/
theorem ringKrullDim_paramVariety_eq
    (hφ : ∃ y₁ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₁).rank = d) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ vanishingIdeal K (paramVariety φ)) =
      (d : WithBot ℕ∞) := by
  obtain ⟨y₁, hy₁⟩ := hφ
  have hmax : maxJacobianRank φ = d := le_antisymm
    ((maxJacobianRank_le_card_right φ).trans_eq (Fintype.card_fin d))
    (hy₁.symm.le.trans (rank_jacobiMatrixAt_le_maxJacobianRank φ y₁))
  rw [paramVariety_def, range_paramEvalMap_eq_polyImage, vanishingIdeal_zariskiClosure,
    ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank, hmax]

/-- In characteristic zero with `d < n`, if `jacobiMatrixAt φ` attains rank `d` and
`IsKernelSyzygyMatrix φ M` holds, the coordinate ring of `polyImage (conormalParamPoly φ M)` has
Krull dimension `n`. -/
theorem ringKrullDim_quotient_vanishingIdeal_conormalParamPoly_eq (hdn : d < n)
    (hφ : ∃ y₁ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₁).rank = d)
    (hM : IsKernelSyzygyMatrix φ M) :
    ringKrullDim (MvPolynomial (Fin n ⊕ Fin n) K ⧸
      vanishingIdeal K (polyImage (conormalParamPoly φ M))) = (n : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank,
    maxJacobianRank_conormalParamPoly_eq hdn hφ hM]

/-- **Dimension `n` of the affine conormal variety**: in characteristic zero with `d < n`, if
`jacobiMatrixAt φ` attains rank `d` and `IsKernelSyzygyMatrix φ M` holds, the coordinate ring of
`affineConormalVariety φ M` has Krull dimension `n`. -/
theorem ringKrullDim_affineConormalVariety_eq (hdn : d < n)
    (hφ : ∃ y₁ : Fin d → K, (TauCeti.jacobiMatrixAt φ y₁).rank = d)
    (hM : IsKernelSyzygyMatrix φ M) :
    ringKrullDim (MvPolynomial (Fin n ⊕ Fin n) K ⧸
      vanishingIdeal K (affineConormalVariety φ M)) = (n : WithBot ℕ∞) := by
  rw [affineConormalVariety_def, vanishingIdeal_zariskiClosure]
  exact ringKrullDim_quotient_vanishingIdeal_conormalParamPoly_eq hdn hφ hM
end ConormalKrullDim

/-! ### Part 2: Parameterized critical equations, critical ideal, and fiber-degree theorem -/

section ParamCriticalEquationsRing
variable {R : Type*} {d n : ℕ} [CommRing R] (φ : Fin n → MvPolynomial (Fin d) R)
  (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) R)) (u w : Fin n → R)

/-- Equivalence between the `d` scalar chain-rule critical equations and vanishing of
`(jacobiMatrixAt φ x)ᵀ` applied to `i ↦ 2 * w i * (φᵢ(x) - uᵢ)`. -/
theorem sum_paramCritical_eq_zero_iff_transpose_jacobiMatrixAt_mulVec_eq_zero (x : Fin d → R) :
    (∀ j : Fin d, ∑ i : Fin n, 2 * w i * (paramEvalMap φ x i - u i) * eval x (pderiv j (φ i)) = 0) ↔
      (TauCeti.jacobiMatrixAt φ x)ᵀ.mulVec (fun i ↦ 2 * w i * (paramEvalMap φ x i - u i)) = 0 := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, TauCeti.jacobiMatrixAt_apply,
    Pi.zero_apply, mul_comm]
/-- The `i`-th parameterized critical polynomial `2 * wᵢ * (φᵢ(x) - uᵢ) - ∑ a, Mᵢₐ(x) * λₐ`. -/
noncomputable def paramCriticalPoly (i : Fin n) : MvPolynomial (Fin d ⊕ Fin (n - d)) R :=
  2 * C (w i) * (rename Sum.inl (φ i) - C (u i)) -
    ∑ a : Fin (n - d), rename Sum.inl (M i a) * X (Sum.inr a)
theorem paramCriticalPoly_def (i : Fin n) : paramCriticalPoly φ M u w i =
    2 * C (w i) * (rename Sum.inl (φ i) - C (u i)) -
      ∑ a : Fin (n - d), rename Sum.inl (M i a) * X (Sum.inr a) := rfl
@[simp, grind =] theorem eval_paramCriticalPoly (z : Fin d ⊕ Fin (n - d) → R) (i : Fin n) :
    eval z (paramCriticalPoly φ M u w i) = 2 * w i * (paramEvalMap φ (z ∘ Sum.inl) i - u i) -
      (M.map (eval (z ∘ Sum.inl))).mulVec (z ∘ Sum.inr) i := by
  simp [paramCriticalPoly_def, eval_rename, paramEvalMap_apply, Matrix.mulVec, dotProduct]
/-- The parameterized critical ideal `Ideal.span (Set.range (paramCriticalPoly φ M u w))`. -/
noncomputable def paramCriticalIdeal : Ideal (MvPolynomial (Fin d ⊕ Fin (n - d)) R) :=
  Ideal.span (Set.range (paramCriticalPoly φ M u w))
theorem paramCriticalIdeal_def :
    paramCriticalIdeal φ M u w = Ideal.span (Set.range (paramCriticalPoly φ M u w)) := rfl
end ParamCriticalEquationsRing

section ParamCriticalField
variable {K : Type*} {d n : ℕ} [Field K]

/-- Equivalence between `(jacobiMatrixAt φ x)ᵀ *ᵥ g = 0` and unique solvability of `g = M(x) *ᵥ λ`
at any `x` with `(jacobiMatrixAt φ x).rank = d`, `(M.map (eval x)).rank = n - d`, and
`(jacobianMatrix φ)ᵀ * M = 0`. -/
theorem transpose_jacobiMatrixAt_mulVec_eq_zero_iff_existsUnique_mulVec
    {φ : Fin n → MvPolynomial (Fin d) K}
    {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)}
    (hsyz : (jacobianMatrix φ)ᵀ * M = 0) {x : Fin d → K}
    (hJ : (TauCeti.jacobiMatrixAt φ x).rank = d) (hM : (M.map (eval x)).rank = n - d)
    (g : Fin n → K) : (TauCeti.jacobiMatrixAt φ x)ᵀ.mulVec g = 0 ↔
      ∃! lam : Fin (n - d) → K, g = (M.map (eval x)).mulVec lam := by
  let Jx := TauCeti.jacobiMatrixAt φ x; let Mx := M.map (eval x)
  have hmul0 : Jxᵀ * Mx = 0 := transpose_jacobiMatrixAt_mul_map_eval hsyz x
  have hle : LinearMap.range Mx.mulVecLin ≤ LinearMap.ker Jxᵀ.mulVecLin := by
    rintro _ ⟨lam, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec]
  have hdn : d ≤ n := hJ ▸ Jx.rank_le_card_height.trans_eq (Fintype.card_fin n)
  have hdim_ker : Module.finrank K (LinearMap.ker Jxᵀ.mulVecLin) = n - d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Jxᵀ.mulVecLin
    rw [← Matrix.rank, Matrix.rank_transpose, hJ, Module.finrank_fin_fun] at hrn; omega
  have hdim_ran : Module.finrank K (LinearMap.range Mx.mulVecLin) = n - d := by rwa [← Matrix.rank]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hdim_ran.trans hdim_ker.symm)
  have hinj :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp (hM.trans (Fintype.card_fin (n - d)).symm)
  refine ⟨fun hg0 ↦ ?_, fun ⟨lam, hlam, _⟩ ↦ hlam ▸ hle ⟨lam, rfl⟩⟩
  obtain ⟨lam, hlam⟩ : g ∈ LinearMap.range Mx.mulVecLin := heq.symm ▸ hg0
  exact ⟨lam, hlam.symm, fun lam' hlam' ↦ hinj (hlam'.symm.trans hlam.symm)⟩

/-- The affine zero locus `zeroLocus K (paramCriticalIdeal φ M u w)`. -/
noncomputable def paramCriticalSet (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K))
    (u w : Fin n → K) : Set (Fin d ⊕ Fin (n - d) → K) := zeroLocus K (paramCriticalIdeal φ M u w)
theorem paramCriticalSet_def (φ : Fin n → MvPolynomial (Fin d) K)
    (M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)) (u w : Fin n → K) :
    paramCriticalSet φ M u w = zeroLocus K (paramCriticalIdeal φ M u w) := rfl
@[simp, grind =] theorem mem_paramCriticalSet_iff {φ : Fin n → MvPolynomial (Fin d) K}
    {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)}
    {u w : Fin n → K} {z : Fin d ⊕ Fin (n - d) → K} :
    z ∈ paramCriticalSet φ M u w ↔ (fun i ↦ 2 * w i * (paramEvalMap φ (z ∘ Sum.inl) i - u i)) =
      (M.map (eval (z ∘ Sum.inl))).mulVec (z ∘ Sum.inr) := by
  rw [paramCriticalSet_def, paramCriticalIdeal_def, zeroLocus_span, Set.mem_ofPred_eq, funext_iff]
  constructor
  · intro hz i
    have h0 := hz (paramCriticalPoly φ M u w i) (Set.mem_range_self i)
    rwa [aeval_eq_eval, eval_paramCriticalPoly, sub_eq_zero] at h0
  · rintro heq _ ⟨i, rfl⟩; rw [aeval_eq_eval, eval_paramCriticalPoly, sub_eq_zero]; exact heq i
@[grind =] theorem sumElim_mem_paramCriticalSet_iff {φ : Fin n → MvPolynomial (Fin d) K}
    {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)}
    {u w : Fin n → K} {x : Fin d → K} {lam : Fin (n - d) → K} :
    Sum.elim x lam ∈ paramCriticalSet φ M u w ↔
      (fun i ↦ 2 * w i * (paramEvalMap φ x i - u i)) = (M.map (eval x)).mulVec lam := by
  have h1 : (Sum.elim x lam : Fin d ⊕ Fin (n - d) → K) ∘ Sum.inl = x := funext fun _ ↦ rfl
  have h2 : (Sum.elim x lam : Fin d ⊕ Fin (n - d) → K) ∘ Sum.inr = lam := funext fun _ ↦ rfl
  rw [mem_paramCriticalSet_iff, h1, h2]
end ParamCriticalField

section FiberDegreeTheorem
variable {K : Type*} {d k n : ℕ} [Field K] [Infinite K] {φ : Fin n → MvPolynomial (Fin d) K}
  {M : Matrix (Fin n) (Fin (n - d)) (MvPolynomial (Fin d) K)} {f : Fin k → MvPolynomial (Fin n) K}

private lemma jacobiMatrixAt_mul_param_eq_zero
    (hf : ∀ x : Fin d → K, paramEvalMap φ x ∈ zeroLocus K (Ideal.span (Set.range f)))
    (x : Fin d → K) :
    TauCeti.jacobiMatrixAt f (paramEvalMap φ x) * TauCeti.jacobiMatrixAt φ x = 0 := by
  have haeval (r : Fin k) : aeval φ (f r) = 0 := MvPolynomial.funext fun y ↦ by
    have hcomp := AlgHom.congr_fun (comp_aeval φ (aeval y)) (f r)
    rw [map_zero, ← aeval_eq_eval, ← AlgHom.comp_apply, hcomp]
    exact hf y (f r) (Ideal.subset_span (Set.mem_range_self r))
  ext r j; rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum := eval_pderiv_aeval_eq_sum φ (f r) x j
  rw [haeval r, map_zero, map_zero] at hsum
  simpa only [TauCeti.jacobiMatrixAt_apply, paramEvalMap_def] using hsum.symm

/-- Over an infinite field `K`, if `paramEvalMap φ` maps into `zeroLocus K (span f)`, then at any
`x` with `(jacobiMatrixAt φ x).rank = d` and `φ(x) ∉ zeroLocus K (jacobiSingularIdeal f (n - d))`,
`zariskiTangentSubspace f (paramEvalMap φ x)` equals `range (jacobiMatrixAt φ x).mulVecLin`. -/
theorem zariskiTangentSubspace_paramEvalMap_eq_range_jacobiMatrixAt
    (hf : ∀ x : Fin d → K, paramEvalMap φ x ∈ zeroLocus K (Ideal.span (Set.range f)))
    {x : Fin d → K} (hJ : (TauCeti.jacobiMatrixAt φ x).rank = d)
    (hnsing : paramEvalMap φ x ∉ zeroLocus K (jacobiSingularIdeal f (n - d))) :
    zariskiTangentSubspace f (paramEvalMap φ x) =
      LinearMap.range (TauCeti.jacobiMatrixAt φ x).mulVecLin := by
  let Jf := TauCeti.jacobiMatrixAt f (paramEvalMap φ x); let Jφ := TauCeti.jacobiMatrixAt φ x
  have hmul : Jf * Jφ = 0 := jacobiMatrixAt_mul_param_eq_zero hf x
  have hle : LinearMap.range Jφ.mulVecLin ≤ zariskiTangentSubspace f (paramEvalMap φ x) := by
    rintro _ ⟨v, rfl⟩
    rw [mem_zariskiTangentSubspace_iff, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul,
      Matrix.zero_mulVec]
  rw [mem_zeroLocus_jacobiSingularIdeal_iff, not_and, not_lt] at hnsing
  have hge_rk : n - d ≤ Jf.rank := hnsing (hf x)
  have hrn := LinearMap.finrank_range_add_finrank_ker Jf.mulVecLin
  rw [← Matrix.rank, Module.finrank_fin_fun] at hrn
  have htan_eq : zariskiTangentSubspace f (paramEvalMap φ x) = LinearMap.ker Jf.mulVecLin := by
    ext v; simp [Jf]
  have hdim_le : d ≤ Module.finrank K (LinearMap.ker Jf.mulVecLin) :=
    htan_eq ▸ hJ.symm.le.trans (Submodule.finrank_mono hle)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [← Matrix.rank, hJ, htan_eq]; omega)).symm

/-- **Repaired Fiber-Degree Formula**: over an infinite field `K`, under full rank and
nonsingularity on `paramCriticalSet φ M u w` and constant finite fiber cardinality `δ` over
`weightedEDCriticalSet f (n - d) u w`, `(paramCriticalSet φ M u w).ncard` equals
`δ * (weightedEDCriticalSet f (n - d) u w).ncard`. -/
theorem ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet {u w : Fin n → K} {δ : ℕ}
    (hM : IsKernelSyzygyMatrix φ M)
    (hf : ∀ x : Fin d → K, paramEvalMap φ x ∈ zeroLocus K (Ideal.span (Set.range f)))
    (hreg : ∀ z ∈ paramCriticalSet φ M u w,
      (TauCeti.jacobiMatrixAt φ (z ∘ Sum.inl)).rank = d ∧
        (M.map (eval (z ∘ Sum.inl))).rank = n - d ∧
        paramEvalMap φ (z ∘ Sum.inl) ∉ zeroLocus K (jacobiSingularIdeal f (n - d)))
    (hfiber : ∀ y ∈ weightedEDCriticalSet f (n - d) u w,
      {x : Fin d → K | paramEvalMap φ x = y}.Finite ∧
        {x : Fin d → K | paramEvalMap φ x = y}.ncard = δ ∧
        ∀ x : Fin d → K, paramEvalMap φ x = y →
          (TauCeti.jacobiMatrixAt φ x).rank = d ∧ (M.map (eval x)).rank = n - d)
    (hfin : (weightedEDCriticalSet f (n - d) u w).Finite) :
    (paramCriticalSet φ M u w).Finite ∧
      (paramCriticalSet φ M u w).ncard = δ * (weightedEDCriticalSet f (n - d) u w).ncard := by
  classical
  let π : (Fin d ⊕ Fin (n - d) → K) → (Fin n → K) := fun z ↦ paramEvalMap φ (z ∘ Sum.inl)
  have hmaps (z : Fin d ⊕ Fin (n - d) → K) (hz : z ∈ paramCriticalSet φ M u w) :
      π z ∈ weightedEDCriticalSet f (n - d) u w := by
    obtain ⟨hJx, -, hnsing⟩ := hreg z hz
    rw [mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff]
    refine ⟨⟨hf (z ∘ Sum.inl), hnsing⟩, ?_⟩
    rw [zariskiTangentSubspace_paramEvalMap_eq_range_jacobiMatrixAt hf hJx hnsing]
    rintro _ ⟨v, rfl⟩
    have horth : (TauCeti.jacobiMatrixAt φ (z ∘ Sum.inl))ᵀ.mulVec
        (fun i ↦ 2 * w i * (paramEvalMap φ (z ∘ Sum.inl) i - u i)) = 0 := by
      rw [mem_paramCriticalSet_iff.mp hz, Matrix.mulVec_mulVec,
        transpose_jacobiMatrixAt_mul_map_eval hM.1 (z ∘ Sum.inl), Matrix.zero_mulVec]
    have hsum := (sum_paramCritical_eq_zero_iff_transpose_jacobiMatrixAt_mulVec_eq_zero
      φ u w (z ∘ Sum.inl)).mpr horth
    calc
      ∑ i : Fin n, 2 * w i * (paramEvalMap φ (z ∘ Sum.inl) i - u i) *
          ((TauCeti.jacobiMatrixAt φ (z ∘ Sum.inl)).mulVec v i)
          = ∑ j : Fin d, v j * ∑ i : Fin n, 2 * w i * (paramEvalMap φ (z ∘ Sum.inl) i - u i) *
              eval (z ∘ Sum.inl) (pderiv j (φ i)) := by
            simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hsum j, mul_zero]
  have hfib_card (y : Fin n → K) (hy : y ∈ weightedEDCriticalSet f (n - d) u w) :
      {z ∈ paramCriticalSet φ M u w | π z = y}.Finite ∧
        {z ∈ paramCriticalSet φ M u w | π z = y}.ncard = δ := by
    have hex : ∀ x : {x : Fin d → K // paramEvalMap φ x = y}, ∃! lam : Fin (n - d) → K,
        (fun i ↦ 2 * w i * (paramEvalMap φ x.1 i - u i)) = (M.map (eval x.1)).mulVec lam := by
      rintro ⟨xval, hxval⟩; obtain ⟨hJx, hMx⟩ := (hfiber y hy).2.2 xval hxval
      rw [← transpose_jacobiMatrixAt_mulVec_eq_zero_iff_existsUnique_mulVec hM.1 hJx hMx,
        ← sum_paramCritical_eq_zero_iff_transpose_jacobiMatrixAt_mulVec_eq_zero]; intro j
      have htan : (fun i ↦ eval xval (pderiv j (φ i))) ∈
          zariskiTangentSubspace f (paramEvalMap φ xval) := by
        rw [mem_zariskiTangentSubspace_iff]; have hmul := jacobiMatrixAt_mul_param_eq_zero hf xval
        ext r; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, TauCeti.jacobiMatrixAt_apply]
          using congrFun (congrFun hmul r) j
      rw [hxval] at htan; simpa only [hxval] using
        (isWeightedEDCriticalPoint_iff.mp (mem_weightedEDCriticalSet_iff.mp hy)).2 _ htan
    choose lam hlam_eq hlam_uniq using hex
    let g : {x : Fin d → K // paramEvalMap φ x = y} → (Fin d ⊕ Fin (n - d) → K) :=
      fun x ↦ Sum.elim x.1 (lam x)
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Subtype.ext (funext fun j ↦ congrFun h (Sum.inl j))
    have hg_ran : Set.range g = {z ∈ paramCriticalSet φ M u w | π z = y} := by
      ext z; refine ⟨fun ⟨x, hz⟩ ↦ hz ▸ ⟨sumElim_mem_paramCriticalSet_iff.mpr (hlam_eq x), x.2⟩, ?_⟩
      rintro ⟨hz, hπz⟩; let x : {x : Fin d → K // paramEvalMap φ x = y} := ⟨z ∘ Sum.inl, hπz⟩
      have hlam_z := hlam_uniq x (z ∘ Sum.inr) (mem_paramCriticalSet_iff.mp hz)
      exact ⟨x, funext fun s ↦ by
        cases s with | inl _ => rfl | inr a => exact (congrFun hlam_z a).symm⟩
    have : Finite {x : Fin d → K // paramEvalMap φ x = y} := (hfiber y hy).1.to_subtype
    rw [← hg_ran]; refine ⟨Set.finite_range g, ?_⟩; rw [Set.ncard_range_of_injective hg_inj]
    change Nat.card ↑{x : Fin d → K | paramEvalMap φ x = y} = δ
    rw [Nat.card_coe_set_eq, (hfiber y hy).2.1]
  have hunion : paramCriticalSet φ M u w =
      ⋃ y ∈ hfin.toFinset, {z ∈ paramCriticalSet φ M u w | π z = y} := by
    ext z; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    exact ⟨fun hz ↦ ⟨π z, hmaps z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hP_fin : (paramCriticalSet φ M u w).Finite :=
    hunion ▸ hfin.toFinset.finite_toSet.biUnion fun y hy ↦ (hfib_card y (hfin.mem_toFinset.mp hy)).1
  refine ⟨hP_fin, ?_⟩
  let fibSet (y : {y // y ∈ hfin.toFinset}) := (hfib_card y.1 (hfin.mem_toFinset.mp y.2)).1.toFinset
  have htoFinset : hP_fin.toFinset = hfin.toFinset.attach.biUnion fibSet := by
    ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, fibSet]
    exact ⟨fun hz ↦ ⟨π z, hmaps z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  rw [Set.ncard_eq_toFinset_card _ hP_fin, Set.ncard_eq_toFinset_card _ hfin, htoFinset,
    Finset.card_biUnion]
  · have hsum_const : (∑ y ∈ hfin.toFinset.attach, (fibSet y).card) =
        ∑ _ ∈ hfin.toFinset.attach, δ := Finset.sum_congr rfl fun y _ ↦ by
      simp only [fibSet, ← Set.ncard_eq_toFinset_card]
      exact (hfib_card y.1 (hfin.mem_toFinset.mp y.2)).2
    rw [hsum_const, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  · intro y₁ _ y₂ _ hne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [fibSet, Set.Finite.mem_toFinset] at hz₁ hz₂
    exact hne (Subtype.ext (hz₁.2.symm.trans hz₂.2))

/-- **Birational Exactness (`δ = 1`)**: when every nonsingular weighted ED critical point has a
unique parameter preimage, `(paramCriticalSet φ M u w).ncard` equals
`(weightedEDCriticalSet f (n - d) u w).ncard`. -/
theorem ncard_paramCriticalSet_eq_ncard_weightedEDCriticalSet {u w : Fin n → K}
    (hM : IsKernelSyzygyMatrix φ M)
    (hf : ∀ x : Fin d → K, paramEvalMap φ x ∈ zeroLocus K (Ideal.span (Set.range f)))
    (hreg : ∀ z ∈ paramCriticalSet φ M u w,
      (TauCeti.jacobiMatrixAt φ (z ∘ Sum.inl)).rank = d ∧
        (M.map (eval (z ∘ Sum.inl))).rank = n - d ∧
        paramEvalMap φ (z ∘ Sum.inl) ∉ zeroLocus K (jacobiSingularIdeal f (n - d)))
    (hbirat : ∀ y ∈ weightedEDCriticalSet f (n - d) u w,
      (∃! x : Fin d → K, paramEvalMap φ x = y) ∧
        ∀ x : Fin d → K, paramEvalMap φ x = y →
          (TauCeti.jacobiMatrixAt φ x).rank = d ∧ (M.map (eval x)).rank = n - d)
    (hfin : (weightedEDCriticalSet f (n - d) u w).Finite) :
    (paramCriticalSet φ M u w).Finite ∧
      (paramCriticalSet φ M u w).ncard = (weightedEDCriticalSet f (n - d) u w).ncard := by
  have h := ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet (δ := 1) hM hf hreg
    (fun y hy ↦ by
      obtain ⟨⟨x₀, hx₀, huniq⟩, hrk⟩ := hbirat y hy
      have hset : {x : Fin d → K | paramEvalMap φ x = y} = {x₀} :=
        Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx.symm ▸ hx₀⟩
      exact ⟨hset ▸ Set.finite_singleton x₀, hset ▸ Set.ncard_singleton x₀, hrk⟩) hfin
  simpa only [one_mul] using h
end FiberDegreeTheorem

end Papers.arxiv_2607_13277
