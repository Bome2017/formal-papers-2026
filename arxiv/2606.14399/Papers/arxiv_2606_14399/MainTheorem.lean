module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.Defs
public import Papers.arxiv_2606_14399.MonicAndIzo
public import Papers.arxiv_2606_14399.DualStructure
public import Papers.arxiv_2606_14399.DoubleDualConj
public import Papers.arxiv_2606_14399.DoubleDual
public import Papers.arxiv_2606_14399.DoubleDualExt
public import Papers.arxiv_2606_14399.MonicALD
public import Papers.arxiv_2606_14399.UnitriangularTransfer

import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Algebraic Transfers and the Main Cartier--Nishi Theorem

This module completes the proof of Theorem 6.3 (`thm:main`) in `arXiv:2606.14399` over an
arbitrary base field $K$:
1. Exact invariance of the dual, double-dual, and inner-biderivation criteria under diagonal
   conjugation (`dualDrinfeld_diagConj`, `dualBideriv_diagConj`, `dblDualBideriv_diagConj`,
   `inDerIn_dblDual_diagConj_iff`).
2. Exact invariance of the inner-biderivation criterion under unitriangular shifts
   $\delta_0 \in \mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$ (`inDerIn_dblDual_of_inDerIn`).
3. Theorem 6.3 (`thm:main`, `main_theorem` and `main_theorem_of_diffConst`): Cartier--Nishi
   duality for all two-dimensional non-nilpotent triangular $t$-modules of rank $r_1 > r_2 > 1$
   allowing for ALD-biderivations.

## Main declarations

* `Papers.arxiv_2606_14399.diagConjDualMatrix`,
  `Papers.arxiv_2606_14399.diagConjDualMatrixInv`
* `Papers.arxiv_2606_14399.dualDrinfeld_diagConj`,
  `Papers.arxiv_2606_14399.dualBideriv_diagConj`,
  `Papers.arxiv_2606_14399.dblDualBideriv_diagConj`,
  `Papers.arxiv_2606_14399.inDerIn_dblDual_diagConj_iff`
* `Papers.arxiv_2606_14399.inDerIn_dblDual_of_inDerIn`
* `Papers.arxiv_2606_14399.main_theorem`,
  `Papers.arxiv_2606_14399.main_theorem_of_diffConst`

## Source correspondence

* `DDC.tex:779-807, 960-990, 1020-1026`: `dualDrinfeld_diagConj`, `dualBideriv_diagConj`,
  `dblDualBideriv_diagConj`, `inDerIn_dblDual_diagConj_iff`, `inDerIn_dblDual_of_inDerIn`,
  `main_theorem`, `main_theorem_of_diffConst`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Diagonal Conjugation Invariance for Dual and Double-Dual Biderivations -/

section DiagonalConjugation

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma frobPow_ne_zero {L : Type w} [Field L] [Algebra F L] (k : ℕ) {a : L} (ha : a ≠ 0) :
    frobPow F L k a ≠ 0 := frobPow_apply F L k a ▸ pow_ne_zero _ ha

private lemma bc_pos {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree := by
  rw [natDegree_baseChangeAlgHom]; exact ψ.pos_rank

private lemma bc_rank {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
    ← DrinfeldModule.rank_def]

private lemma algMap_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (a : K) :
    (Algebra.algHom F K L) (frobPow F K k a) = frobPow F L k ((Algebra.algHom F K L) a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]

private lemma eval_C_mul (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (a : K) (p : FrobeniusSkewPoly F K) (x : L) :
    evalLinearHom F K L (C a * p) x = (Algebra.algHom F K L) a * evalLinearHom F K L p x := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]; rfl

private lemma eval_mul_C (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (p : FrobeniusSkewPoly F K) (b : K) (x : L) :
    evalLinearHom F K L (p * C b) x = evalLinearHom F K L p ((Algebra.algHom F K L) b * x) := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]; rfl

private lemma coeff_C_mul_X_pow_aux {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]

private lemma coeff_mul_C {L : Type w} [Field L] [Algebra F L] (p : FrobeniusSkewPoly F L)
    (b : L) (n : ℕ) : (p * C b).coeff n = p.coeff n * frobPow F L n b := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m c p _ _ ih =>
    rw [add_mul, coeff_add, ih, coeff_add, ← C_mul_X_pow_eq_monomial, mul_assoc, tau_pow_mul_C,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow_aux, coeff_C_mul_X_pow_aux, add_mul]
    split_ifs with h <;> simp [h]

private lemma coeff_C_mul_mul_C {L : Type w} [Field L] [Algebra F L] (a b : L)
    (p : FrobeniusSkewPoly F L) (n : ℕ) :
    (C a * p * C b).coeff n = a * p.coeff n * frobPow F L n b := by
  rw [mul_assoc, coeff_C_mul, coeff_mul_C, mul_assoc]

private lemma diagConjDrinfeld_leadCoeff {θ : K} (ψ : DrinfeldModule F K θ) (μ : K)
    (hμ : μ ≠ 0) :
    (diagConjDrinfeld ψ μ hμ).leadCoeff = μ * ψ.leadCoeff * (frobPow F K ψ.rank μ)⁻¹ := by
  have hdeg : (diagConjDrinfeld ψ μ hμ).atT.natDegree = ψ.rank := by
    rw [← DrinfeldModule.rank_def, diagConjDrinfeld_rank]
  rw [DrinfeldModule.leadCoeff_def, leadingCoeff_def, hdeg, diagConjDrinfeld_atT,
    coeff_C_mul_mul_C, map_inv₀, ψ.rank_def, ← leadingCoeff_def, ← ψ.leadCoeff_def]

/-- Diagonal change-of-basis matrix on dual coordinates induced by `diagConjDrinfeld ψ μ hμ`. -/
def diagConjDualMatrix {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (_hμ : μ ≠ 0) :
    Matrix (Fin ((diagConjDrinfeld ψ μ _hμ).rank - 1)) (Fin (ψ.rank - 1))
      (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦ if i.1 = j.1 then C ((frobPow F K (i.1 + 1) μ)⁻¹) else 0

/-- Inverse of `diagConjDualMatrix ψ μ hμ`. -/
def diagConjDualMatrixInv {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (_hμ : μ ≠ 0) :
    Matrix (Fin (ψ.rank - 1)) (Fin ((diagConjDrinfeld ψ μ _hμ).rank - 1))
      (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦ if i.1 = j.1 then C (frobPow F K (i.1 + 1) μ) else 0

@[simp, grind =]
theorem diagConjDualMatrix_apply {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0)
    (i : Fin ((diagConjDrinfeld ψ μ hμ).rank - 1)) (j : Fin (ψ.rank - 1)) :
    diagConjDualMatrix ψ μ hμ i j = if i.1 = j.1 then C ((frobPow F K (i.1 + 1) μ)⁻¹) else 0 := by
  rfl

@[simp, grind =]
theorem diagConjDualMatrixInv_apply {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0)
    (i : Fin (ψ.rank - 1)) (j : Fin ((diagConjDrinfeld ψ μ hμ).rank - 1)) :
    diagConjDualMatrixInv ψ μ hμ i j = if i.1 = j.1 then C (frobPow F K (i.1 + 1) μ) else 0 := by
  rfl

theorem diagConjDualMatrix_mul_inv {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0) :
    diagConjDualMatrix ψ μ hμ * diagConjDualMatrixInv ψ μ hμ = 1 := by
  have hrk := diagConjDrinfeld_rank ψ μ hμ
  refine Matrix.ext fun i k ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨i.1, hrk ▸ i.isLt⟩
    (fun m _ hm ↦ by
      rw [diagConjDualMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hm, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp only [diagConjDualMatrix_apply, diagConjDualMatrixInv_apply, ↓reduceIte]
  rcases eq_or_ne i k with rfl | hne
  · simp [← C_mul, inv_mul_cancel₀ (frobPow_ne_zero (i.1 + 1) hμ), C_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hne), mul_zero]; simp [hne]

theorem diagConjDualMatrixInv_mul {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0) :
    diagConjDualMatrixInv ψ μ hμ * diagConjDualMatrix ψ μ hμ = 1 := by
  have hrk := diagConjDrinfeld_rank ψ μ hμ
  refine Matrix.ext fun i k ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ⟨i.1, hrk.symm ▸ i.isLt⟩
    (fun m _ hm ↦ by
      rw [diagConjDualMatrixInv_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hm, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp only [diagConjDualMatrixInv_apply, diagConjDualMatrix_apply, ↓reduceIte]
  rcases eq_or_ne i k with rfl | hne
  · simp [← C_mul, mul_inv_cancel₀ (frobPow_ne_zero (i.1 + 1) hμ), C_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hne), mul_zero]; simp [hne]

/-- Conjugating a Drinfeld module $\psi$ by $\mu \ne 0$ conjugates $\psi^\vee$ by
`diagConjDualMatrix ψ μ hμ`. -/
theorem dualDrinfeld_diagConj {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (μ : K) (hμ : μ ≠ 0) :
    diagConjDualMatrix ψ μ hμ * (dualDrinfeld ψ).atT =
      (dualDrinfeld (diagConjDrinfeld ψ μ hμ)).atT * diagConjDualMatrix ψ μ hμ := by
  let ψ' := diagConjDrinfeld ψ μ hμ
  have hrk : (diagConjDrinfeld ψ μ hμ).rank = ψ.rank := diagConjDrinfeld_rank ψ μ hμ
  have hlc' := diagConjDrinfeld_leadCoeff ψ μ hμ
  have hfp_inv (k : ℕ) : (frobPow F K k μ)⁻¹ = frobPow F K k (μ⁻¹) := (map_inv₀ _ _).symm
  have hX_C (k : ℕ) : (X : FrobeniusSkewPoly F K) * C ((frobPow F K k μ)⁻¹) =
      C ((frobPow F K (k + 1) μ)⁻¹) * X := by
    rw [tau_mul_C, hfp_inv, ← frobPow_add, add_comm 1 k, ← hfp_inv]
  have hX2_C (k : ℕ) : (X : FrobeniusSkewPoly F K) ^ 2 * C ((frobPow F K k μ)⁻¹) =
      C ((frobPow F K (k + 2) μ)⁻¹) * X ^ 2 := by
    rw [tau_pow_mul_C, hfp_inv, ← frobPow_add, add_comm 2 k, ← hfp_inv]
  refine Matrix.ext fun i m ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single ⟨i.1, hrk ▸ i.isLt⟩
      (fun k _ hk ↦ by
        rw [diagConjDualMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
    Finset.sum_eq_single ⟨m.1, hrk.symm ▸ m.isLt⟩
      (fun k _ hk ↦ by
        rw [diagConjDualMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp only [diagConjDualMatrix_apply, dualDrinfeld_atT, dualDrinfeldMatrix_apply, ↓reduceIte]
  have hmk : m.1 + 1 < (diagConjDrinfeld ψ μ hμ).rank - 1 ↔ m.1 + 1 < ψ.rank - 1 := by rw [hrk]
  by_cases hm : m.1 + 1 < ψ.rank - 1
  · simp only [hm, hmk, ↓reduceIte, mul_add]
    by_cases h1 : i.1 = m.1
    · simp [h1, ← C_mul, mul_comm]
    · by_cases h2 : i.1 = m.1 + 1 <;> simp [h1, h2, hX_C]
  · have hm_eq : m.1 = ψ.rank - 2 := by have := m.isLt; omega
    have hm_not : ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) := by omega
    have hm_not' : ¬ (m.1 + 1 < (diagConjDrinfeld ψ μ hμ).rank - 1) := by rw [hrk]; exact hm
    simp only [hm_not', ↓reduceIte, hm]
    simp only [hm_eq, mul_add, mul_sub, add_mul, sub_mul]
    have h1 : (if i.1 = ψ.rank - 2 then C ((frobPow F K (i.1 + 1) μ)⁻¹) * C θ else 0) =
        if i.1 = ψ.rank - 2 then (C θ : FrobeniusSkewPoly F K) *
          C ((frobPow F K (ψ.rank - 2 + 1) μ)⁻¹) else 0 := by
      split_ifs with hi
      · rw [hi, ← C_mul, ← C_mul, mul_comm]
      · rfl
    have h2 : C ((frobPow F K (i.1 + 1) μ)⁻¹) *
          (C (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * (X : FrobeniusSkewPoly F K)) =
        C (ψ'.atT.coeff (i.1 + 1) / ψ'.leadCoeff) * (X : FrobeniusSkewPoly F K) *
          C ((frobPow F K (ψ.rank - 2 + 1) μ)⁻¹) := by
      rw [mul_assoc (C (ψ'.atT.coeff _ / _)), hX_C, ← mul_assoc (C _), ← mul_assoc (C _),
        ← C_mul, ← C_mul, show ψ.rank - 2 + 1 + 1 = ψ.rank by omega]
      dsimp [ψ']
      rw [diagConjDrinfeld_atT, coeff_C_mul_mul_C, hlc', ← hfp_inv (i.1 + 1)]
      have hμ0 : frobPow F K (i.1 + 1) μ ≠ 0 := frobPow_ne_zero _ hμ
      have hμr : frobPow F K ψ.rank μ ≠ 0 := frobPow_ne_zero _ hμ
      have ha : ψ.leadCoeff ≠ 0 := DrinfeldModule.leadCoeff_ne_zero F K ψ
      congr 1; field_simp
    have h3 : (if i.1 = 0 then C ((frobPow F K (i.1 + 1) μ)⁻¹) *
          (C (frobPow F K 1 ψ.leadCoeff)⁻¹ * (X : FrobeniusSkewPoly F K) ^ 2) else 0) =
        if i.1 = 0 then C (frobPow F K 1 ψ'.leadCoeff)⁻¹ * (X : FrobeniusSkewPoly F K) ^ 2 *
          C ((frobPow F K (ψ.rank - 2 + 1) μ)⁻¹) else 0 := by
      split_ifs with hi
      · rw [hi, mul_assoc (C _), hX2_C, ← mul_assoc (C _), ← mul_assoc (C _), ← C_mul, ← C_mul,
          show ψ.rank - 2 + 1 + 2 = ψ.rank + 1 by omega]
        dsimp [ψ']
        refine congrArg (· * (X : FrobeniusSkewPoly F K) ^ 2) (congrArg C ?_)
        rw [hlc']; simp only [frobPow_apply, mul_pow, inv_pow, ← pow_mul, pow_succ, pow_zero,
          one_mul]
        have ha : ψ.leadCoeff ≠ 0 := DrinfeldModule.leadCoeff_ne_zero F K ψ
        field_simp
      · rfl
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, hrk]
    rw [h1, h2, h3]

private lemma dualDrinfeld_diagConj_inv {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (μ : K) (hμ : μ ≠ 0) :
    (dualDrinfeld ψ).atT * diagConjDualMatrixInv ψ μ hμ =
      diagConjDualMatrixInv ψ μ hμ * (dualDrinfeld (diagConjDrinfeld ψ μ hμ)).atT := by
  have h := congrArg (fun M ↦ diagConjDualMatrixInv ψ μ hμ * M * diagConjDualMatrixInv ψ μ hμ)
    (dualDrinfeld_diagConj ψ hr μ hμ)
  rw [← Matrix.mul_assoc (diagConjDualMatrixInv ψ μ hμ) (diagConjDualMatrix ψ μ hμ),
    diagConjDualMatrixInv_mul, Matrix.one_mul, ← Matrix.mul_assoc (diagConjDualMatrixInv ψ μ hμ),
    Matrix.mul_assoc _ (diagConjDualMatrix ψ μ hμ), diagConjDualMatrix_mul_inv,
    Matrix.mul_one] at h
  exact h

/-- Diagonal conjugation invariance of `dualBideriv` (`DDC.tex:779-807`). -/
theorem dualBideriv_diagConj {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    {δ : FrobeniusSkewPoly F K} (hδ : diffConstAlgHom F K δ = 0)
    {μ ξ : K} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    dualBideriv (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ) (C μ * δ * C (ξ⁻¹)) =
      diagConjDualMatrix ψ₂ ξ hξ * dualBideriv ψ₁ ψ₂ δ * diagConjDualMatrixInv ψ₁ μ hμ := by
  let ψ₁' := diagConjDrinfeld ψ₁ μ hμ; let ψ₂' := diagConjDrinfeld ψ₂ ξ hξ
  have hrk₁ : ψ₁'.rank = ψ₁.rank := diagConjDrinfeld_rank ψ₁ μ hμ
  have hrk₂ : ψ₂'.rank = ψ₂.rank := diagConjDrinfeld_rank ψ₂ ξ hξ
  have hdiff' : diffConstAlgHom F K (C μ * δ * C (ξ⁻¹)) = 0 := by simp [hδ]
  let L := AlgebraicClosure K
  have : Infinite L := infinite_of_isAlgClosed L
  let f := Algebra.algHom F K L
  let ψ₂L := ψ₂.baseChange f (bc_pos ψ₂ f)
  let ψ₂'L := ψ₂'.baseChange f (bc_pos ψ₂' f)
  have hr₂L : 2 ≤ ψ₂L.rank := by rw [bc_rank]; exact hr₂
  have hr₂'L : 2 ≤ ψ₂'L.rank := by rw [bc_rank, hrk₂]; exact hr₂
  have hlast (c : L) :
      (∑ i : Fin (ψ₂'.rank - 1), C (evalLinearHom F K L (dualBideriv ψ₁' ψ₂'
        (C μ * δ * C (ξ⁻¹)) i ⟨ψ₁'.rank - 2, by rw [hrk₁]; omega⟩) c) * X ^ (i.1 + 1) :
        FrobeniusSkewPoly F L) =
      (∑ i : Fin (ψ₂'.rank - 1), C (evalLinearHom F K L
        ((diagConjDualMatrix ψ₂ ξ hξ * dualBideriv ψ₁ ψ₂ δ * diagConjDualMatrixInv ψ₁ μ hμ)
          i ⟨ψ₁'.rank - 2, by rw [hrk₁]; omega⟩) c) * X ^ (i.1 + 1) :
        FrobeniusSkewPoly F L) := by
    let c₀ : L := f (frobPow F K (ψ₁.rank - 1) μ) * c
    have hc₀ : c₀ ^ Nat.card F = f (frobPow F K ψ₁.rank μ) * c ^ Nat.card F := by
      dsimp [c₀]
      rw [mul_pow, ← frobPow_one (F := F) (K := L), ← algMap_frobPow, ← frobPow_add,
        show 1 + (ψ₁.rank - 1) = ψ₁.rank by omega]
    have hcoeff_eq : c ^ Nat.card F / f ψ₁'.leadCoeff * f μ = c₀ ^ Nat.card F / f ψ₁.leadCoeff := by
      rw [hc₀, diagConjDrinfeld_leadCoeff ψ₁ μ hμ, map_mul, map_mul, map_inv₀]
      have hμ0 : f μ ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hμ
      have ha0 : f ψ₁.leadCoeff ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr
        (DrinfeldModule.leadCoeff_ne_zero _ _ _)
      have hfp0 : f (frobPow F K ψ₁.rank μ) ≠ 0 :=
        (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr (frobPow_ne_zero _ hμ)
      field_simp
    have hspec := dualBideriv_eval_spec ψ₁ ψ₂ δ hr₁ hr₂ hδ L c₀
    let P_orig : FrobeniusSkewPoly F L := ∑ i : Fin (ψ₂.rank - 1),
      C (evalLinearHom F K L (dualBideriv ψ₁ ψ₂ δ i ⟨ψ₁.rank - 2, by omega⟩) c₀) * X ^ (i.1 + 1)
    have hq_orig := quotModDrinfeld_add_remModDrinfeld ψ₂L hr₂L
      (-(C (c₀ ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ))
    rw [← hspec] at hq_orig
    set q := quotModDrinfeld ψ₂L hr₂L
      (-(C (c₀ ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ))
    have hmul_eq : -(C (c ^ Nat.card F / f ψ₁'.leadCoeff) *
          baseChangeAlgHom F K f (C μ * δ * C (ξ⁻¹))) =
        (q * C ((f ξ)⁻¹) * ψ₂'L.atT - (C (f θ) + X) * (q * C ((f ξ)⁻¹))) +
          P_orig * C ((f ξ)⁻¹) := by
      have hlhs : -(C (c ^ Nat.card F / f ψ₁'.leadCoeff) *
          baseChangeAlgHom F K f (C μ * δ * C (ξ⁻¹))) =
          -(C (c₀ ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ) * C ((f ξ)⁻¹) := by
        simp only [map_mul, baseChangeAlgHom_C, map_inv₀]
        rw [← mul_assoc (C (c ^ Nat.card F / f ψ₁'.leadCoeff)),
          ← mul_assoc (C (c ^ Nat.card F / f ψ₁'.leadCoeff)), ← C_mul, hcoeff_eq]
        simp only [neg_mul, mul_assoc]
      have hψ2' : ψ₂'L.atT = C (f ξ) * ψ₂L.atT * C ((f ξ)⁻¹) := by
        dsimp [ψ₂'L, ψ₂L, ψ₂']
        rw [DrinfeldModule.baseChange_atT, DrinfeldModule.baseChange_atT, diagConjDrinfeld_atT,
          map_mul, map_mul, baseChangeAlgHom_C, baseChangeAlgHom_C, map_inv₀]
      have hξL : f ξ ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hξ
      have hCξ : (C ((f ξ)⁻¹) : FrobeniusSkewPoly F L) * C (f ξ) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hξL, C_one]
      have hsub : (q * C ((f ξ)⁻¹) * ψ₂'L.atT - (C (f θ) + X) * (q * C ((f ξ)⁻¹))) +
          P_orig * C ((f ξ)⁻¹) =
          ((q * ψ₂L.atT - (C (f θ) + X) * q) + P_orig) * C ((f ξ)⁻¹) := by
        rw [hψ2', mul_assoc q (C ((f ξ)⁻¹)) (C (f ξ) * ψ₂L.atT * C ((f ξ)⁻¹)),
          ← mul_assoc (C ((f ξ)⁻¹)) (C (f ξ) * ψ₂L.atT) (C ((f ξ)⁻¹)),
          ← mul_assoc (C ((f ξ)⁻¹)) (C (f ξ)) ψ₂L.atT, hCξ, one_mul,
          ← mul_assoc q ψ₂L.atT (C ((f ξ)⁻¹)), ← mul_assoc (C (f θ) + X) q (C ((f ξ)⁻¹)),
          ← sub_mul, ← add_mul]
      rw [hlhs, hsub, hq_orig]
    have hP_rhs : P_orig * C ((f ξ)⁻¹) = ∑ i : Fin (ψ₂'.rank - 1), C (evalLinearHom F K L
        ((diagConjDualMatrix ψ₂ ξ hξ * dualBideriv ψ₁ ψ₂ δ * diagConjDualMatrixInv ψ₁ μ hμ)
          i ⟨ψ₁'.rank - 2, by rw [hrk₁]; omega⟩) c) * X ^ (i.1 + 1) := by
      dsimp [P_orig]; rw [Finset.sum_mul]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, hrk₂.symm ▸ i.isLt⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, hrk₂ ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
      have hmat : (diagConjDualMatrix ψ₂ ξ hξ * dualBideriv ψ₁ ψ₂ δ * diagConjDualMatrixInv ψ₁ μ hμ)
          ⟨i.1, hrk₂.symm ▸ i.isLt⟩ ⟨ψ₁'.rank - 2, by rw [hrk₁]; omega⟩ =
          C ((frobPow F K (i.1 + 1) ξ)⁻¹) *
            dualBideriv ψ₁ ψ₂ δ i ⟨ψ₁.rank - 2, by omega⟩ * C (frobPow F K (ψ₁.rank - 1) μ) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨ψ₁.rank - 2, by omega⟩
            (fun k _ hk ↦ by
              rw [diagConjDualMatrixInv_apply]
              split_ifs with heq
              · exact absurd (Fin.ext (by dsimp at heq ⊢; omega)) hk
              · exact mul_zero _)
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
          Matrix.mul_apply, Finset.sum_eq_single i
            (fun k _ hk ↦ by
              rw [diagConjDualMatrix_apply]
              split_ifs with heq
              · exact absurd (Fin.ext (by dsimp at heq; exact heq.symm)) hk
              · exact zero_mul _)
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp only [diagConjDualMatrix_apply, diagConjDualMatrixInv_apply, ↓reduceIte, hrk₁,
          show ψ₁.rank - 2 + 1 = ψ₁.rank - 1 by omega]
      rw [hmat, eval_mul_C, eval_C_mul, mul_assoc (C _), tau_pow_mul_C, ← mul_assoc (C _),
        ← C_mul, ← map_inv₀ f ξ, ← algMap_frobPow L (i.1 + 1) (ξ⁻¹),
        map_inv₀ (frobPow F K (i.1 + 1)) ξ, mul_comm _ (f ((frobPow F K (i.1 + 1) ξ)⁻¹))]
    have hdeg_rhs : (P_orig * C ((f ξ)⁻¹)).natDegree < ψ₂'L.rank := by
      have hC0 : (C ((f ξ)⁻¹) : FrobeniusSkewPoly F L) ≠ 0 := fun h0 ↦
        (inv_ne_zero ((map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hξ))
          (by simpa using congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff 0) h0)
      by_cases hP0 : P_orig = 0
      · simp [hP0, DrinfeldModule.rank_pos ψ₂'L]
      · rw [natDegree_mul_of_ne_zero hP0 hC0, natDegree_C, add_zero, bc_rank, hrk₂,
          ← bc_rank ψ₂ f (bc_pos ψ₂ f)]
        dsimp [P_orig]; rw [hspec]
        exact remModDrinfeld_natDegree_lt ψ₂L hr₂L _
    rw [← hP_rhs, dualBideriv_eval_spec ψ₁' ψ₂' (C μ * δ * C (ξ⁻¹)) (hrk₁ ▸ hr₁) (hrk₂ ▸ hr₂)
      hdiff' L c]
    exact (eq_quotModDrinfeld_and_remModDrinfeld ψ₂'L hr₂'L (q * C ((f ξ)⁻¹))
      (P_orig * C ((f ξ)⁻¹)) hdeg_rhs hmul_eq).2.symm
  refine Matrix.ext fun i j ↦ ?_
  by_cases hj : j.1 + 1 < ψ₁'.rank - 1
  · rw [dualBideriv_eq_zero_of_ne_last ψ₁' ψ₂' _ i j hj]
    symm; rw [Matrix.mul_apply,
      Finset.sum_eq_single ⟨j.1, hrk₁ ▸ j.isLt⟩
        (fun k _ hk ↦ by
          rw [diagConjDualMatrixInv_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
      Matrix.mul_apply,
      Finset.sum_eq_single ⟨i.1, hrk₂ ▸ i.isLt⟩
        (fun k _ hk ↦ by
          rw [diagConjDualMatrix_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    have hj' : j.1 + 1 < ψ₁.rank - 1 := hrk₁ ▸ hj
    simp [dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ δ ⟨i.1, hrk₂ ▸ i.isLt⟩ ⟨j.1, hrk₁ ▸ j.isLt⟩ hj']
  · have hj_lt : j.1 < ψ₁.rank - 1 := hrk₁ ▸ j.isLt
    have hj_not : ¬ (j.1 + 1 < ψ₁.rank - 1) := by omega
    have hj_eq : j = ⟨ψ₁'.rank - 2, by rw [hrk₁]; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq, ← sub_eq_zero]
    refine eq_zero_of_evalLinearHom_eq_zero (F := F) (K := K) L fun c ↦ ?_
    have hcoeff := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff (i.1 + 1)) (hlast c)
    simp only [finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by omega)) hk) (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
      Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (by omega)) hk) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hcoeff
    simp only [↓reduceIte] at hcoeff
    simpa [map_sub] using sub_eq_zero.mpr hcoeff

/-- Diagonal conjugation invariance of `dblDualBideriv` (`DDC.tex:779-807`). -/
theorem dblDualBideriv_diagConj {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    {Δ : Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K)}
    (hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0)
    {μ ξ : K} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    dblDualBideriv (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ)
        (diagConjDualMatrix ψ₂ ξ hξ * Δ * diagConjDualMatrixInv ψ₁ μ hμ) =
      C (frobPow F K ψ₁.rank μ) * dblDualBideriv ψ₁ ψ₂ Δ * C ((frobPow F K ψ₂.rank ξ)⁻¹) := by
  let ψ₁' := diagConjDrinfeld ψ₁ μ hμ; let ψ₂' := diagConjDrinfeld ψ₂ ξ hξ
  let Q₁inv := diagConjDualMatrixInv ψ₁ μ hμ; let Q₂ := diagConjDualMatrix ψ₂ ξ hξ
  let Δ' := Q₂ * Δ * Q₁inv
  let P := C (frobPow F K ψ₁.rank μ) * dblDualBideriv ψ₁ ψ₂ Δ * C ((frobPow F K ψ₂.rank ξ)⁻¹)
  have hrk₁ : ψ₁'.rank = ψ₁.rank := diagConjDrinfeld_rank ψ₁ μ hμ
  have hrk₂ : ψ₂'.rank = ψ₂.rank := diagConjDrinfeld_rank ψ₂ ξ hξ
  have hΔ' : ∀ i j, diffConstAlgHom F K (Δ' i j) = 0 := fun i j ↦ by
    dsimp [Δ']; rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply, map_mul, map_sum, Finset.sum_eq_zero fun m _ ↦ ?_, zero_mul]
    simp only [Q₂, diagConjDualMatrix_apply]; split_ifs <;> simp [hΔ]
  symm
  rw [dblDualBideriv_unique_of_inner ψ₁' ψ₂' (hrk₁ ▸ hr₁) (hrk₂ ▸ hr₂) Δ' hΔ' P]
  intro L _ _ _ _ c
  let f := Algebra.algHom F K L
  have hfp_f (k : ℕ) (a : K) : f (frobPow F K k a) = frobPow F L k (f a) := algMap_frobPow L k a
  let c' : L := f ((frobPow F K ψ₂.rank ξ)⁻¹) * c
  obtain ⟨U, hU⟩ := dblDualBideriv_spec ψ₁ ψ₂ hr₁ hr₂ Δ hΔ L c'
  let Q₁invL := Q₁inv.map (baseChangeAlgHom F K f)
  let Q₂L := Q₂.map (baseChangeAlgHom F K f)
  refine ⟨U * Q₁invL, ?_⟩
  have hU' := congrArg (· * Q₁invL) hU
  have hcomm : ((dualDrinfeld ψ₁).baseChange f).atT * Q₁invL =
      Q₁invL * ((dualDrinfeld ψ₁').baseChange f).atT := by
    have h0 := congrArg (Matrix.map · (baseChangeAlgHom F K f))
      (dualDrinfeld_diagConj_inv ψ₁ hr₁ μ hμ)
    simpa [Q₁invL, TModule.baseChange_atT, Matrix.map_mul] using h0
  simp_rw [Matrix.sub_mul] at hU'
  rw [Matrix.mul_assoc U, hcomm, ← Matrix.mul_assoc U,
    Matrix.mul_assoc ((carlitzTModule F L (f θ)).toTModule.atT)] at hU'
  rw [← hU']; congr 1
  · rw [Matrix.neg_mul]; congr 1
    have hrv : rowV F ψ₂'.rank (c ^ Nat.card F * f (frobPow F K 1 ψ₂'.leadCoeff)) 0 * Q₂L =
        rowV F ψ₂.rank (c' ^ Nat.card F * f (frobPow F K 1 ψ₂.leadCoeff)) 0 := by
      refine Matrix.ext fun i k ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨k.1, hrk₂.symm ▸ k.isLt⟩
        (fun m _ hm ↦ by
          simp only [Q₂L, Matrix.map_apply, Q₂, diagConjDualMatrix_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hm,
            map_zero, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [rowV_apply, pow_zero, mul_one, Matrix.map_apply, Q₂L, Q₂, diagConjDualMatrix_apply,
        ↓reduceIte, baseChangeAlgHom_C, ← C_mul]
      congr 1
      have hlc2' : ψ₂'.leadCoeff = ξ * ψ₂.leadCoeff * (frobPow F K ψ₂.rank ξ)⁻¹ :=
        diagConjDrinfeld_leadCoeff ψ₂ ξ hξ
      dsimp [c']
      simp only [frobPow_apply, map_mul, map_inv₀, map_pow, hlc2', mul_pow, inv_pow, ← pow_mul]
      have hξ0 : f ξ ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hξ
      have hq1 : Nat.card F ^ k.1 * Nat.card F ^ 1 = Nat.card F ^ (k.1 + 1) := by
        rw [pow_one, ← pow_succ]
      have hq2 : Nat.card F ^ k.1 * (Nat.card F ^ 1 * Nat.card F ^ ψ₂.rank) =
          Nat.card F ^ k.1 * (Nat.card F ^ ψ₂.rank * Nat.card F) := by
        rw [pow_one, mul_comm (Nat.card F)]
      rw [hq1, hq2]
      have hpow0 : f ξ ^ Nat.card F ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hξ0
      field_simp
    have hΔ'_L : Δ'.map (baseChangeAlgHom F K f) =
        Q₂L * Δ.map (baseChangeAlgHom F K f) * Q₁invL := by
      simp [Δ', Matrix.map_mul, Q₂L, Q₁invL]
    rw [hΔ'_L, ← Matrix.mul_assoc _ _ Q₁invL, ← Matrix.mul_assoc _ Q₂L, hrv]
  · refine Matrix.ext fun i j ↦ ?_; obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_eq_single ⟨ψ₁.rank - 2, by omega⟩
        (fun k _ hk ↦ by
          by_cases hkl : k.1 + 1 < ψ₁.rank - 1
          · simp [hkl]
          · exact absurd (Fin.ext (by have := k.isLt; dsimp; omega)) hk)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp only [Matrix.map_apply, Matrix.of_apply, Q₁invL, Q₁inv, diagConjDualMatrixInv_apply, hrk₁]
    by_cases hj : j.1 + 1 < ψ₁.rank - 1
    · have hj_lt' : j.1 < ψ₁.rank - 1 := hrk₁ ▸ j.isLt
      simp [hj, show ψ₁.rank - 2 ≠ j.1 by omega]
    · have hj_lt' : j.1 < ψ₁.rank - 1 := hrk₁ ▸ j.isLt
      have hj_eq : ψ₁.rank - 2 = j.1 := by omega
      simp only [← hj_eq, show ¬ ψ₁.rank - 2 + 1 < ψ₁.rank - 1 by omega, ↓reduceIte,
        baseChangeAlgHom_C]
      rw [mul_assoc (C _), tau_mul_C, ← mul_assoc (C _), ← C_mul,
        ← hfp_f, ← frobPow_add, show 1 + (ψ₁.rank - 2 + 1) = ψ₁.rank by omega]
      congr 2; dsimp [P]
      rw [eval_mul_C, eval_C_mul, mul_comm (f (frobPow F K ψ₁.rank μ))]

private lemma C_mul_C_inv_mul {a : K} (ha : a ≠ 0) (p : FrobeniusSkewPoly F K) :
    C a * (C (a⁻¹) * p) = p := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_one, one_mul]

private lemma C_inv_mul_C_mul {a : K} (ha : a ≠ 0) (p : FrobeniusSkewPoly F K) :
    C (a⁻¹) * (C a * p) = p := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_one, one_mul]

private lemma mul_C_mul_C_inv {a : K} (ha : a ≠ 0) (p : FrobeniusSkewPoly F K) :
    p * C a * C (a⁻¹) = p := by rw [mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_one, mul_one]

private lemma mul_C_inv_mul_C {a : K} (ha : a ≠ 0) (p : FrobeniusSkewPoly F K) :
    p * C (a⁻¹) * C a = p := by rw [mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_one, mul_one]

private lemma inDerIn_C_mul_iff {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {γ : FrobeniusSkewPoly F K} {μ ξ : K} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    InDerIn (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ) (C μ * γ * C (ξ⁻¹)) ↔
      InDerIn ψ₁ ψ₂ γ := by
  have h1 : (C (ξ⁻¹) : FrobeniusSkewPoly F K) * C ξ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hξ, C_one]
  have h2 : (C (μ⁻¹) : FrobeniusSkewPoly F K) * C μ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hμ, C_one]
  rw [inDerIn_iff, inDerIn_iff]; constructor
  · rintro ⟨u', hu'⟩; refine ⟨C (μ⁻¹) * u' * C ξ, ?_⟩
    have h := congrArg (fun p ↦ C (μ⁻¹) * p * C ξ) hu'
    simp only [diagConjDrinfeld_atT, mul_sub, sub_mul] at h
    have hlhs : C (μ⁻¹) * (C μ * γ * C (ξ⁻¹)) * C ξ = γ := by
      calc C (μ⁻¹) * (C μ * γ * C (ξ⁻¹)) * C ξ
          = (C (μ⁻¹) * C μ) * γ * (C (ξ⁻¹) * C ξ) := by simp only [mul_assoc]
        _ = γ := by rw [h2, h1, one_mul, mul_one]
    have hrhs1 : C (μ⁻¹) * (u' * (C ξ * ψ₂.atT * C (ξ⁻¹))) * C ξ =
        C (μ⁻¹) * u' * C ξ * ψ₂.atT := by
      calc C (μ⁻¹) * (u' * (C ξ * ψ₂.atT * C (ξ⁻¹))) * C ξ
          = C (μ⁻¹) * u' * C ξ * ψ₂.atT * (C (ξ⁻¹) * C ξ) := by simp only [mul_assoc]
        _ = C (μ⁻¹) * u' * C ξ * ψ₂.atT := by rw [h1, mul_one]
    have hrhs2 : C (μ⁻¹) * (C μ * ψ₁.atT * C (μ⁻¹) * u') * C ξ =
        ψ₁.atT * (C (μ⁻¹) * u' * C ξ) := by
      calc C (μ⁻¹) * (C μ * ψ₁.atT * C (μ⁻¹) * u') * C ξ
          = (C (μ⁻¹) * C μ) * ψ₁.atT * (C (μ⁻¹) * u' * C ξ) := by simp only [mul_assoc]
        _ = ψ₁.atT * (C (μ⁻¹) * u' * C ξ) := by rw [h2, one_mul]
    rw [hlhs, hrhs1, hrhs2] at h; exact h
  · rintro ⟨u, rfl⟩; refine ⟨C μ * u * C (ξ⁻¹), ?_⟩
    simp only [diagConjDrinfeld_atT, mul_sub, sub_mul]
    have hs1 : C μ * (u * ψ₂.atT) * C (ξ⁻¹) =
        C μ * u * C (ξ⁻¹) * (C ξ * ψ₂.atT * C (ξ⁻¹)) := by
      calc C μ * (u * ψ₂.atT) * C (ξ⁻¹)
          = C μ * u * 1 * ψ₂.atT * C (ξ⁻¹) := by simp only [mul_one, mul_assoc]
        _ = C μ * u * (C (ξ⁻¹) * C ξ) * ψ₂.atT * C (ξ⁻¹) := by rw [h1]
        _ = C μ * u * C (ξ⁻¹) * (C ξ * ψ₂.atT * C (ξ⁻¹)) := by simp only [mul_assoc]
    have hs2 : C μ * (ψ₁.atT * u) * C (ξ⁻¹) =
        C μ * ψ₁.atT * C (μ⁻¹) * (C μ * u * C (ξ⁻¹)) := by
      calc C μ * (ψ₁.atT * u) * C (ξ⁻¹)
          = C μ * ψ₁.atT * 1 * (u * C (ξ⁻¹)) := by simp only [mul_one, mul_assoc]
        _ = C μ * ψ₁.atT * (C (μ⁻¹) * C μ) * (u * C (ξ⁻¹)) := by rw [h2]
        _ = C μ * ψ₁.atT * C (μ⁻¹) * (C μ * u * C (ξ⁻¹)) := by simp only [mul_assoc]
    rw [hs1, hs2]

/-- Exact invariance of the inner-biderivation criterion under diagonal conjugation. -/
theorem inDerIn_dblDual_diagConj_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    {δ : FrobeniusSkewPoly F K} (hδ : diffConstAlgHom F K δ = 0)
    {μ ξ : K} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    InDerIn (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ)
        (C (diagConjDrinfeld ψ₁ μ hμ).leadCoeff *
          dblDualBideriv (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ)
            (dualBideriv (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ)
              (C μ * δ * C (ξ⁻¹))) *
          C ((diagConjDrinfeld ψ₂ ξ hξ).leadCoeff⁻¹) - (C μ * δ * C (ξ⁻¹))) ↔
      InDerIn ψ₁ ψ₂
        (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) * C (ψ₂.leadCoeff⁻¹) - δ) := by
  rw [dualBideriv_diagConj ψ₁ ψ₂ hr₁ hr₂ hδ hμ hξ,
    dblDualBideriv_diagConj ψ₁ ψ₂ hr₁ hr₂ (diffConst_dualBideriv ψ₁ ψ₂ δ) hμ hξ,
    diagConjDrinfeld_leadCoeff ψ₁ μ hμ, diagConjDrinfeld_leadCoeff ψ₂ ξ hξ]
  have hL : C (μ * ψ₁.leadCoeff * (frobPow F K ψ₁.rank μ)⁻¹) *
      (C (frobPow F K ψ₁.rank μ) * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) *
        C (frobPow F K ψ₂.rank ξ)⁻¹) *
      C (ξ * ψ₂.leadCoeff * (frobPow F K ψ₂.rank ξ)⁻¹)⁻¹ =
      C μ * (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) *
        C (ψ₂.leadCoeff⁻¹)) * C (ξ⁻¹) := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp only [C_mul, mul_assoc]
    rw [C_inv_mul_C_mul (frobPow_ne_zero _ hμ), C_inv_mul_C_mul (frobPow_ne_zero _ hξ)]
  rw [hL, show C μ * (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) *
      C (ψ₂.leadCoeff⁻¹)) * C (ξ⁻¹) - C μ * δ * C (ξ⁻¹) =
      C μ * (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) *
        C (ψ₂.leadCoeff⁻¹) - δ) * C (ξ⁻¹) by simp only [mul_sub, sub_mul],
    inDerIn_C_mul_iff hμ hξ]

end DiagonalConjugation

/-! ### 2. Main Theorem (`thm:main`, `DDC.tex:1023-1026`) -/

section MainTheorem

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma inDerIn_add {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {δ₁ δ₂ : FrobeniusSkewPoly F K}
    (h₁ : InDerIn ψ₁ ψ₂ δ₁) (h₂ : InDerIn ψ₁ ψ₂ δ₂) : InDerIn ψ₁ ψ₂ (δ₁ + δ₂) := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ₁).mp h₁ with ⟨u₁, hu₁⟩
  rcases (inDerIn_iff ψ₁ ψ₂ δ₂).mp h₂ with ⟨u₂, hu₂⟩
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ + u₂, by rw [hu₁, hu₂, add_mul, mul_add]; abel⟩

private lemma inDerIn_sub {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {δ₁ δ₂ : FrobeniusSkewPoly F K}
    (h₁ : InDerIn ψ₁ ψ₂ δ₁) (h₂ : InDerIn ψ₁ ψ₂ δ₂) : InDerIn ψ₁ ψ₂ (δ₁ - δ₂) := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ₁).mp h₁ with ⟨u₁, hu₁⟩
  rcases (inDerIn_iff ψ₁ ψ₂ δ₂).mp h₂ with ⟨u₂, hu₂⟩
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ - u₂, by rw [hu₁, hu₂, sub_mul, mul_sub]; abel⟩

private lemma diffConst_of_inDerIn {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {δ : FrobeniusSkewPoly F K} (h : InDerIn ψ₁ ψ₂ δ) : diffConstAlgHom F K δ = 0 := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ).mp h with ⟨u, rfl⟩
  simp [ψ₁.diffConst_eq, ψ₂.diffConst_eq, mul_comm]

private lemma exists_root_monic {L : Type w} [Field L] [IsAlgClosed L] {n : ℕ} (hn : 1 ≤ n)
    {a : L} (ha : a ≠ 0) : ∃ μ : L, μ ≠ 0 ∧ μ ^ n = a := by
  let P : Polynomial L := Polynomial.X ^ n - Polynomial.C a
  have hdeg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C a
  have hne : P.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hne
  have hroot : μ ^ n = a := by simpa [P, sub_eq_zero] using hμ
  refine ⟨μ, fun h0 ↦ ha ?_, hroot⟩
  rw [← hroot, h0, zero_pow (by omega : n ≠ 0)]

/-- Theorem `thm:main` (`DDC.tex:1023-1026`, differential-constant form): every non-nilpotent
two-dimensional triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ with
$2 \le \mathrm{rk}\,\psi_2 < \mathrm{rk}\,\psi_1$ allowing for ALD-biderivations satisfies
the full Cartier--Nishi and Weil--Barsotti theorem `CartierNishi`. -/
theorem main_theorem_of_diffConst {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) (hδ : diffConstAlgHom F K δ = 0)
    (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank) (hALD : IsALD F K ψ₁ ψ₂ δ) :
    CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ) := by
  have hr₁ : 2 ≤ ψ₁.rank := by omega
  refine cartierNishi_of_inDerIn ψ₁ ψ₂ δ hr₁ hr₂ hδ ?_
  obtain ⟨L₁, _, _, _, _, _, δred, hder, hlt, hle⟩ := (isALD_iff F K ψ₁ ψ₂ δ).mp hALD
  let f₁ := Algebra.algHom F K L₁
  let hpos₁ := bc_pos ψ₁ f₁; let hpos₂ := bc_pos ψ₂ f₁
  let ψ₁L₁ := ψ₁.baseChange f₁ hpos₁; let ψ₂L₁ := ψ₂.baseChange f₁ hpos₂
  have hrk₁ : ψ₁L₁.rank = ψ₁.rank := bc_rank ψ₁ f₁ hpos₁
  have hrk₂ : ψ₂L₁.rank = ψ₂.rank := bc_rank ψ₂ f₁ hpos₂
  have hlc₁ : ψ₁L₁.leadCoeff = f₁ ψ₁.leadCoeff := by
    rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def, ← ψ₁.leadCoeff_def]
  have hlc₂ : ψ₂L₁.leadCoeff = f₁ ψ₂.leadCoeff := by
    rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def, ← ψ₂.leadCoeff_def]
  have hr₁L₁ : 2 ≤ ψ₁L₁.rank := hrk₁ ▸ hr₁
  have hr₂L₁ : 2 ≤ ψ₂L₁.rank := hrk₂ ▸ hr₂
  have hrL₁ : ψ₂L₁.rank < ψ₁L₁.rank := by rw [hrk₁, hrk₂]; exact hr
  rw [← inDerIn_baseChange_iff ψ₁ ψ₂ hr L₁ hpos₁ hpos₂]
  let δL₁ := baseChangeAlgHom F K f₁ δ
  have hbc_goal : baseChangeAlgHom F K f₁
      (C ψ₁.leadCoeff * dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) * C (ψ₂.leadCoeff⁻¹) - δ) =
      C ψ₁L₁.leadCoeff * dblDualBideriv ψ₁L₁ ψ₂L₁ (dualBideriv ψ₁L₁ ψ₂L₁ δL₁) *
        C (ψ₂L₁.leadCoeff⁻¹) - δL₁ := by
    rw [map_sub, map_mul, map_mul, baseChangeAlgHom_C, baseChangeAlgHom_C, map_inv₀, ← hlc₁,
      ← hlc₂]
    congr 1; congr 1; congr 1
    rw [← dblDualBideriv_baseChange ψ₁ ψ₂ f₁ hpos₁ hpos₂ (dualBideriv ψ₁ ψ₂ δ)]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply]
    let i₀ : Fin (ψ₂.rank - 1) := Fin.cast (congrArg (· - 1) hrk₂) i
    let j₀ : Fin (ψ₁.rank - 1) := Fin.cast (congrArg (· - 1) hrk₁) j
    have hEq := (dualBideriv_baseChange ψ₁ ψ₂ δ f₁ hpos₁ hpos₂ i₀ j₀).symm
    have hi : ∀ (p : ψ₂.rank - 1 = (ψ₂.baseChange f₁ hpos₂).rank - 1),
        Fin.cast p i₀ = i := fun _ ↦ Fin.ext rfl
    have hj : ∀ (p : ψ₁.rank - 1 = (ψ₁.baseChange f₁ hpos₁).rank - 1),
        Fin.cast p j₀ = j := fun _ ↦ Fin.ext rfl
    rw [hi, hj] at hEq; exact hEq
  rw [hbc_goal]
  have hdiff₁ : diffConstAlgHom F L₁ δL₁ = 0 := by
    dsimp [δL₁]; rw [diffConstAlgHom_baseChange, hδ, map_zero]
  have hdiff_red : diffConstAlgHom F L₁ δred = 0 := by
    have h0 := diffConst_of_inDerIn hder
    rw [map_sub, hdiff₁, zero_sub, neg_eq_zero] at h0; exact h0
  let T := fun γ : FrobeniusSkewPoly F L₁ ↦
    C ψ₁L₁.leadCoeff * dblDualBideriv ψ₁L₁ ψ₂L₁ (dualBideriv ψ₁L₁ ψ₂L₁ γ) *
      C (ψ₂L₁.leadCoeff⁻¹) - γ
  have hsplit : T δL₁ = T (δL₁ - δred) + T δred := by
    dsimp [T]; rw [dualBideriv_sub, dblDualBideriv_sub]; simp only [mul_sub, sub_mul]; abel
  change InDerIn ψ₁L₁ ψ₂L₁ (T δL₁)
  rw [hsplit]
  refine inDerIn_add (inDerIn_sub (inDerIn_dblDual_of_inDerIn ψ₁L₁ ψ₂L₁ hr₁L₁ hr₂L₁ hder) hder) ?_
  let L₂ := AlgebraicClosure L₁
  let g := Algebra.algHom F L₁ L₂
  let hg₁ := bc_pos ψ₁L₁ g; let hg₂ := bc_pos ψ₂L₁ g
  let ψ₁L₂ := ψ₁L₁.baseChange g hg₁; let ψ₂L₂ := ψ₂L₁.baseChange g hg₂
  have hgk₁ : ψ₁L₂.rank = ψ₁L₁.rank := bc_rank ψ₁L₁ g hg₁
  have hgk₂ : ψ₂L₂.rank = ψ₂L₁.rank := bc_rank ψ₂L₁ g hg₂
  have hglc₁ : ψ₁L₂.leadCoeff = g ψ₁L₁.leadCoeff := by
    rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def, ← ψ₁L₁.leadCoeff_def]
  have hglc₂ : ψ₂L₂.leadCoeff = g ψ₂L₁.leadCoeff := by
    rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT, leadingCoeff_def,
      natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def, ← ψ₂L₁.leadCoeff_def]
  rw [← inDerIn_baseChange_iff ψ₁L₁ ψ₂L₁ hrL₁ L₂ hg₁ hg₂]
  let δred₂ := baseChangeAlgHom F L₁ g δred
  have hbc_red : baseChangeAlgHom F L₁ g (T δred) =
      C ψ₁L₂.leadCoeff * dblDualBideriv ψ₁L₂ ψ₂L₂ (dualBideriv ψ₁L₂ ψ₂L₂ δred₂) *
        C (ψ₂L₂.leadCoeff⁻¹) - δred₂ := by
    dsimp [T]; rw [map_sub, map_mul, map_mul, baseChangeAlgHom_C, baseChangeAlgHom_C, map_inv₀,
      ← hglc₁, ← hglc₂]
    congr 1; congr 1; congr 1
    rw [← dblDualBideriv_baseChange ψ₁L₁ ψ₂L₁ g hg₁ hg₂ (dualBideriv ψ₁L₁ ψ₂L₁ δred)]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply]
    let i₀ : Fin (ψ₂L₁.rank - 1) := Fin.cast (congrArg (· - 1) hgk₂) i
    let j₀ : Fin (ψ₁L₁.rank - 1) := Fin.cast (congrArg (· - 1) hgk₁) j
    have hEq := (dualBideriv_baseChange ψ₁L₁ ψ₂L₁ δred g hg₁ hg₂ i₀ j₀).symm
    have hi : ∀ (p : ψ₂L₁.rank - 1 = (ψ₂L₁.baseChange g hg₂).rank - 1),
        Fin.cast p i₀ = i := fun _ ↦ Fin.ext rfl
    have hj : ∀ (p : ψ₁L₁.rank - 1 = (ψ₁L₁.baseChange g hg₁).rank - 1),
        Fin.cast p j₀ = j := fun _ ↦ Fin.ext rfl
    rw [hi, hj] at hEq; exact hEq
  rw [hbc_red]
  have hr₁L₂ : 2 ≤ ψ₁L₂.rank := hgk₁ ▸ hr₁L₁
  have hr₂L₂ : 2 ≤ ψ₂L₂.rank := hgk₂ ▸ hr₂L₁
  have hdiff_red₂ : diffConstAlgHom F L₂ δred₂ = 0 := by
    dsimp [δred₂]; rw [diffConstAlgHom_baseChange, hdiff_red, map_zero]
  have hn₁ := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : ψ₁L₂.rank ≠ 0)
    (Finite.one_lt_card (α := F)))
  have hn₂ := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : ψ₂L₂.rank ≠ 0)
    (Finite.one_lt_card (α := F)))
  obtain ⟨μ, hμ, hμroot⟩ := exists_root_monic hn₁ (DrinfeldModule.leadCoeff_ne_zero F L₂ ψ₁L₂)
  obtain ⟨ξ, hξ, hξroot⟩ := exists_root_monic hn₂ (DrinfeldModule.leadCoeff_ne_zero F L₂ ψ₂L₂)
  rw [← inDerIn_dblDual_diagConj_iff ψ₁L₂ ψ₂L₂ hr₁L₂ hr₂L₂ hdiff_red₂ hμ hξ]
  let ψ₁' := diagConjDrinfeld ψ₁L₂ μ hμ; let ψ₂' := diagConjDrinfeld ψ₂L₂ ξ hξ
  have hmon₁ : ψ₁'.IsMonic := diagConjDrinfeld_isMonic ψ₁L₂ hμ hμroot
  have hmon₂ : ψ₂'.IsMonic := diagConjDrinfeld_isMonic ψ₂L₂ hξ hξroot
  have hlc1 : ψ₁'.leadCoeff = 1 := by
    rw [DrinfeldModule.leadCoeff_def, (DrinfeldModule.isMonic_iff ψ₁').mp hmon₁]
  have hlc2 : ψ₂'.leadCoeff = 1 := by
    rw [DrinfeldModule.leadCoeff_def, (DrinfeldModule.isMonic_iff ψ₂').mp hmon₂]
  rw [hlc1, hlc2, inv_one, C_one, one_mul, mul_one]
  have hdeg_conj : (C μ * δred₂ * C (ξ⁻¹)).natDegree = δred.natDegree := by
    have hcμ : (C μ : FrobeniusSkewPoly F L₂) ≠ 0 :=
      fun h0 ↦ hμ (by simpa using congrArg (fun p : FrobeniusSkewPoly F L₂ ↦ p.coeff 0) h0)
    have hcξ : (C (ξ⁻¹) : FrobeniusSkewPoly F L₂) ≠ 0 := fun h0 ↦ inv_ne_zero hξ
      (by simpa using congrArg (fun p : FrobeniusSkewPoly F L₂ ↦ p.coeff 0) h0)
    by_cases h0 : δred₂ = 0
    · have h0' : δred = 0 := TauCeti.OreExtension.ext fun n ↦ (RingHom.injective g.toRingHom)
        (by simpa [δred₂] using congrArg (fun p : FrobeniusSkewPoly F L₂ ↦ p.coeff n) h0)
      simp [h0, h0']
    · rw [natDegree_mul_of_ne_zero (skew_mul_ne_zero hcμ h0) hcξ, natDegree_mul_of_ne_zero hcμ h0,
        natDegree_C, zero_add, natDegree_C, add_zero, natDegree_baseChangeAlgHom]
  refine inDerIn_dblDualBideriv_dualBideriv_monic ψ₁' ψ₂' hmon₁ hmon₂
    (by rw [diagConjDrinfeld_rank, hgk₂, hrk₂]; exact hr₂)
    (by rw [diagConjDrinfeld_rank, diagConjDrinfeld_rank, hgk₁, hgk₂, hrk₁, hrk₂]; exact hr)
    (by simp [hdiff_red₂])
    (by rw [hdeg_conj, diagConjDrinfeld_rank, hgk₁, hrk₁]
        exact hlt.trans_le (max_eq_left hr.le).le)
    (by rw [hdeg_conj, diagConjDrinfeld_rank, hgk₂, hrk₂]; exact hle)

/-- Theorem `thm:main` (`DDC.tex:1023-1026`): every non-nilpotent two-dimensional triangular
$t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ with $\mathrm{rk}\,\psi_1 > \mathrm{rk}\,\psi_2 > 1$
allowing for ALD-biderivations satisfies the full Cartier--Nishi and Weil--Barsotti theorem. -/
theorem main_theorem {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K)
    (hnn : (triangularTModule F K ψ₁ ψ₂ δ).NoNilpotence)
    (hr₂ : 1 < ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank) (hALD : IsALD F K ψ₁ ψ₂ δ) :
    CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ) :=
  main_theorem_of_diffConst ψ₁ ψ₂ δ
    ((triangularTModule_noNilpotence_iff F K ψ₁ ψ₂ δ).mp hnn) hr₂ hr hALD

end MainTheorem

end Papers.arxiv_2606_14399

end
