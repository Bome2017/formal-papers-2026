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

import Mathlib.Data.Matrix.Mul

/-!
# Double-Dual Conjugation, Inner-Biderivation Cycles, and Reduced Uniqueness

This module formalizes the double-dual Drinfeld conjugation, the inner-biderivation row families
$V_r(\mu)$ and $W_{l,r}(\mu)$, Remark 1, and uniqueness of reduced representatives modulo
$\mathrm{Der}_{\mathrm{in}}(\psi^\vee, C)$ for `arXiv:2606.14399`.

## Main declarations

* `Papers.arxiv_2606_14399.dblDualDrinfeld`, `Papers.arxiv_2606_14399.dblDualConj`,
  `Papers.arxiv_2606_14399.extensionEquiv_dblDualConj_iff`,
  `Papers.arxiv_2606_14399.dblDualEquivOfInDerIn`
* `Papers.arxiv_2606_14399.rowV`, `Papers.arxiv_2606_14399.rowW`,
  `Papers.arxiv_2606_14399.baseChange_innerBideriv_rowW`,
  `Papers.arxiv_2606_14399.innerBideriv_rowV`, `Papers.arxiv_2606_14399.innerBideriv_rowW`,
  `Papers.arxiv_2606_14399.dualDrinfeld_baseChange_unique_reduced`,
  `Papers.arxiv_2606_14399.dualDrinfeld_unique_reduced`

## Source correspondence

* `DDC.tex:355-375`: `dblDualDrinfeld`, `dblDualConj`, `extensionEquiv_dblDualConj_iff`.
* `DDC.tex:549-637`: `rowV`, `rowW`, `innerBideriv_rowV`, `innerBideriv_rowW`,
  `frobPow_succ_apply`, `rowV_add`, `rowW_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Double-Dual Conjugation and Extension Equivalence Criterion (Eq. (3)) -/

section DoubleDualConj

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma C_ne_zero {c : K} (hc : c ≠ 0) : (C c : FrobeniusSkewPoly F K) ≠ 0 := by
  intro h0
  exact hc (by simpa using congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 0) h0)

/-- The double-dual Drinfeld module $\psi^{\vee\vee} = a_r^{-1} \psi a_r$ of a Drinfeld module
$\psi$ with leading coefficient $a_r$. -/
def dblDualDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) : DrinfeldModule F K θ where
  atT := C (ψ.leadCoeff⁻¹) * ψ.atT * C ψ.leadCoeff
  diffConst_eq := by
    simp only [map_mul, diffConstAlgHom_C, ψ.diffConst_eq]
    rw [mul_assoc, mul_comm θ ψ.leadCoeff, ← mul_assoc,
      inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ), one_mul]
  pos_rank := by
    have hinv : C (ψ.leadCoeff⁻¹) ≠ (0 : FrobeniusSkewPoly F K) :=
      C_ne_zero (inv_ne_zero (DrinfeldModule.leadCoeff_ne_zero F K ψ))
    have hc : C ψ.leadCoeff ≠ (0 : FrobeniusSkewPoly F K) :=
      C_ne_zero (DrinfeldModule.leadCoeff_ne_zero F K ψ)
    have h1 : C (ψ.leadCoeff⁻¹) * ψ.atT ≠ 0 := skew_mul_ne_zero hinv ψ.atT_ne_zero
    rw [natDegree_mul_of_ne_zero h1 hc, natDegree_mul_of_ne_zero hinv ψ.atT_ne_zero]
    simp only [TauCeti.OreExtension.natDegree_C, zero_add, add_zero]
    exact ψ.pos_rank

@[simp, grind =]
theorem dblDualDrinfeld_atT {θ : K} (ψ : DrinfeldModule F K θ) :
    (dblDualDrinfeld ψ).atT = C (ψ.leadCoeff⁻¹) * ψ.atT * C ψ.leadCoeff := by rfl

theorem dblDualDrinfeld_rank {θ : K} (ψ : DrinfeldModule F K θ) :
    (dblDualDrinfeld ψ).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.rank_def, dblDualDrinfeld_atT]
  have hinv : C (ψ.leadCoeff⁻¹) ≠ (0 : FrobeniusSkewPoly F K) :=
    C_ne_zero (inv_ne_zero (DrinfeldModule.leadCoeff_ne_zero F K ψ))
  have hc : C ψ.leadCoeff ≠ (0 : FrobeniusSkewPoly F K) :=
    C_ne_zero (DrinfeldModule.leadCoeff_ne_zero F K ψ)
  have h1 : C (ψ.leadCoeff⁻¹) * ψ.atT ≠ 0 := skew_mul_ne_zero hinv ψ.atT_ne_zero
  rw [natDegree_mul_of_ne_zero h1 hc, natDegree_mul_of_ne_zero hinv ψ.atT_ne_zero]
  simp only [TauCeti.OreExtension.natDegree_C, zero_add, add_zero]

/-- Canonical isomorphism `ψ ≃ dblDualDrinfeld ψ` via multiplication by `C ψ.leadCoeff`. -/
def drinfeldEquivDblDual {θ : K} (ψ : DrinfeldModule F K θ) :
    TModule.Equiv ψ.toTModule (dblDualDrinfeld ψ).toTModule :=
  let a := C ψ.leadCoeff
  let b := C (ψ.leadCoeff⁻¹)
  let M : Matrix (Fin 1) (Fin 1) (FrobeniusSkewPoly F K) := Matrix.of fun _ _ ↦ b
  let N : Matrix (Fin 1) (Fin 1) (FrobeniusSkewPoly F K) := Matrix.of fun _ _ ↦ a
  TModule.Equiv.ofConj M N
    (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simp [M, N, a, b, Matrix.mul_apply, ← TauCeti.OreExtension.C_mul,
        inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ), TauCeti.OreExtension.C_one])
    (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simp [M, N, a, b, Matrix.mul_apply, ← TauCeti.OreExtension.C_mul,
        mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ), TauCeti.OreExtension.C_one])
    (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simp [M, N, a, b, Matrix.mul_apply, dblDualDrinfeld_atT, mul_assoc])

/-- The diagonal matrix $D = \mathrm{diag}(b_{r_2}, a_{r_1})$ conjugating ${\Upsilon^\vee}^\vee$
back to subquotients $(\psi_2, \psi_1)$ (`DDC.tex:355`). -/
def dblDualDiagMatrix {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then C ψ₂.leadCoeff else C ψ₁.leadCoeff) else 0

/-- Inverse of `dblDualDiagMatrix`. -/
def dblDualDiagMatrixInv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then C (ψ₂.leadCoeff⁻¹) else C (ψ₁.leadCoeff⁻¹)) else 0

theorem dblDualDiagMatrix_mul_inv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    dblDualDiagMatrix ψ₁ ψ₂ * dblDualDiagMatrixInv ψ₁ ψ₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [dblDualDiagMatrix, dblDualDiagMatrixInv, Matrix.mul_apply,
      ← TauCeti.OreExtension.C_mul,
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁),
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂),
      TauCeti.OreExtension.C_one]

theorem dblDualDiagMatrixInv_mul {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) :
    dblDualDiagMatrixInv ψ₁ ψ₂ * dblDualDiagMatrix ψ₁ ψ₂ = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [dblDualDiagMatrix, dblDualDiagMatrixInv, Matrix.mul_apply,
      ← TauCeti.OreExtension.C_mul,
      inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁),
      inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂),
      TauCeti.OreExtension.C_one]

/-- Conjugate of a double-dual triangular $t$-module by $D = \mathrm{diag}(b_{r_2}, a_{r_1})$
(`DDC.tex:358-366`), yielding $\Upsilon(\psi_1, \psi_2, a_{r_1} \delta^{\vee\vee} b_{r_2}^{-1})$. -/
def dblDualConj {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δDbl : FrobeniusSkewPoly F K) : TModule F K θ 2 :=
  triangularTModule F K ψ₁ ψ₂ (C ψ₁.leadCoeff * δDbl * C (ψ₂.leadCoeff⁻¹))

theorem dblDualConj_eq_conj {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δDbl : FrobeniusSkewPoly F K) :
    dblDualDiagMatrix ψ₁ ψ₂ *
      (triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) δDbl).atT *
      dblDualDiagMatrixInv ψ₁ ψ₂ =
      (dblDualConj ψ₁ ψ₂ δDbl).atT := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · dsimp
    have h00 : (dblDualDiagMatrix ψ₁ ψ₂ *
        (triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) δDbl).atT *
        dblDualDiagMatrixInv ψ₁ ψ₂) 0 0 =
        C ψ₂.leadCoeff * (C ψ₂.leadCoeff⁻¹ * ψ₂.atT * C ψ₂.leadCoeff) * C ψ₂.leadCoeff⁻¹ := by
      simp [dblDualDiagMatrix, dblDualDiagMatrixInv, dblDualDrinfeld_atT,
        Matrix.mul_apply, triangularTModule_atT]
    have hR00 : (dblDualConj ψ₁ ψ₂ δDbl).atT 0 0 = ψ₂.atT := by
      simp [dblDualConj, triangularTModule_atT]
    rw [h00, hR00, ← mul_assoc, ← mul_assoc, ← TauCeti.OreExtension.C_mul,
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂),
      TauCeti.OreExtension.C_one, one_mul, mul_assoc, ← TauCeti.OreExtension.C_mul,
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂),
      TauCeti.OreExtension.C_one, mul_one]
  · simp [dblDualDiagMatrix, dblDualDiagMatrixInv, dblDualConj, Matrix.mul_apply]
  · simp [dblDualDiagMatrix, dblDualDiagMatrixInv, dblDualConj, Matrix.mul_apply, mul_assoc]
  · dsimp
    have h11 : (dblDualDiagMatrix ψ₁ ψ₂ *
        (triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) δDbl).atT *
        dblDualDiagMatrixInv ψ₁ ψ₂) 1 1 =
        C ψ₁.leadCoeff * (C ψ₁.leadCoeff⁻¹ * ψ₁.atT * C ψ₁.leadCoeff) * C ψ₁.leadCoeff⁻¹ := by
      simp [dblDualDiagMatrix, dblDualDiagMatrixInv, dblDualDrinfeld_atT,
        Matrix.mul_apply, triangularTModule_atT]
    have hR11 : (dblDualConj ψ₁ ψ₂ δDbl).atT 1 1 = ψ₁.atT := by
      simp [dblDualConj, triangularTModule_atT]
    rw [h11, hR11, ← mul_assoc, ← mul_assoc, ← TauCeti.OreExtension.C_mul,
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁),
      TauCeti.OreExtension.C_one, one_mul, mul_assoc, ← TauCeti.OreExtension.C_mul,
      mul_inv_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁),
      TauCeti.OreExtension.C_one, mul_one]

/-- Conjugation by `dblDualDiagMatrix` yields an isomorphism between the raw double dual and
`dblDualConj`. -/
def dblDualEquivConj {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δDbl : FrobeniusSkewPoly F K) :
    TModule.Equiv
      (triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) δDbl)
      (dblDualConj ψ₁ ψ₂ δDbl) :=
  TModule.Equiv.ofConj (dblDualDiagMatrix ψ₁ ψ₂) (dblDualDiagMatrixInv ψ₁ ψ₂)
    (dblDualDiagMatrix_mul_inv ψ₁ ψ₂) (dblDualDiagMatrixInv_mul ψ₁ ψ₂)
    (dblDualConj_eq_conj ψ₁ ψ₂ δDbl)

/-- Equation `(3)` (`DDC.tex:369-373`): `ExtensionEquiv` between the conjugated double dual and
`Υ(ψ₁, ψ₂, δ)` holds iff `a_{r₁} δ^{∨∨} b_{r₂}⁻¹ - δ ∈ Der_in(ψ₂, ψ₁)`. -/
theorem extensionEquiv_dblDualConj_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ δDbl : FrobeniusSkewPoly F K) :
    ExtensionEquiv ψ₁ ψ₂ (C ψ₁.leadCoeff * δDbl * C (ψ₂.leadCoeff⁻¹)) δ ↔
      InDerIn ψ₁ ψ₂ (C ψ₁.leadCoeff * δDbl * C (ψ₂.leadCoeff⁻¹) - δ) :=
  extensionEquiv_iff_inDerIn ψ₁ ψ₂ (C ψ₁.leadCoeff * δDbl * C (ψ₂.leadCoeff⁻¹)) δ

/-- If `C a_{r₁} * δDbl * C b_{r₂}⁻¹ - δ ∈ Der_in(ψ₂, ψ₁)`, then the double dual triangular
module is isomorphic to `Υ(ψ₁, ψ₂, δ)`. -/
def dblDualEquivOfInDerIn {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {δ δDbl : FrobeniusSkewPoly F K}
    (h : InDerIn ψ₁ ψ₂ (C ψ₁.leadCoeff * δDbl * C (ψ₂.leadCoeff⁻¹) - δ)) :
    TModule.Equiv
      (triangularTModule F K (dblDualDrinfeld ψ₁) (dblDualDrinfeld ψ₂) δDbl)
      (triangularTModule F K ψ₁ ψ₂ δ) :=
  let u := Classical.choose ((inDerIn_iff ψ₁ ψ₂ _).mp h)
  let hu := Classical.choose_spec ((inDerIn_iff ψ₁ ψ₂ _).mp h)
  (dblDualEquivConj ψ₁ ψ₂ δDbl).trans (extensionEquivToTModuleEquiv u hu)

end DoubleDualConj

/-! ### 2. Row Vectors, Inner-Biderivation Cycles, Remark 1, and Uniqueness -/

section
variable (F : Type u) {K : Type v} [Field F] [Fintype F] [CommRing K] [Algebra F K]

/-- Row vector $V_r(\mu)\tau^k = [\mu, \mu^{(1)}, \dots, \mu^{(r-2)}]\tau^k$ (`DDC.tex:549`). -/
def rowV (r : ℕ) (μ : K) (k : ℕ) : Matrix (Fin 1) (Fin (r - 1)) (FrobeniusSkewPoly F K) :=
  Matrix.of fun _ idx ↦ C (frobPow F K idx.1 μ) * X ^ k

/-- Row vector $W_{l,r}(\mu)\tau^k$ on indices $l \le \mathrm{idx} < r - 1$ (`DDC.tex:553`). -/
def rowW (r l : ℕ) (μ : K) (k : ℕ) : Matrix (Fin 1) (Fin (r - 1)) (FrobeniusSkewPoly F K) :=
  Matrix.of fun _ idx ↦ if idx.1 < l then 0 else C (frobPow F K (idx.1 - l) μ) * X ^ k

end

section InnerBiderivCycles

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

@[simp, grind =] theorem rowV_apply (r : ℕ) (μ : K) (k : ℕ) (i : Fin 1) (idx : Fin (r - 1)) :
    rowV F r μ k i idx = C (frobPow F K idx.1 μ) * X ^ k := by rfl
@[simp, grind =] theorem rowW_apply (r l : ℕ) (μ : K) (k : ℕ) (i : Fin 1) (idx : Fin (r - 1)) :
    rowW F r l μ k i idx = if idx.1 < l then 0 else C (frobPow F K (idx.1 - l) μ) * X ^ k := by
  rfl
/-- Frobenius recurrence $\mu^{(k+1)} = (\mu^{(k)})^q$ (Remark 1, `DDC.tex:634`). -/
theorem frobPow_succ_apply (k : ℕ) (μ : K) :
    frobPow F K (k + 1) μ = (frobPow F K k μ) ^ Nat.card F := by
  rw [← frobPow_one (F := F) (K := K), add_comm, frobPow_add]
@[simp] theorem rowV_zero (r k : ℕ) : rowV F r (0 : K) k = 0 := Matrix.ext fun _ _ ↦ by simp
/-- Additivity of $V_r(\mu)\tau^k$ in $\mu$ (Remark 1, `DDC.tex:635`). -/
theorem rowV_add (r : ℕ) (μ₁ μ₂ : K) (k : ℕ) :
    rowV F r (μ₁ + μ₂) k = rowV F r μ₁ k + rowV F r μ₂ k :=
  Matrix.ext fun _ _ ↦ by simp [map_add, add_mul]
theorem rowV_smul (r : ℕ) (c : F) (μ : K) (k : ℕ) : rowV F r (c • μ) k = c • rowV F r μ k :=
  Matrix.ext fun _ _ ↦ by
    rw [rowV_apply, Matrix.smul_apply, rowV_apply, map_smul, C.map_smul, smul_mul_assoc]
@[simp] theorem rowW_zero (r l k : ℕ) : rowW F r l (0 : K) k = 0 := Matrix.ext fun _ _ ↦ by simp
/-- Additivity of $W_{l,r}(\mu)\tau^k$ in $\mu$ (Remark 1, `DDC.tex:635`). -/
theorem rowW_add (r l : ℕ) (μ₁ μ₂ : K) (k : ℕ) :
    rowW F r l (μ₁ + μ₂) k = rowW F r l μ₁ k + rowW F r l μ₂ k := Matrix.ext fun _ _ ↦ by
  simp only [rowW_apply, Matrix.add_apply]; split_ifs <;> simp [map_add, add_mul]
theorem rowW_smul (r l : ℕ) (c : F) (μ : K) (k : ℕ) : rowW F r l (c • μ) k = c • rowW F r l μ k :=
  Matrix.ext fun _ _ ↦ by
    simp only [rowW_apply, Matrix.smul_apply]; split_ifs <;>
      [simp; rw [map_smul, C.map_smul, smul_mul_assoc]]

private lemma X_ne_zero {L : Type w} [Field L] [Algebra F L] : (X : FrobeniusSkewPoly F L) ≠ 0 :=
  fun h ↦ by have := congrArg TauCeti.OreExtension.natDegree h; simp at this
private lemma C_ne_zero_of {L : Type w} [Field L] [Algebra F L] {a : L} (ha : a ≠ 0) :
    (C a : FrobeniusSkewPoly F L) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff 0) h)
private lemma frobPow_ne_zero (k : ℕ) {a : K} (ha : a ≠ 0) : frobPow F K k a ≠ 0 :=
  frobPow_apply F K k a ▸ pow_ne_zero _ ha
private lemma sum_fin_ite_eq {n k : ℕ} (hk : k < n) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) : (∑ i : Fin n, if i.1 = k then f i else 0) = f ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ h ↦ by simp [show i.1 ≠ k from fun e ↦ h (Fin.ext e)])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
private lemma natDegree_add_eq_left_of_lt {L : Type w} [Field L] [Algebra F L]
    {p q : FrobeniusSkewPoly F L} (h : q.natDegree < p.natDegree) :
    (p + q).natDegree = p.natDegree := by
  refine le_antisymm ((natDegree_add_le p q).trans (max_le le_rfl h.le)) (le_natDegree_of_ne_zero
    fun h0 ↦ ?_)
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero, ← leadingCoeff_def] at h0
  rw [leadingCoeff_eq_zero.mp h0, natDegree_zero] at h; exact Nat.not_lt_zero _ h
private lemma natDegree_sub_le {L : Type w} [Field L] [Algebra F L]
    (p q : FrobeniusSkewPoly F L) : (p - q).natDegree ≤ max p.natDegree q.natDegree :=
  (sub_eq_add_neg p q ▸ natDegree_add_le p (-q)).trans (max_le_max_left _ (natDegree_neg q).le)
private lemma natDegree_C_mul_X_pow_le {L : Type w} [Field L] [Algebra F L] (a : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).natDegree ≤ k := by
  by_cases ha : a = 0 <;> [simp [ha]; rw [natDegree_mul_of_ne_zero (C_ne_zero_of ha)
    (pow_ne_zero _ X_ne_zero), natDegree_C, zero_add, natDegree_X_pow]]
private lemma bc_dual_atT {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (i j : Fin (ψ.rank - 1)) : ((dualDrinfeld ψ).baseChange f).atT i j =
      if j.1 + 1 < ψ.rank - 1 then (if i.1 = j.1 then C (f θ) else 0) + (if i.1 = j.1 + 1 then X
        else 0)
      else (if i.1 = ψ.rank - 2 then C (f θ) else 0) - C (f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff))
        * X + (if i.1 = 0 then C (f (frobPow F K 1 ψ.leadCoeff)⁻¹) * X ^ 2 else 0) := by
  simp only [TModule.baseChange_atT, Matrix.map_apply, dualDrinfeld_atT, dualDrinfeldMatrix_apply]
  split_ifs <;> simp only [map_sub, map_add, map_mul, map_pow, baseChangeAlgHom_C,
    baseChangeAlgHom_X, map_zero]
private lemma baseChange_id_atT {θ : K} (ψ : DrinfeldModule F K θ) :
    ((dualDrinfeld ψ).baseChange (AlgHom.id F K)).atT = (dualDrinfeld ψ).atT :=
  Matrix.ext fun _ _ ↦ TauCeti.OreExtension.ext fun _ ↦ by
    rw [TModule.baseChange_atT, Matrix.map_apply, coeff_baseChangeAlgHom, AlgHom.id_apply]

/-- Closed-form inner biderivation $\delta^{(W_{l,r}(\mu)\tau^k)}_{\psi_L^\vee, C_L}$ over any
field extension $f : K \to_F L$ (`eq:biderywacje_wewnetrzne_cykl`, `DDC.tex:562-571`). -/
theorem baseChange_innerBideriv_rowW {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L) {l : ℕ} (hl2 : l < ψ.rank - 1)
    (μ : L) (k : ℕ) (m : Fin (ψ.rank - 1)) :
    (rowW F ψ.rank l μ k * ((dualDrinfeld ψ).baseChange f).atT -
        (carlitzTModule F L (f θ)).toTModule.atT * rowW F ψ.rank l μ k) 0 m =
      if m.1 + 1 < l then 0 else if m.1 + 1 = l then C μ * X ^ (k + 1)
      else if m.1 + 1 < ψ.rank - 1 then
        C (f (frobPow F K k θ - θ) * frobPow F L (m.1 - l) μ) * X ^ k
      else C (f (frobPow F K k θ - θ) * frobPow F L (ψ.rank - 2 - l) μ) * X ^ k -
        C (∑ j ∈ Finset.Icc (l + 1) ψ.rank, f (frobPow F K k (ψ.atT.coeff j) /
          frobPow F K k ψ.leadCoeff) * frobPow F L (j - l - 1) μ) * X ^ (k + 1) +
        (if l = 0 then C (μ / f (frobPow F K (k + 1) ψ.leadCoeff)) * X ^ (k + 2) else 0) := by
  have hfp : ∀ j a, f (frobPow F K j a) = frobPow F L j (f a) := fun j a ↦ by
    rw [frobPow_apply, frobPow_apply, map_pow]
  have hCX : ∀ (a b : L) n, (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X ^ n) =
      C (a * frobPow F L k b) * X ^ (k + n) := fun a b n ↦ by
    rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
      ← C_mul]
  have hsub : ∀ x : L, (C (f (frobPow F K k θ) * x) : FrobeniusSkewPoly F L) - C (f θ * x) =
      C (f (frobPow F K k θ - θ) * x) := fun x ↦ by rw [← map_sub C, ← sub_mul, ← map_sub f]
  have hC : ((carlitzTModule F L (f θ)).toTModule.atT * rowW F ψ.rank l μ k) 0 m = if m.1 < l then 0
      else C (f θ * frobPow F L (m.1 - l) μ) * X ^ k +
        C (frobPow F L (1 + (m.1 - l)) μ) * X ^ (k + 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, DrinfeldModule.toTModule_atT, Matrix.of_apply,
      carlitzTModule_atT, rowW_apply]
    split_ifs <;> [simp; rw [add_mul, ← mul_assoc (C (f θ)), ← C_mul, ← mul_assoc X, tau_mul_C,
      mul_assoc, ← pow_succ', ← frobPow_add]]
  rw [Matrix.sub_apply, hC]; by_cases hcol : m.1 + 1 < ψ.rank - 1
  · have hL : (rowW F ψ.rank l μ k * ((dualDrinfeld ψ).baseChange f).atT) 0 m =
        rowW F ψ.rank l μ k 0 m * C (f θ) + rowW F ψ.rank l μ k 0 ⟨m.1 + 1, hcol⟩ * X := by
      simp only [Matrix.mul_apply, bc_dual_atT, hcol, ↓reduceIte, mul_add, Finset.sum_add_distrib,
        mul_ite, mul_zero]; rw [sum_fin_ite_eq m.isLt, sum_fin_ite_eq hcol]
    rw [hL]; by_cases hm1 : m.1 + 1 < l
    · simp [hm1, show m.1 < l by omega]
    · by_cases hm2 : m.1 + 1 = l
      · simp only [hm2, show m.1 < l by omega, ↓reduceIte, rowW_apply, lt_self_iff_false,
          Nat.sub_self, frobPow_zero, zero_mul, zero_add, sub_zero, mul_assoc, ← pow_succ]
      · simp only [hm1, hm2, show ¬ m.1 < l by omega, ↓reduceIte, hcol, rowW_apply,
          show m.1 + 1 - l = 1 + (m.1 - l) by omega]
        rw [← mul_one (C (f θ)), ← pow_zero (X : FrobeniusSkewPoly F L), hCX, add_zero,
          mul_comm (frobPow F L (m.1 - l) μ), mul_assoc, ← pow_succ, ← hfp,
          show ∀ a b c : FrobeniusSkewPoly F L, (a + c) - (b + c) = a - b from
            fun _ _ _ ↦ by abel, ← sub_mul, hsub]
  · have hm_eq : m.1 = ψ.rank - 2 := by have := m.isLt; omega
    let g := fun j ↦
      f (frobPow F K k (ψ.atT.coeff j) / frobPow F K k ψ.leadCoeff) * frobPow F L (j - l - 1) μ
    have hL : (rowW F ψ.rank l μ k * ((dualDrinfeld ψ).baseChange f).atT) 0 m =
        C (f (frobPow F K k θ) * frobPow F L (ψ.rank - 2 - l) μ) * X ^ k -
          C (∑ i : Fin (ψ.rank - 1), if i.1 < l then 0 else g (i.1 + 1)) * X ^ (k + 1) +
          (if l = 0 then C (μ / f (frobPow F K (k + 1) ψ.leadCoeff)) * X ^ (k + 2) else 0) := by
      simp only [Matrix.mul_apply, bc_dual_atT, hcol, ↓reduceIte, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · rw [sum_fin_ite_eq (show ψ.rank - 2 < ψ.rank - 1 by omega), rowW_apply]
        simp only [show ¬ (ψ.rank - 2 < l) by omega, ↓reduceIte]
        rw [← mul_one (C (f θ)), ← pow_zero (X : FrobeniusSkewPoly F L), hCX, add_zero, hfp,
          mul_comm]
      · rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [rowW_apply]
        split_ifs <;> [simp; rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _),
          ← pow_succ, ← mul_assoc, ← C_mul, ← hfp, map_div₀ (frobPow F K k), mul_comm,
          show i.1 - l = i.1 + 1 - l - 1 by omega]]
      · rw [sum_fin_ite_eq (show 0 < ψ.rank - 1 by omega), rowW_apply]; by_cases hl0 : l = 0
        · simp only [hl0, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero, frobPow_zero]
          rw [hCX, map_inv₀, hfp, map_inv₀ (frobPow F L k), ← frobPow_add, add_comm k 1, ← hfp,
            ← div_eq_mul_inv]
        · simp [hl0, show 0 < l by omega]
    have hIcc : (∑ i : Fin (ψ.rank - 1), if i.1 < l then 0 else g (i.1 + 1)) +
        frobPow F L (1 + (ψ.rank - 2 - l)) μ = ∑ j ∈ Finset.Icc (l + 1) ψ.rank, g j := by
      have htop : g ψ.rank = frobPow F L (1 + (ψ.rank - 2 - l)) μ := by
        dsimp [g]; rw [show ψ.rank - l - 1 = 1 + (ψ.rank - 2 - l) by omega, DrinfeldModule.rank_def,
          ← leadingCoeff_def, ← DrinfeldModule.leadCoeff_def,
          div_self (frobPow_ne_zero k (DrinfeldModule.leadCoeff_ne_zero F K ψ)), map_one, one_mul]
      rw [← htop, show Finset.Icc (l + 1) ψ.rank = Finset.Ico (l + 1) (ψ.rank + 1) from by
        ext; simp, Finset.sum_Ico_succ_top (by omega : l + 1 ≤ ψ.rank)]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < l then 0 else g (i + 1)) (ψ.rank - 1),
        Finset.sum_congr rfl (fun i _ ↦ (ite_not (i < l) (g (i + 1)) 0).symm), ← Finset.sum_filter]
      exact Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by simp at hi ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ⟨j - 1, by simp at hj ⊢; omega, by simp at hj; omega⟩) (fun _ _ ↦ rfl)
    rw [hL, hm_eq]; simp only [show ¬ ψ.rank - 2 + 1 < l by omega,
      show ¬ ψ.rank - 2 + 1 = l by omega, show ¬ ψ.rank - 2 < l by omega,
      show ¬ ψ.rank - 2 + 1 < ψ.rank - 1 by omega, ↓reduceIte]
    rw [show ∀ a b c d e : FrobeniusSkewPoly F L, (a - b + c) - (d + e) = (a - d) - (b + e) + c
      from fun _ _ _ _ _ ↦ by abel, ← sub_mul, hsub, ← add_mul, ← map_add C, hIcc]

/-- Closed-form inner biderivation $\delta^{(V_r(\mu)\tau^k)}_{\psi^\vee, C}$
(`eq:biderywacje_wewnetrzne_cykl`, `DDC.tex:562-566`). -/
theorem innerBideriv_rowV {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (μ : K)
    (k : ℕ) (m : Fin (ψ.rank - 1)) :
    (rowV F ψ.rank μ k * (dualDrinfeld ψ).atT -
        (carlitzTModule F K θ).toTModule.atT * rowV F ψ.rank μ k) 0 m =
      if m.1 + 1 < ψ.rank - 1 then C ((frobPow F K k θ - θ) * frobPow F K m.1 μ) * X ^ k
      else C ((frobPow F K k θ - θ) * frobPow F K (ψ.rank - 2) μ) * X ^ k -
        C (∑ j ∈ Finset.Icc 1 ψ.rank, (frobPow F K k (ψ.atT.coeff j) / frobPow F K k ψ.leadCoeff) *
          frobPow F K (j - 1) μ) * X ^ (k + 1) +
        C (μ / frobPow F K (k + 1) ψ.leadCoeff) * X ^ (k + 2) := by
  have h := baseChange_innerBideriv_rowW ψ hr (AlgHom.id F K) (l := 0) (by omega) μ k m
  rw [show rowW F ψ.rank 0 μ k = rowV F ψ.rank μ k from Matrix.ext fun _ _ ↦ by simp,
    baseChange_id_atT] at h; simpa using h

/-- Closed-form inner biderivation $\delta^{(W_{l,r}(\mu)\tau^k)}_{\psi^\vee, C}$ for
$1 \le l < \mathrm{rk}\,\psi - 1$ (`eq:biderywacje_wewnetrzne_cykl`, `DDC.tex:568-571`). -/
theorem innerBideriv_rowW {θ : K} (ψ : DrinfeldModule F K θ) {l : ℕ} (hl1 : 1 ≤ l)
    (hl2 : l < ψ.rank - 1) (μ : K) (k : ℕ) (m : Fin (ψ.rank - 1)) :
    (rowW F ψ.rank l μ k * (dualDrinfeld ψ).atT -
        (carlitzTModule F K θ).toTModule.atT * rowW F ψ.rank l μ k) 0 m =
      if m.1 + 1 < l then 0 else if m.1 + 1 = l then C μ * X ^ (k + 1)
      else if m.1 + 1 < ψ.rank - 1 then
        C ((frobPow F K k θ - θ) * frobPow F K (m.1 - l) μ) * X ^ k
      else C ((frobPow F K k θ - θ) * frobPow F K (ψ.rank - 2 - l) μ) * X ^ k -
        C (∑ j ∈ Finset.Icc (l + 1) ψ.rank, (frobPow F K k (ψ.atT.coeff j) /
          frobPow F K k ψ.leadCoeff) * frobPow F K (j - l - 1) μ) * X ^ (k + 1) := by
  have h := baseChange_innerBideriv_rowW ψ (by omega) (AlgHom.id F K) hl2 μ k m
  rw [baseChange_id_atT] at h; simpa [show l ≠ 0 by omega] using h

/-- Base-changed uniqueness of reduced representatives modulo
$\mathrm{Der}_{\mathrm{in}}(\psi_L^\vee, C_L)$. -/
theorem dualDrinfeld_baseChange_unique_reduced {θ : K} (ψ : DrinfeldModule F K θ)
    (hr : 2 ≤ ψ.rank) {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F L))
    (hinit : ∀ m : Fin (ψ.rank - 1), m.1 + 1 < ψ.rank - 1 →
      (U * ((dualDrinfeld ψ).baseChange f).atT - (carlitzTModule F L (f θ)).toTModule.atT * U) 0 m =
        0)
    (hlast : ∀ hm : ψ.rank - 2 < ψ.rank - 1,
      ((U * ((dualDrinfeld ψ).baseChange f).atT - (carlitzTModule F L (f θ)).toTModule.atT * U) 0
        ⟨ψ.rank - 2, hm⟩).natDegree ≤ 1) : U = 0 := by
  let M := ((dualDrinfeld ψ).baseChange f).atT
  have hcol : ∀ (m : Fin (ψ.rank - 1)) (hm : m.1 + 1 < ψ.rank - 1),
      (U * M - (carlitzTModule F L (f θ)).toTModule.atT * U) 0 m =
        U 0 m * C (f θ) + U 0 ⟨m.1 + 1, hm⟩ * X - (C (f θ) + X) * U 0 m := fun m hm ↦ by
    rw [Matrix.sub_apply]; refine congrArg₂ (· - ·) ?_ (by simp [Matrix.mul_apply])
    simp only [Matrix.mul_apply, M, bc_dual_atT, hm, ↓reduceIte, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero]; rw [sum_fin_ite_eq m.isLt, sum_fin_ite_eq hm]
  have h0 : 0 < ψ.rank - 1 := by omega
  by_cases hu0 : U 0 ⟨0, h0⟩ = 0
  · refine Matrix.ext fun i j ↦ ?_; fin_cases i
    suffices ∀ k (hk : k < ψ.rank - 1), U 0 ⟨k, hk⟩ = 0 from this j.1 j.isLt
    intro k; induction k with | zero => exact fun _ ↦ hu0 | succ k ih =>
      intro hk1; have heq := hinit ⟨k, by omega⟩ hk1
      rw [show ((dualDrinfeld ψ).baseChange f).atT = M from rfl, hcol ⟨k, by omega⟩ hk1,
        ih (by omega), zero_mul, mul_zero, zero_add, sub_zero] at heq
      exact (noZeroDivisors_frobeniusSkewPoly.eq_zero_or_eq_zero_of_mul_eq_zero heq).resolve_right
        X_ne_zero
  · let D := (U 0 ⟨0, h0⟩).natDegree
    have hall : ∀ k (hk : k < ψ.rank - 1), U 0 ⟨k, hk⟩ ≠ 0 ∧ (U 0 ⟨k, hk⟩).natDegree = D :=
      fun k ↦ by
      induction k with | zero => exact fun _ ↦ ⟨hu0, rfl⟩ | succ k ih =>
        intro hk1; obtain ⟨huk, hdeg⟩ := ih (by omega); have heq := hinit ⟨k, by omega⟩ hk1
        rw [show ((dualDrinfeld ψ).baseChange f).atT = M from rfl, hcol ⟨k, by omega⟩ hk1,
          sub_eq_zero] at heq
        have h1 : (X * U 0 ⟨k, by omega⟩).natDegree = 1 + D := by
          rw [natDegree_mul_of_ne_zero X_ne_zero huk, natDegree_X, hdeg]
        have h2 : (C (f θ) * U 0 ⟨k, by omega⟩ - U 0 ⟨k, by omega⟩ * C (f θ)).natDegree ≤ D :=
          (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le _ _).trans (by simp [hdeg]))
            ((natDegree_mul_le _ _).trans (by simp [hdeg])))
        have hdl : (U 0 ⟨k + 1, hk1⟩ * X).natDegree = 1 + D := by
          rw [show U 0 ⟨k + 1, hk1⟩ * X = X * U 0 ⟨k, by omega⟩ + (C (f θ) * U 0 ⟨k, by omega⟩ -
            U 0 ⟨k, by omega⟩ * C (f θ)) from by rw [eq_sub_of_add_eq' heq, add_mul]; abel,
            natDegree_add_eq_left_of_lt (by omega), h1]
        have huk1 : U 0 ⟨k + 1, hk1⟩ ≠ 0 := fun hz ↦ by
          rw [hz, zero_mul, natDegree_zero] at hdl; omega
        rw [natDegree_mul_of_ne_zero huk1 X_ne_zero, natDegree_X] at hdl; exact ⟨huk1, by omega⟩
    have hr2 : ψ.rank - 2 < ψ.rank - 1 := by omega
    let mlast : Fin (ψ.rank - 1) := ⟨ψ.rank - 2, hr2⟩; let i0 : Fin (ψ.rank - 1) := ⟨0, h0⟩
    have hlt : ¬ (ψ.rank - 2 + 1 < ψ.rank - 1) := by omega
    have hM_le : ∀ i : Fin (ψ.rank - 1), ((if i.1 = ψ.rank - 2 then (C (f θ) :
        FrobeniusSkewPoly F L) else 0) - C (f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff)) *
        X).natDegree ≤ 1 := fun i ↦ (natDegree_sub_le _ _).trans
      (max_le (by split_ifs <;> simp) (by simpa using natDegree_C_mul_X_pow_le _ 1))
    have hlast0 : M i0 mlast ≠ 0 ∧ (M i0 mlast).natDegree = 2 := by
      have hne : f (frobPow F K 1 ψ.leadCoeff)⁻¹ ≠ 0 :=
        (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr
          (inv_ne_zero (frobPow_ne_zero 1 (DrinfeldModule.leadCoeff_ne_zero F K ψ)))
      have hq : (C (f (frobPow F K 1 ψ.leadCoeff)⁻¹) * (X : FrobeniusSkewPoly F L) ^ 2).natDegree =
          2 := by rw [natDegree_mul_of_ne_zero (C_ne_zero_of hne) (pow_ne_zero _ X_ne_zero),
        natDegree_C, zero_add, natDegree_X_pow]
      have hdegM : (M i0 mlast).natDegree = 2 := by
        dsimp [M]; rw [bc_dual_atT]
        simp only [hlt, ↓reduceIte, i0, mlast, add_comm _ (C _ * X ^ 2)]
        rw [natDegree_add_eq_left_of_lt ((hM_le i0).trans_lt (by omega)), hq]
      exact ⟨fun hz ↦ by rw [hz, natDegree_zero] at hdegM; exact absurd hdegM (by decide), hdegM⟩
    have hsplit : (U * M - (carlitzTModule F L (f θ)).toTModule.atT * U) 0 mlast =
        U 0 i0 * M i0 mlast + ((∑ i ∈ Finset.univ.erase i0, U 0 i * M i mlast) -
          (C (f θ) + X) * U 0 mlast) := by
      rw [Matrix.sub_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, DrinfeldModule.toTModule_atT, Matrix.of_apply,
        carlitzTModule_atT]; abel
    have hrest_deg : ((∑ i ∈ Finset.univ.erase i0, U 0 i * M i mlast) -
        (C (f θ) + X) * U 0 mlast).natDegree ≤ D + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_le_iff.mpr fun _ hm ↦ ?_) ?_)
      · rw [finsetSum_coeff]; refine Finset.sum_eq_zero fun i hi ↦ coeff_eq_zero_of_natDegree_lt ?_
        have hine : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hdeg_i : (U 0 i).natDegree = D := by simpa [Fin.eta] using (hall i.1 i.isLt).2
        have hdeg_m : (M i mlast).natDegree ≤ 1 := by
          simp only [M, bc_dual_atT, hlt, ↓reduceIte, hine, add_zero, mlast]; exact hM_le i
        exact ((natDegree_mul_le _ _).trans (by omega)).trans_lt hm
      · have hCX : (C (f θ) + (X : FrobeniusSkewPoly F L)).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
        have hdeg_m : (U 0 mlast).natDegree = D := by
          simpa [mlast] using (hall mlast.1 mlast.isLt).2
        exact (natDegree_mul_le _ _).trans (by omega)
    have hlast_deg := hlast hr2
    rw [show ((dualDrinfeld ψ).baseChange f).atT = M from rfl, hsplit, natDegree_add_eq_left_of_lt
      (by rw [natDegree_mul_of_ne_zero hu0 hlast0.1, hlast0.2]; omega),
      natDegree_mul_of_ne_zero hu0 hlast0.1, hlast0.2] at hlast_deg; omega

/-- Uniqueness of reduced representatives modulo $\mathrm{Der}_{\mathrm{in}}(\psi^\vee, C)$. -/
theorem dualDrinfeld_unique_reduced {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (U : Matrix (Fin 1) (Fin (ψ.rank - 1)) (FrobeniusSkewPoly F K))
    (hinit : ∀ m : Fin (ψ.rank - 1), m.1 + 1 < ψ.rank - 1 →
      (U * (dualDrinfeld ψ).atT - (carlitzTModule F K θ).toTModule.atT * U) 0 m = 0)
    (hlast : ∀ hm : ψ.rank - 2 < ψ.rank - 1,
      ((U * (dualDrinfeld ψ).atT - (carlitzTModule F K θ).toTModule.atT * U) 0
        ⟨ψ.rank - 2, hm⟩).natDegree ≤ 1) : U = 0 := by
  rw [← baseChange_id_atT] at hinit hlast
  exact dualDrinfeld_baseChange_unique_reduced ψ hr (AlgHom.id F K) U hinit hlast

end InnerBiderivCycles

end Papers.arxiv_2606_14399

end
