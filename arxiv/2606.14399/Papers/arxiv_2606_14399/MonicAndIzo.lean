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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Monic Reduction, Isomorphism Algorithm (`ComputeIzo`), and Frobenius Descent

Formalizes monicization (`DDC.tex:779-807`), Algorithm 4 `ComputeIzo` (`DDC.tex:654-695`), and
Frobenius descent, reduced forms, and `IsALD` invariance (`DDC.tex:960-1020`) in `arXiv:2606.14399`.

## Main declarations

* `Papers.arxiv_2606_14399.diagConjDrinfeld`, `Papers.arxiv_2606_14399.diagConjTriangularEquiv`,
  `Papers.arxiv_2606_14399.prop_monic_drinfeld`
* `Papers.arxiv_2606_14399.computeIzo`, `Papers.arxiv_2606_14399.computeIzo_spec`,
  `Papers.arxiv_2606_14399.computeIzo_eq_none_iff`
* `Papers.arxiv_2606_14399.reduced_eq_of_inDerIn`,
  `Papers.arxiv_2606_14399.inDerIn_baseChange_iff`,
  `Papers.arxiv_2606_14399.exists_reduced_over_finite_ext`,
  `Papers.arxiv_2606_14399.isALD_diagConj_iff`,
  `Papers.arxiv_2606_14399.isALD_baseChange_of_finite`

## Source correspondence

* `DDC.tex:654-695`: `computeIzo`, `computeIzo_spec`, `computeIzo_eq_none_iff`.
* `DDC.tex:779-807`: `diagConjDrinfeld`, `diagConjTriangularEquiv`, `prop_monic_drinfeld`.
* `DDC.tex:960-1020`: `reduced_eq_of_inDerIn`, `inDerIn_baseChange_iff`,
  `exists_reduced_over_finite_ext`, `isALD_diagConj_iff`, `isALD_baseChange_of_finite`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Diagonal Conjugation and Proposition `prop:monic_drinfeld` -/

section Helpers

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma rank_pos {θ : K} (ψ : DrinfeldModule F K θ) : 0 < ψ.rank := by
  rw [DrinfeldModule.rank_def]; exact ψ.pos_rank

private lemma baseChange_pos {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L]
    [Algebra F L] (f : K →ₐ[F] L) : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree := by
  rw [natDegree_baseChangeAlgHom]; exact ψ.pos_rank

private lemma C_ne_zero {c : K} (hc : c ≠ 0) : (C c : FrobeniusSkewPoly F K) ≠ 0 :=
  fun h0 ↦ hc (by simpa using congrArg (fun p : FrobeniusSkewPoly F K ↦ p.coeff 0) h0)

private lemma X_ne_zero : (X : FrobeniusSkewPoly F K) ≠ 0 := fun h0 ↦
  Nat.one_ne_zero (by simpa using congrArg (fun p : FrobeniusSkewPoly F K ↦ p.natDegree) h0)

private lemma natDegree_C_mul_left {c : K} (hc : c ≠ 0) (p : FrobeniusSkewPoly F K) :
    (C c * p).natDegree = p.natDegree := by classical
  exact if hp : p = 0 then by simp [hp] else by
    rw [natDegree_mul_of_ne_zero (C_ne_zero hc) hp, natDegree_C, zero_add]

private lemma natDegree_C_mul_right {c : K} (hc : c ≠ 0) (p : FrobeniusSkewPoly F K) :
    (p * C c).natDegree = p.natDegree := by classical
  exact if hp : p = 0 then by simp [hp] else by
    rw [natDegree_mul_of_ne_zero hp (C_ne_zero hc), natDegree_C, add_zero]

private lemma C_mul_X_pow_ne_zero {c : K} (hc : c ≠ 0) (k : ℕ) :
    C c * (X : FrobeniusSkewPoly F K) ^ k ≠ 0 :=
  skew_mul_ne_zero (C_ne_zero hc) (pow_ne_zero _ X_ne_zero)

private lemma natDegree_C_mul_X_pow {c : K} (hc : c ≠ 0) (k : ℕ) :
    (C c * (X : FrobeniusSkewPoly F K) ^ k).natDegree = k := by
  rw [natDegree_C_mul_left hc, natDegree_X_pow]

private lemma baseChangeAlgHom_id (p : FrobeniusSkewPoly F K) :
    baseChangeAlgHom F K (AlgHom.id F K) p = p := TauCeti.OreExtension.ext fun _ ↦ by simp

private lemma baseChangeAlgHom_comp {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂]
    [Algebra F L₁] [Algebra F L₂] (f : K →ₐ[F] L₁) (g : L₁ →ₐ[F] L₂) (p : FrobeniusSkewPoly F K) :
    baseChangeAlgHom F L₁ g (baseChangeAlgHom F K f p) = baseChangeAlgHom F K (g.comp f) p :=
  TauCeti.OreExtension.ext fun _ ↦ by simp

private lemma baseChange_rank {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L]
    [Algebra F L] (f : K →ₐ[F] L) (h : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f h).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT,
    natDegree_baseChangeAlgHom]

private lemma baseChange_leadCoeff {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L]
    [Algebra F L] (f : K →ₐ[F] L) (h : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f h).leadCoeff = f ψ.leadCoeff := by
  rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT,
    leadingCoeff_def, leadingCoeff_def, natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom]

private lemma natDegree_neg_le (p : FrobeniusSkewPoly F K) : (-p).natDegree ≤ p.natDegree :=
  natDegree_le_iff.mpr fun _ hi ↦ by rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hi, neg_zero]

private lemma natDegree_neg_eq (p : FrobeniusSkewPoly F K) : (-p).natDegree = p.natDegree :=
  (natDegree_neg_le p).antisymm (by have h := natDegree_neg_le (-p); rwa [neg_neg] at h)

private lemma natDegree_sub_le (p q : FrobeniusSkewPoly F K) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree :=
  (sub_eq_add_neg p q ▸ natDegree_add_le p (-q)).trans (max_le_max_left _ (natDegree_neg_le q))

private lemma natDegree_add_eq_left_of_lt {p q : FrobeniusSkewPoly F K}
    (h : q.natDegree < p.natDegree) : (p + q).natDegree = p.natDegree := by
  refine ((natDegree_add_le p q).trans (max_le le_rfl h.le)).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero, ← leadingCoeff_def]
  exact fun hlc ↦ by have hp := leadingCoeff_eq_zero.mp hlc; rw [hp, natDegree_zero] at h; omega

end Helpers

section Monicization

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Conjugate a Drinfeld module `ψ` by a nonzero constant `μ ∈ Kˣ` (`μ ↦ C μ * ψ * C μ⁻¹`),
producing a Drinfeld module with leading coefficient `μ * ψ.leadCoeff / μ^{q^r}`. -/
def diagConjDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0) :
    DrinfeldModule F K θ where
  atT := C μ * ψ.atT * C (μ⁻¹)
  diffConst_eq := by
    simp only [map_mul, diffConstAlgHom_C, ψ.diffConst_eq]
    rw [mul_assoc, mul_comm θ (μ⁻¹), ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  pos_rank := by
    rw [natDegree_C_mul_right (inv_ne_zero hμ), natDegree_C_mul_left hμ]; exact ψ.pos_rank

@[simp, grind =]
theorem diagConjDrinfeld_atT {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0) :
    (diagConjDrinfeld ψ μ hμ).atT = C μ * ψ.atT * C (μ⁻¹) := by rfl

theorem diagConjDrinfeld_rank {θ : K} (ψ : DrinfeldModule F K θ) (μ : K) (hμ : μ ≠ 0) :
    (diagConjDrinfeld ψ μ hμ).rank = ψ.rank := by
  rw [DrinfeldModule.rank_def, DrinfeldModule.rank_def, diagConjDrinfeld_atT,
    natDegree_C_mul_right (inv_ne_zero hμ), natDegree_C_mul_left hμ]

theorem diagConjDrinfeld_isMonic {θ : K} (ψ : DrinfeldModule F K θ) {μ : K} (hμ : μ ≠ 0)
    (hroot : μ ^ (Nat.card F ^ ψ.rank - 1) = ψ.leadCoeff) :
    (diagConjDrinfeld ψ μ hμ).IsMonic := by
  have hc := C_ne_zero (F := F) hμ
  rw [DrinfeldModule.isMonic_iff, diagConjDrinfeld_atT,
    leadingCoeff_mul_of_ne_zero (skew_mul_ne_zero hc ψ.atT_ne_zero)
      (C_ne_zero (F := F) (inv_ne_zero hμ)),
    leadingCoeff_mul_of_ne_zero hc ψ.atT_ne_zero, natDegree_mul_of_ne_zero hc ψ.atT_ne_zero]
  simp only [leadingCoeff_C, natDegree_C, zero_add, frobPow_apply, pow_zero, pow_one]
  have hmul : μ ^ (Nat.card F ^ ψ.rank) = ψ.leadCoeff * μ := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow _ _ Finite.card_pos), pow_succ, hroot]
  rw [← DrinfeldModule.leadCoeff_def, ← DrinfeldModule.rank_def, inv_pow, hmul,
    mul_comm μ, mul_inv_cancel₀ (mul_ne_zero (DrinfeldModule.leadCoeff_ne_zero F K ψ) hμ)]

/-- Diagonal conjugation of a triangular $t$-module $\Upsilon(\psi_1, \psi_2, \delta)$ by
$D = \mathrm{diag}(\xi, \mu)$ yields an isomorphic triangular $t$-module. -/
def diagConjTriangularEquiv {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) {ξ μ : K} (hξ : ξ ≠ 0) (hμ : μ ≠ 0) :
    TModule.Equiv (triangularTModule F K ψ₁ ψ₂ δ)
      (triangularTModule F K (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ)
        (C μ * δ * C (ξ⁻¹))) :=
  let D : Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then C ξ else C μ) else 0
  let Dinv : Matrix (Fin 2) (Fin 2) (FrobeniusSkewPoly F K) :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then C (ξ⁻¹) else C (μ⁻¹)) else 0
  TModule.Equiv.ofConj D Dinv
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply,
      ← C_mul, mul_inv_cancel₀ hξ, mul_inv_cancel₀ hμ, C_one])
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply,
      ← C_mul, inv_mul_cancel₀ hξ, inv_mul_cancel₀ hμ, C_one])
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, diagConjDrinfeld_atT, mul_assoc])

private lemma split_X_pow_sub_C {K' : Type v} [Field K'] {n : ℕ} (hn : 1 ≤ n) {a : K'}
    (ha : a ≠ 0) (L : Type v) [Field L] [Algebra K' L]
    (hsplit : Polynomial.Splits ((Polynomial.X ^ n - Polynomial.C a).map (algebraMap K' L))) :
    ∃ x : L, x ≠ 0 ∧ x ^ n = algebraMap K' L a := by
  set Q : Polynomial L := Polynomial.X ^ n - Polynomial.C (algebraMap K' L a)
  have hdeg : Q.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := Q.roots) fun h0 ↦ by
    have hc := hdeg ▸ Polynomial.splits_iff_card_roots.mp (by simpa [Q] using hsplit)
    rw [h0, Multiset.card_zero] at hc; omega
  have hroot : x ^ n = algebraMap K' L a := by
    simpa [Q, sub_eq_zero] using (Polynomial.mem_roots hQ0).mp hx
  exact ⟨x, fun hx0 ↦ (map_ne_zero _).mpr ha
    (by rw [hx0, zero_pow (by omega : n ≠ 0)] at hroot; exact hroot.symm), hroot⟩

/-- Proposition `prop:monic_drinfeld` (`DDC.tex:779-807`): every triangular $t$-module over $K$
is isomorphic over a finite extension $L / K$ to a monic triangular $t$-module preserving ranks,
$\deg_\tau \delta$, and non-nilpotence. -/
theorem prop_monic_drinfeld {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L)
      (_ : FiniteDimensional K L)
      (ψ₁' ψ₂' : DrinfeldModule F L ((Algebra.algHom F K L) θ)) (δ' : FrobeniusSkewPoly F L),
      IsMonicTriangular F L ψ₁' ψ₂' ∧
      ψ₁'.rank = ψ₁.rank ∧
      ψ₂'.rank = ψ₂.rank ∧
      δ'.natDegree = δ.natDegree ∧
      (diffConstAlgHom F K δ = 0 → diffConstAlgHom F L δ' = 0) ∧
      ∃ (h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree)
        (h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree),
        Nonempty (TModule.Equiv
          (triangularTModule F L
            (ψ₁.baseChange (Algebra.algHom F K L) h₁)
            (ψ₂.baseChange (Algebra.algHom F K L) h₂)
            (baseChangeAlgHom F K (Algebra.algHom F K L) δ))
          (triangularTModule F L ψ₁' ψ₂' δ')) := by
  have hn₁ := Nat.sub_pos_of_lt (Nat.one_lt_pow (rank_pos ψ₁).ne' (Finite.one_lt_card (α := F)))
  have hn₂ := Nat.sub_pos_of_lt (Nat.one_lt_pow (rank_pos ψ₂).ne' (Finite.one_lt_card (α := F)))
  let P₁ : Polynomial K := Polynomial.X ^ (Nat.card F ^ ψ₁.rank - 1) - Polynomial.C ψ₁.leadCoeff
  let P₂ : Polynomial K := Polynomial.X ^ (Nat.card F ^ ψ₂.rank - 1) - Polynomial.C ψ₂.leadCoeff
  let L := (P₁ * P₂).SplittingField
  have hP_ne0 : ∀ (c : K) {n : ℕ}, 1 ≤ n → Polynomial.X ^ n - Polynomial.C c ≠ 0 :=
    fun c n hn h0 ↦ by
      have hd := Polynomial.natDegree_X_pow_sub_C (n := n) c
      rw [h0, Polynomial.natDegree_zero] at hd; omega
  have hsplits := (Polynomial.splits_mul
    (Polynomial.map_ne_zero (hP_ne0 _ hn₁)) (Polynomial.map_ne_zero (hP_ne0 _ hn₂))).mp
    (by simpa only [Polynomial.map_mul] using Polynomial.SplittingField.splits (P₁ * P₂))
  obtain ⟨μ, hμ0, hμroot⟩ :=
    split_X_pow_sub_C hn₁ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁) L hsplits.1
  obtain ⟨ξ, hξ0, hξroot⟩ :=
    split_X_pow_sub_C hn₂ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂) L hsplits.2
  let ψ₁L := ψ₁.baseChange (Algebra.algHom F K L) (baseChange_pos ψ₁ _)
  let ψ₂L := ψ₂.baseChange (Algebra.algHom F K L) (baseChange_pos ψ₂ _)
  let δL := baseChangeAlgHom F K (Algebra.algHom F K L) δ
  have hrk₁ := baseChange_rank ψ₁ (Algebra.algHom F K L) (baseChange_pos ψ₁ _)
  have hrk₂ := baseChange_rank ψ₂ (Algebra.algHom F K L) (baseChange_pos ψ₂ _)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    diagConjDrinfeld ψ₁L μ hμ0, diagConjDrinfeld ψ₂L ξ hξ0, C μ * δL * C (ξ⁻¹),
    (isMonicTriangular_iff F L _ _).mpr
      ⟨diagConjDrinfeld_isMonic ψ₁L hμ0 (by rw [hrk₁, baseChange_leadCoeff]; exact hμroot),
        diagConjDrinfeld_isMonic ψ₂L hξ0 (by rw [hrk₂, baseChange_leadCoeff]; exact hξroot)⟩,
    by rw [diagConjDrinfeld_rank, hrk₁], by rw [diagConjDrinfeld_rank, hrk₂],
    by rw [natDegree_C_mul_right (inv_ne_zero hξ0), natDegree_C_mul_left hμ0,
      natDegree_baseChangeAlgHom],
    fun hdiff ↦ by simp [δL, diffConstAlgHom_baseChange, hdiff],
    baseChange_pos ψ₁ _, baseChange_pos ψ₂ _, ⟨diagConjTriangularEquiv ψ₁L ψ₂L δL hξ0 hμ0⟩⟩

end Monicization

/-! ### 2. Algorithm 4 (`ComputeIzo`) with Soundness and Completeness (`DDC.tex:654-695`) -/

section ComputeIzo

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma natDegree_sub_step_lt {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (hr : ψ₂.rank < ψ₁.rank) {δ : FrobeniusSkewPoly F K} (hδ : ψ₁.rank ≤ δ.natDegree)
    {μ : K} (hμ : frobPow F K ψ₁.rank μ = -(δ.leadingCoeff / ψ₁.leadCoeff)) :
    (δ - (C μ * X ^ (δ.natDegree - ψ₁.rank) * ψ₂.atT -
      ψ₁.atT * (C μ * X ^ (δ.natDegree - ψ₁.rank)))).natDegree < δ.natDegree := by
  let d := δ.natDegree; let r := ψ₁.rank
  have hd_pos : 0 < d := lt_of_lt_of_le (rank_pos ψ₁) hδ
  have hμ0 : μ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, eq_comm, neg_eq_zero, div_eq_zero_iff] at hμ
    have hδ0 := leadingCoeff_eq_zero.mp
      (hμ.resolve_right (DrinfeldModule.leadCoeff_ne_zero F K ψ₁))
    exact hd_pos.ne' (by simp [d, hδ0])
  let term : FrobeniusSkewPoly F K := C μ * X ^ (d - r)
  have h1_lt : (term * ψ₂.atT).natDegree < d := by
    rw [natDegree_mul_of_ne_zero (C_mul_X_pow_ne_zero hμ0 _) ψ₂.atT_ne_zero,
      natDegree_C_mul_X_pow hμ0, ← DrinfeldModule.rank_def]; omega
  have h2_deg : (ψ₁.atT * term).natDegree = d := by
    rw [natDegree_mul_of_ne_zero ψ₁.atT_ne_zero (C_mul_X_pow_ne_zero hμ0 _),
      ← DrinfeldModule.rank_def, natDegree_C_mul_X_pow hμ0]; omega
  let G := term * ψ₂.atT - ψ₁.atT * term
  have hcoeff_d : (δ - G).coeff d = 0 := by
    rw [coeff_sub, ← leadingCoeff_def, show G = term * ψ₂.atT - ψ₁.atT * term from rfl,
      coeff_sub, coeff_eq_zero_of_natDegree_lt h1_lt, zero_sub, ← h2_deg, ← leadingCoeff_def,
      leadingCoeff_mul_of_ne_zero (F := F) (K := K) ψ₁.atT_ne_zero (C_mul_X_pow_ne_zero hμ0 _),
      leadingCoeff_mul_of_ne_zero (F := F) (K := K) (C_ne_zero (F := F) hμ0)
        (pow_ne_zero _ X_ne_zero)]
    simp only [leadingCoeff_C, natDegree_C, frobPow_zero, leadingCoeff_X_pow, mul_one]
    rw [← DrinfeldModule.rank_def, ← DrinfeldModule.leadCoeff_def, hμ, mul_neg,
      mul_div_cancel₀ _ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁), neg_neg, sub_self]
  refine Nat.lt_of_le_of_ne ((natDegree_sub_le δ G).trans
    (max_le le_rfl ((natDegree_sub_le _ _).trans (max_le h1_lt.le h2_deg.le)))) fun heq ↦ ?_
  by_cases hzero : δ - G = 0
  · rw [hzero, natDegree_zero] at heq; exact hd_pos.ne heq
  · exact leadingCoeff_eq_zero.not.mpr hzero (by rw [leadingCoeff_def, heq]; exact hcoeff_d)

private def computeIzoAux {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr : ψ₂.rank < ψ₁.rank) (δ : FrobeniusSkewPoly F K) : Option (FrobeniusSkewPoly F K) := by
  classical
  exact if hδ : ψ₁.rank ≤ δ.natDegree then
    if hμ : ∃ μ : K, frobPow F K ψ₁.rank μ = -(δ.leadingCoeff / ψ₁.leadCoeff) then
      let term := C (Classical.choose hμ) * (X : FrobeniusSkewPoly F K) ^ (δ.natDegree - ψ₁.rank)
      (computeIzoAux ψ₁ ψ₂ hr (δ - (term * ψ₂.atT - ψ₁.atT * term))).map (fun rest ↦ term + rest)
    else none
  else if δ = 0 then some 0 else none
termination_by δ.natDegree
decreasing_by simpa [term] using natDegree_sub_step_lt hr hδ (Classical.choose_spec hμ)

/-- Algorithm 4 (`ComputeIzo`, `DDC.tex:654-695`): computes `u` with
`δ₁ - δ₂ = u * ψ₂.atT - ψ₁.atT * u` when `ψ₂.rank < ψ₁.rank`. -/
def computeIzo {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr : ψ₂.rank < ψ₁.rank)
    (δ₁ δ₂ : FrobeniusSkewPoly F K) : Option (FrobeniusSkewPoly F K) :=
  computeIzoAux ψ₁ ψ₂ hr (δ₁ - δ₂)

private lemma degree_and_leading_of_bideriv {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (hr : ψ₂.rank < ψ₁.rank) {u : FrobeniusSkewPoly F K} (hu0 : u ≠ 0) :
    (u * ψ₂.atT - ψ₁.atT * u).natDegree = ψ₁.rank + u.natDegree ∧
      (u * ψ₂.atT - ψ₁.atT * u).leadingCoeff =
        -(ψ₁.leadCoeff * frobPow F K ψ₁.rank u.leadingCoeff) := by
  have hu2_lt : (u * ψ₂.atT).natDegree < (ψ₁.atT * u).natDegree := by
    rw [natDegree_mul_of_ne_zero hu0 ψ₂.atT_ne_zero, natDegree_mul_of_ne_zero ψ₁.atT_ne_zero hu0,
      ← DrinfeldModule.rank_def, ← DrinfeldModule.rank_def]; omega
  have hdeg1 : (ψ₁.atT * u).natDegree = ψ₁.rank + u.natDegree := by
    rw [natDegree_mul_of_ne_zero ψ₁.atT_ne_zero hu0, ← DrinfeldModule.rank_def]
  have hdeg : (u * ψ₂.atT - ψ₁.atT * u).natDegree = ψ₁.rank + u.natDegree := by
    rw [sub_eq_add_neg, add_comm (u * ψ₂.atT),
      natDegree_add_eq_left_of_lt (by rw [natDegree_neg_eq]; exact hu2_lt), natDegree_neg_eq, hdeg1]
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff_def, hdeg, coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega), zero_sub,
    ← hdeg1, ← leadingCoeff_def, leadingCoeff_mul_of_ne_zero ψ₁.atT_ne_zero hu0,
    ← DrinfeldModule.rank_def, ← DrinfeldModule.leadCoeff_def]

private lemma computeIzoAux_spec {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr : ψ₂.rank < ψ₁.rank) (δ u : FrobeniusSkewPoly F K) :
    computeIzoAux ψ₁ ψ₂ hr δ = some u ↔ δ = u * ψ₂.atT - ψ₁.atT * u := by
  classical
  induction hd : δ.natDegree using Nat.strong_induction_on generalizing δ u with
  | ind d ih =>
    subst hd; unfold computeIzoAux; split_ifs with hle hμ h0
    · set term : FrobeniusSkewPoly F K := C (Classical.choose hμ) * X ^ (δ.natDegree - ψ₁.rank)
      set G : FrobeniusSkewPoly F K := term * ψ₂.atT - ψ₁.atT * term
      have ih_rec := fun rest ↦ ih (δ - G).natDegree
        (natDegree_sub_step_lt hr hle (Classical.choose_spec hμ)) (δ - G) rest rfl
      refine ⟨fun hsome ↦ ?_, fun hu ↦ ?_⟩
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hsome
        rw [sub_eq_iff_eq_add.mp ((ih_rec rest).mp hrest)]; dsimp [G]
        simp only [add_mul, mul_add]; abel
      · exact Option.map_eq_some_iff.mpr ⟨u - term, (ih_rec _).mpr (by
          rw [hu]; dsimp [G]; simp only [sub_mul, mul_sub]; abel), by abel⟩
    · refine ⟨False.elim, fun hu ↦ absurd ?_ hμ⟩
      rcases eq_or_ne u 0 with rfl | hu0
      · exact ⟨0, by simp [hu]⟩
      · obtain ⟨_, hlc⟩ := degree_and_leading_of_bideriv hr hu0; rw [← hu] at hlc
        exact ⟨u.leadingCoeff, by rw [hlc, neg_div, neg_neg,
          mul_div_cancel_left₀ _ (DrinfeldModule.leadCoeff_ne_zero F K ψ₁)]⟩
    · subst h0; simp only [Option.some.injEq]; refine ⟨by rintro rfl; simp, fun hu ↦ ?_⟩
      by_contra hu0; obtain ⟨hd, _⟩ := degree_and_leading_of_bideriv hr (Ne.symm hu0)
      rw [← hu, natDegree_zero] at hd; have := rank_pos ψ₁; omega
    · exact ⟨False.elim, fun hu ↦ by
        by_cases hu0 : u = 0
        · exact h0 (by simp [hu, hu0])
        · obtain ⟨hd, _⟩ := degree_and_leading_of_bideriv hr hu0; rw [← hu] at hd; omega⟩

/-- Soundness and completeness of `computeIzo` (`DDC.tex:654-695`). -/
theorem computeIzo_spec {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr : ψ₂.rank < ψ₁.rank)
    (δ₁ δ₂ u : FrobeniusSkewPoly F K) :
    computeIzo ψ₁ ψ₂ hr δ₁ δ₂ = some u ↔ δ₁ - δ₂ = u * ψ₂.atT - ψ₁.atT * u :=
  computeIzoAux_spec ψ₁ ψ₂ hr (δ₁ - δ₂) u

theorem computeIzo_eq_none_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr : ψ₂.rank < ψ₁.rank)
    (δ₁ δ₂ : FrobeniusSkewPoly F K) :
    computeIzo ψ₁ ψ₂ hr δ₁ δ₂ = none ↔ ¬ InDerIn ψ₁ ψ₂ (δ₁ - δ₂) := by
  rw [inDerIn_iff, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h ⟨u, hu⟩ ↦ h u ((computeIzo_spec ψ₁ ψ₂ hr δ₁ δ₂ u).mpr hu),
    fun h u hu ↦ h ⟨u, (computeIzo_spec ψ₁ ψ₂ hr δ₁ δ₂ u).mp hu⟩⟩

end ComputeIzo

/-! ### 3. Frobenius Descent, Reduced Forms, and `IsALD` Invariance (`DDC.tex:960-1020`) -/

section FrobeniusDescentAndReduced

private abbrev frobTower (F : Type u) (K : Type v) (L : Type w) [Field F] [Fintype F]
    [Field K] [Field L] [Algebra F L] [Algebra K L] (N : ℕ) : Subfield L :=
  (algebraMap K L).fieldRange.comap (frobPow F L N).toRingHom

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Uniqueness of reduced forms modulo inner biderivations (`DDC.tex:960-990`). -/
theorem reduced_eq_of_inDerIn {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} (hr : ψ₂.rank < ψ₁.rank)
    {δ₁ δ₂ : FrobeniusSkewPoly F K} (h₁ : δ₁.natDegree < ψ₁.rank)
    (h₂ : δ₂.natDegree < ψ₁.rank) (h : InDerIn ψ₁ ψ₂ (δ₁ - δ₂)) : δ₁ = δ₂ := by
  rw [inDerIn_iff] at h; obtain ⟨u, hu⟩ := h
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_mul, mul_zero, sub_zero] at hu; exact sub_eq_zero.mp hu
  · obtain ⟨hdeg, _⟩ := degree_and_leading_of_bideriv hr hu0
    have hle := (natDegree_sub_le δ₁ δ₂).trans_lt (max_lt h₁ h₂); rw [hu, hdeg] at hle; omega

private lemma coeff_X_pow_mul (m : ℕ) (q : FrobeniusSkewPoly F K) (n : ℕ) :
    coeff ((X : FrobeniusSkewPoly F K) ^ m * q) n =
      if m ≤ n then frobPow F K m (q.coeff (n - m)) else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => cases n with
    | zero => rw [pow_succ', mul_assoc, coeff_X_mul_zero]; simp
    | succ n =>
      have h1 : ∀ y : K, FiniteField.frobeniusAlgHom F K y = frobPow F K 1 y :=
        fun y ↦ (frobPow_eq_iterate F K 1 y).symm
      rw [pow_succ', mul_assoc, coeff_X_mul_succ, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply,
        add_zero, ih n, h1]
      by_cases hmn : m ≤ n
      · simp only [hmn, Nat.succ_le_succ hmn, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
        rw [← frobPow_add, add_comm 1 m]
      · simp only [hmn, show ¬ m + 1 ≤ n + 1 by omega, ↓reduceIte, map_zero]

private lemma coeff_mul_eq_sum (p q : FrobeniusSkewPoly F K) (n : ℕ) :
    (p * q).coeff n =
      ∑ a ∈ Finset.range (n + 1), p.coeff a * frobPow F K a (q.coeff (n - a)) := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m c p _ _ ih =>
    rw [add_mul, coeff_add, ih, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul]
    simp only [coeff_add, add_mul, Finset.sum_add_distrib]; congr 1
    split_ifs with hm
    · rw [Finset.sum_eq_single m (fun a _ ha ↦ by simp [ha.symm])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    · rw [Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp [show m ≠ a by omega], mul_zero]

private lemma frobTower_of_mem {L : Type w} [Field L] [Algebra F L] [Algebra K L]
    {x : L} (hx : x ∈ (algebraMap K L).fieldRange) (N : ℕ) : x ∈ frobTower F K L N := by
  obtain ⟨c, rfl⟩ := hx; exact ⟨frobPow F K N c, by simp [frobPow_apply]⟩

private lemma frobTower_baseChange_atT {θ : K} (ψ : DrinfeldModule F K θ)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (h : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ.atT).natDegree) (N i : ℕ) :
    (ψ.baseChange (Algebra.algHom F K L) h).atT.coeff i ∈ frobTower F K L N := by
  rw [DrinfeldModule.baseChange_atT]; exact frobTower_of_mem ⟨ψ.atT.coeff i, by simp; rfl⟩ N

private lemma frobTower_shift {L : Type w} [Field L] [Algebra F L] [Algebra K L]
    {M N k d : ℕ} (h : M + d = N + k) {x : L} (hx : x ∈ frobTower F K L M) :
    frobPow F L k x ∈ frobTower F K L N := by
  obtain ⟨c, hc⟩ := hx; refine ⟨frobPow F K d c, ?_⟩
  change algebraMap K L c = frobPow F L M x at hc
  change algebraMap K L (frobPow F K d c) = frobPow F L N (frobPow F L k x)
  rw [← frobPow_add, ← h, add_comm M d, frobPow_add, ← hc]; simp [frobPow_apply]

private lemma frobTower_mono {L : Type w} [Field L] [Algebra F L] [Algebra K L]
    {M N : ℕ} (h : M ≤ N) {x : L} (hx : x ∈ frobTower F K L M) : x ∈ frobTower F K L N := by
  simpa using frobTower_shift (k := 0) (d := N - M) (by omega) hx

private lemma frobTower_mul_poly {L : Type w} [Field L] [Algebra F L] [Algebra K L]
    {N : ℕ} {p q : FrobeniusSkewPoly F L} (hp : ∀ i, p.coeff i ∈ frobTower F K L N)
    (hq : ∀ i, q.coeff i ∈ frobTower F K L N) (n : ℕ) : (p * q).coeff n ∈ frobTower F K L N := by
  rw [coeff_mul_eq_sum]
  exact sum_mem fun a _ ↦ mul_mem (hp a) (frobTower_shift (k := a) rfl (hq (n - a)))

private lemma exists_inFrobTower_of_bideriv {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (hr : ψ₂.rank < ψ₁.rank) (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L]
    (h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree)
    (h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree)
    (u : FrobeniusSkewPoly F L) (M : ℕ) :
    (∀ i, (u * (ψ₂.baseChange (Algebra.algHom F K L) h₂).atT -
        (ψ₁.baseChange (Algebra.algHom F K L) h₁).atT * u).coeff i ∈ frobTower F K L M) →
    ∃ N : ℕ, ∀ i, u.coeff i ∈ frobTower F K L N := by
  let ψ₁L := ψ₁.baseChange (Algebra.algHom F K L) h₁
  let ψ₂L := ψ₂.baseChange (Algebra.algHom F K L) h₂
  have hrL : ψ₂L.rank < ψ₁L.rank := by rwa [baseChange_rank ψ₁, baseChange_rank ψ₂]
  induction hd : u.natDegree using Nat.strong_induction_on generalizing u M with
  | ind d ih =>
    intro hΔ; by_cases hu0 : u = 0
    · exact ⟨0, fun i ↦ by simp [hu0]⟩
    · obtain ⟨_, hlc⟩ := degree_and_leading_of_bideriv hrL hu0
      have hinv : -(ψ₁L.leadCoeff)⁻¹ ∈ frobTower F K L M := frobTower_of_mem
        ⟨-(ψ₁.leadCoeff)⁻¹, by rw [baseChange_leadCoeff, map_neg, map_inv₀]; rfl⟩ M
      have hulc : u.leadingCoeff ∈ frobTower F K L (M + ψ₁L.rank) := by
        have hmul := mul_mem hinv (hΔ (u * ψ₂L.atT - ψ₁L.atT * u).natDegree)
        rw [← leadingCoeff_def, hlc, neg_mul_neg, ← mul_assoc,
          inv_mul_cancel₀ (DrinfeldModule.leadCoeff_ne_zero F L ψ₁L), one_mul] at hmul
        change frobPow F L (M + ψ₁L.rank) u.leadingCoeff ∈ (algebraMap K L).fieldRange
        rwa [frobPow_add]
      by_cases hudeg0 : u.natDegree = 0
      · exact ⟨M + ψ₁L.rank, fun
          | 0 => by simpa [leadingCoeff_def, hudeg0] using hulc
          | i + 1 => by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _⟩
      · let term : FrobeniusSkewPoly F L := C u.leadingCoeff * X ^ u.natDegree
        have hterm : ∀ i, term.coeff i ∈ frobTower F K L (M + ψ₁L.rank) := fun i ↦ by
          simp only [term, C_mul_X_pow_eq_monomial, coeff_monomial]
          split_ifs; exacts [hulc, zero_mem _]
        have hle : (u - term).natDegree ≤ u.natDegree - 1 := natDegree_le_iff.mpr fun i hi ↦ by
          rw [coeff_sub]; simp only [term, C_mul_X_pow_eq_monomial, coeff_monomial]
          split_ifs with hieq
          · subst hieq; simp [← leadingCoeff_def]
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < i)]
        have hΔ' : ∀ i, ((u - term) * ψ₂L.atT - ψ₁L.atT * (u - term)).coeff i ∈
            frobTower F K L (M + ψ₁L.rank) := fun i ↦ by
          rw [show (u - term) * ψ₂L.atT - ψ₁L.atT * (u - term) = (u * ψ₂L.atT - ψ₁L.atT * u) -
              (term * ψ₂L.atT - ψ₁L.atT * term) by simp only [sub_mul, mul_sub]; abel, coeff_sub]
          refine sub_mem (frobTower_mono (Nat.le_add_right _ _) (hΔ i)) ?_
          rw [coeff_sub]; exact sub_mem
            (frobTower_mul_poly hterm (frobTower_baseChange_atT ψ₂ L h₂ _) i)
            (frobTower_mul_poly (frobTower_baseChange_atT ψ₁ L h₁ _) hterm i)
        obtain ⟨N', hN'⟩ := ih _ (by omega) (u - term) (M + ψ₁L.rank) rfl hΔ'
        exact ⟨max N' (M + ψ₁L.rank), fun i ↦ by
          rw [← sub_add_cancel u term, coeff_add]
          exact add_mem (frobTower_mono (le_max_left _ _) (hN' i))
            (frobTower_mono (le_max_right _ _) (hterm i))⟩

private lemma descent_step_inFrobTower {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree)
    (h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree)
    {δ : FrobeniusSkewPoly F K} {u : FrobeniusSkewPoly F L}
    (hu : baseChangeAlgHom F K (Algebra.algHom F K L) δ =
      u * (ψ₂.baseChange (Algebra.algHom F K L) h₂).atT -
        (ψ₁.baseChange (Algebra.algHom F K L) h₁).atT * u)
    {N : ℕ} (hN : ∀ i, u.coeff i ∈ frobTower F K L (N + 1)) :
    ∀ i, u.coeff i ∈ frobTower F K L N := by
  classical
  let ψ₁L := ψ₁.baseChange (Algebra.algHom F K L) h₁
  let ψ₂L := ψ₂.baseChange (Algebra.algHom F K L) h₂
  by_contra hcontra; obtain ⟨i₀, hi₀⟩ := not_forall.mp hcontra
  let S := (Finset.range (u.natDegree + 1)).filter (fun k ↦ u.coeff k ∉ frobTower F K L N)
  have hmem_S : ∀ k, u.coeff k ∉ frobTower F K L N → k ∈ S := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp fun hgt ↦
      hk (by rw [coeff_eq_zero_of_natDegree_lt hgt]; exact zero_mem _))), hk⟩
  let m := S.max' ⟨i₀, hmem_S i₀ hi₀⟩
  have hm_not : u.coeff m ∉ frobTower F K L N := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hm_max : ∀ k, m < k → u.coeff k ∈ frobTower F K L N := fun k hk ↦
    not_not.mp fun hnk ↦ absurd (Finset.le_max' S k (hmem_S k hnk)) (by omega)
  have hleft_mem : (ψ₁L.atT * u).coeff (m + ψ₂.rank) ∈ frobTower F K L N := by
    rw [coeff_mul_eq_sum]
    refine sum_mem fun a _ ↦ mul_mem (frobTower_baseChange_atT ψ₁ L h₁ N a) ?_
    rcases a with _ | a
    · have := rank_pos ψ₂; rw [frobPow_zero, Nat.sub_zero]; exact hm_max _ (by omega)
    · exact frobTower_shift (by omega : N + 1 + a = N + (a + 1)) (hN _)
  have hright_mem : (u * ψ₂L.atT).coeff (m + ψ₂.rank) ∈ frobTower F K L N := by
    rw [show u * ψ₂L.atT = baseChangeAlgHom F K (Algebra.algHom F K L) δ + ψ₁L.atT * u by
        rw [hu]; abel, coeff_add]
    exact add_mem (frobTower_of_mem ⟨δ.coeff (m + ψ₂.rank), by simp; rfl⟩ N) hleft_mem
  rw [coeff_mul_eq_sum, ← Finset.add_sum_erase _ _
    (Finset.mem_range.mpr (by omega : m < m + ψ₂.rank + 1))] at hright_mem
  have herase_mem : (∑ a ∈ (Finset.range (m + ψ₂.rank + 1)).erase m,
      u.coeff a * frobPow F L a (ψ₂L.atT.coeff (m + ψ₂.rank - a))) ∈ frobTower F K L N :=
    sum_mem fun a ha ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp ha).1 with _ | hgt
      · have hψ2deg : ψ₂L.atT.natDegree < m + ψ₂.rank - a := by
          rw [DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom, ← DrinfeldModule.rank_def]
          omega
        rw [coeff_eq_zero_of_natDegree_lt hψ2deg, map_zero, mul_zero]; exact zero_mem _
      · exact mul_mem (hm_max a hgt) (frobTower_shift rfl (frobTower_baseChange_atT ψ₂ L h₂ N _))
  have hlead2 : frobPow F L m (ψ₂L.atT.coeff ψ₂.rank) =
      algebraMap K L (frobPow F K m ψ₂.leadCoeff) := by
    simp only [ψ₂L, DrinfeldModule.baseChange_atT, coeff_baseChangeAlgHom,
      DrinfeldModule.leadCoeff_def, DrinfeldModule.rank_def, frobPow_apply, map_pow]
    rw [← leadingCoeff_def]; rfl
  have hterm := sub_mem hright_mem herase_mem
  simp only [add_sub_cancel_right, show m + ψ₂.rank - m = ψ₂.rank by omega] at hterm
  have hne0 : algebraMap K L (frobPow F K m ψ₂.leadCoeff) ≠ 0 := (map_ne_zero _).mpr
    (frobPow_apply F K m ψ₂.leadCoeff ▸ pow_ne_zero _ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂))
  have hmul := mul_mem hterm
    (inv_mem (frobTower_of_mem ⟨frobPow F K m ψ₂.leadCoeff, hlead2.symm⟩ N))
  exact hm_not (by simpa [mul_assoc, hlead2, mul_inv_cancel₀ hne0] using hmul)

/-- Frobenius descent for inner biderivations (`DDC.tex:960-990`). -/
theorem inDerIn_baseChange_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (hr : ψ₂.rank < ψ₁.rank)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree)
    (h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree)
    (δ : FrobeniusSkewPoly F K) :
    InDerIn (ψ₁.baseChange (Algebra.algHom F K L) h₁)
      (ψ₂.baseChange (Algebra.algHom F K L) h₂)
      (baseChangeAlgHom F K (Algebra.algHom F K L) δ) ↔
      InDerIn ψ₁ ψ₂ δ := by
  rw [inDerIn_iff, inDerIn_iff]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨N, hN⟩ := exists_inFrobTower_of_bideriv hr L h₁ h₂ u 0 fun i ↦ by
      rw [← hu]; exact frobTower_of_mem ⟨δ.coeff i, by simp; rfl⟩ 0
    have hrange : ∀ i, ∃ c : K, algebraMap K L c = u.coeff i := fun i ↦ by
      simpa [frobTower] using Nat.rec (motive := fun n ↦
        (∀ j, u.coeff j ∈ frobTower F K L n) → ∀ j, u.coeff j ∈ frobTower F K L 0)
        id (fun _ ih hsn ↦ ih (descent_step_inFrobTower L h₁ h₂ hu hsn)) N hN i
    let uK : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.range (u.natDegree + 1), monomial i (Classical.choose (hrange i))
    have huK : baseChangeAlgHom F K (Algebra.algHom F K L) uK = u :=
      TauCeti.OreExtension.ext fun n ↦ by
        simp only [uK, coeff_baseChangeAlgHom, finsetSum_coeff, coeff_monomial, map_sum,
          apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs with hn
        · exact Classical.choose_spec (hrange n)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨uK, TauCeti.OreExtension.ext fun n ↦ (RingHom.injective (algebraMap K L)) ?_⟩
    have hcoeff := congrArg (fun p : FrobeniusSkewPoly F L ↦ p.coeff n) hu
    rw [← huK, DrinfeldModule.baseChange_atT _ ψ₂ h₂, DrinfeldModule.baseChange_atT _ ψ₁ h₁,
      ← map_mul, ← map_mul, ← map_sub, coeff_baseChangeAlgHom, coeff_baseChangeAlgHom] at hcoeff
    exact hcoeff
  · rintro ⟨u, rfl⟩; exact ⟨baseChangeAlgHom F K (Algebra.algHom F K L) u, by simp⟩

private lemma exists_reduced_aux : ∀ d : ℕ, ∀ (K : Type v) [Field K] [Algebra F K] {θ : K}
    (ψ₁ ψ₂ : DrinfeldModule F K θ), ψ₂.rank < ψ₁.rank → ∀ (δ : FrobeniusSkewPoly F K),
    δ.natDegree = d → ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : IsScalarTower F K L) (_ : FiniteDimensional K L) (δred : FrobeniusSkewPoly F L),
      (diffConstAlgHom F K δ = 0 → diffConstAlgHom F L δred = 0) ∧ δred.natDegree < ψ₁.rank ∧
      InDerIn (ψ₁.baseChange (Algebra.algHom F K L) (baseChange_pos ψ₁ _))
        (ψ₂.baseChange (Algebra.algHom F K L) (baseChange_pos ψ₂ _))
        (baseChangeAlgHom F K (Algebra.algHom F K L) δ - δred) := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro K _ _ θ ψ₁ ψ₂ hr δ hdeg
    by_cases hlt : δ.natDegree < ψ₁.rank
    · exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, δ, id,
        hlt, (inDerIn_iff _ _ _).mpr ⟨0, by rw [show Algebra.algHom F K K = AlgHom.id F K from
          AlgHom.ext fun _ ↦ rfl, baseChangeAlgHom_id]; simp⟩⟩
    · have hle : ψ₁.rank ≤ δ.natDegree := Nat.le_of_not_lt hlt
      have hδ0 : δ ≠ 0 := fun h0 ↦ by have := rank_pos ψ₁; rw [h0, natDegree_zero] at hle; omega
      let P : Polynomial K := Polynomial.X ^ (Nat.card F ^ ψ₁.rank) -
        Polynomial.C (-(δ.leadingCoeff / ψ₁.leadCoeff))
      let K₁ := P.SplittingField
      obtain ⟨μ, _, hμroot⟩ := split_X_pow_sub_C (Nat.one_le_pow _ _ Finite.card_pos)
        (neg_ne_zero.mpr (div_ne_zero (leadingCoeff_eq_zero.not.mpr hδ0)
          (DrinfeldModule.leadCoeff_ne_zero F K ψ₁))) K₁ (Polynomial.SplittingField.splits P)
      let f₁ := Algebra.algHom F K K₁
      let ψ₁' := ψ₁.baseChange f₁ (baseChange_pos ψ₁ f₁)
      let ψ₂' := ψ₂.baseChange f₁ (baseChange_pos ψ₂ f₁)
      let δ' := baseChangeAlgHom F K f₁ δ
      have hrk₁ := baseChange_rank ψ₁ f₁ (baseChange_pos ψ₁ f₁)
      have hrk₂ := baseChange_rank ψ₂ f₁ (baseChange_pos ψ₂ f₁)
      have hr' : ψ₂'.rank < ψ₁'.rank := by rw [hrk₁, hrk₂]; exact hr
      have hμ_eq : frobPow F K₁ ψ₁'.rank μ = -(δ'.leadingCoeff / ψ₁'.leadCoeff) := by
        rw [hrk₁, frobPow_apply, hμroot, baseChange_leadCoeff]
        simp only [δ', leadingCoeff_def, natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom,
          map_neg, map_div₀]; rfl
      let term : FrobeniusSkewPoly F K₁ := C μ * X ^ (δ'.natDegree - ψ₁'.rank)
      let G : FrobeniusSkewPoly F K₁ := term * ψ₂'.atT - ψ₁'.atT * term
      have hstep_lt : (δ' - G).natDegree < d := by
        simpa [δ', G, term, natDegree_baseChangeAlgHom, hdeg] using natDegree_sub_step_lt hr'
          (by dsimp [δ']; rw [natDegree_baseChangeAlgHom, hrk₁]; exact hle) hμ_eq
      obtain ⟨L, _, _, _, _, _, δred, hdiff₁, _, hder₁⟩ := ih _ hstep_lt K₁ ψ₁' ψ₂' hr' (δ' - G) rfl
      let : Algebra K L := RingHom.toAlgebra ((algebraMap K₁ L).comp (algebraMap K K₁))
      have : IsScalarTower K K₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply F K₁ L, IsScalarTower.algebraMap_apply F K K₁]; rfl
      have : FiniteDimensional K L := Module.Finite.trans K₁ L
      refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        δred, fun hdiff ↦ hdiff₁ (by simp [δ', diffConstAlgHom_baseChange, hdiff,
          show diffConstAlgHom F K₁ G = 0 by
            simp only [G, map_sub, map_mul, ψ₂'.diffConst_eq, ψ₁'.diffConst_eq]; ring]),
        by rwa [← hrk₁], (inDerIn_iff _ _ _).mpr ?_⟩
      have hcomp : (Algebra.algHom F K₁ L).comp f₁ = Algebra.algHom F K L := AlgHom.ext fun _ ↦ rfl
      obtain ⟨u₁, hu₁⟩ := (inDerIn_iff _ _ _).mp hder₁
      refine ⟨baseChangeAlgHom F K₁ (Algebra.algHom F K₁ L) term + u₁, ?_⟩
      rw [show baseChangeAlgHom F K (Algebra.algHom F K L) δ - δred =
          baseChangeAlgHom F K₁ (Algebra.algHom F K₁ L) G +
            (baseChangeAlgHom F K₁ (Algebra.algHom F K₁ L) (δ' - G) - δred) by
          simp only [map_sub, δ', baseChangeAlgHom_comp, hcomp]; abel, hu₁]
      simp only [G, map_sub, map_mul, DrinfeldModule.baseChange_atT, ψ₁', ψ₂',
        baseChangeAlgHom_comp, hcomp, add_mul, mul_add, add_sub_add_comm]

/-- Existence of a reduced form over a finite field extension (`DDC.tex:960-990`). -/
theorem exists_reduced_over_finite_ext {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr : ψ₂.rank < ψ₁.rank) (δ : FrobeniusSkewPoly F K) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L)
      (_ : FiniteDimensional K L) (δred : FrobeniusSkewPoly F L),
      (diffConstAlgHom F K δ = 0 → diffConstAlgHom F L δred = 0) ∧
      δred.natDegree < ψ₁.rank ∧
      have h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree := by
        rw [natDegree_baseChangeAlgHom]; exact ψ₁.pos_rank
      have h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree := by
        rw [natDegree_baseChangeAlgHom]; exact ψ₂.pos_rank
      InDerIn (ψ₁.baseChange (Algebra.algHom F K L) h₁)
        (ψ₂.baseChange (Algebra.algHom F K L) h₂)
        (baseChangeAlgHom F K (Algebra.algHom F K L) δ - δred) :=
  exists_reduced_aux δ.natDegree K ψ₁ ψ₂ hr δ rfl

private lemma isALD_diagConj_mp {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {δ : FrobeniusSkewPoly F K} {ξ μ : K} (hξ : ξ ≠ 0) (hμ : μ ≠ 0)
    (h : IsALD F K ψ₁ ψ₂ δ) :
    IsALD F K (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ) (C μ * δ * C (ξ⁻¹)) := by
  rw [isALD_iff] at h ⊢; obtain ⟨L, _, _, _, _, _, δred, hder, hlt, hle⟩ := h
  let f := Algebra.algHom F K L
  have hμL : f μ ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hμ
  have hξL : f ξ ≠ 0 := (map_ne_zero_iff f.toRingHom f.toRingHom.injective).mpr hξ
  have hdeg : (C (f μ) * δred * C ((f ξ)⁻¹)).natDegree = δred.natDegree := by
    rw [natDegree_C_mul_right (inv_ne_zero hξL), natDegree_C_mul_left hμL]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    C (f μ) * δred * C ((f ξ)⁻¹), ?_,
    by simpa only [hdeg, diagConjDrinfeld_rank] using hlt,
    by simpa only [hdeg, diagConjDrinfeld_rank] using hle⟩
  rw [inDerIn_iff] at hder ⊢; obtain ⟨u, hu⟩ := hder
  refine ⟨C (f μ) * u * C ((f ξ)⁻¹), ?_⟩
  simp only [map_mul, baseChangeAlgHom_C, map_inv₀, DrinfeldModule.baseChange_atT,
    diagConjDrinfeld_atT]
  rw [show C (f μ) * baseChangeAlgHom F K f δ * C (f ξ)⁻¹ - C (f μ) * δred * C (f ξ)⁻¹ =
      C (f μ) * (baseChangeAlgHom F K f δ - δred) * C (f ξ)⁻¹ by simp only [mul_sub, sub_mul],
    show baseChangeAlgHom F K f δ - δred = u * baseChangeAlgHom F K f ψ₂.atT -
      baseChangeAlgHom F K f ψ₁.atT * u by simpa only [DrinfeldModule.baseChange_atT] using hu]
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc (C (f ξ)⁻¹) (C (f ξ)), ← C_mul, inv_mul_cancel₀ hξL, C_one, one_mul,
    ← mul_assoc (C (f μ)⁻¹) (C (f μ)), ← C_mul, inv_mul_cancel₀ hμL, C_one, one_mul]

private lemma C_inv_mul_C_mul_C_inv {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (p : FrobeniusSkewPoly F K) : C c₁⁻¹ * (C c₁ * p * C c₂⁻¹) * C (c₂⁻¹)⁻¹ = p := by
  rw [← mul_assoc (C c₁⁻¹), ← mul_assoc (C c₁⁻¹), ← C_mul, inv_mul_cancel₀ hc₁, C_one,
    one_mul, inv_inv, mul_assoc p, ← C_mul, inv_mul_cancel₀ hc₂, C_one, mul_one]

private lemma drinfeldModule_ext {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (h : ψ₁.atT = ψ₂.atT) : ψ₁ = ψ₂ := by cases ψ₁; cases ψ₂; cases h; rfl

/-- Invariance of `IsALD` under diagonal conjugation (`DDC.tex:779-807, 1010-1020`). -/
theorem isALD_diagConj_iff {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FrobeniusSkewPoly F K)
    {ξ μ : K} (hξ : ξ ≠ 0) (hμ : μ ≠ 0) :
    IsALD F K (diagConjDrinfeld ψ₁ μ hμ) (diagConjDrinfeld ψ₂ ξ hξ) (C μ * δ * C (ξ⁻¹)) ↔
      IsALD F K ψ₁ ψ₂ δ := by
  refine ⟨fun h ↦ ?_, isALD_diagConj_mp hξ hμ⟩
  have h' := isALD_diagConj_mp (inv_ne_zero hξ) (inv_ne_zero hμ) h
  have hinv : ∀ (ψ : DrinfeldModule F K θ) {c : K} (hc : c ≠ 0),
      diagConjDrinfeld (diagConjDrinfeld ψ c hc) c⁻¹ (inv_ne_zero hc) = ψ := fun ψ {c} hc ↦
    drinfeldModule_ext (by
      rw [diagConjDrinfeld_atT, diagConjDrinfeld_atT]; exact C_inv_mul_C_mul_C_inv (F := F) hc hc _)
  rwa [hinv ψ₁ hμ, hinv ψ₂ hξ, C_inv_mul_C_mul_C_inv (F := F) hμ hξ] at h'

/-- Invariance of `IsALD` across finite field extensions `E / K` (`DDC.tex:1010-1020`). -/
theorem isALD_baseChange_of_finite {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (E : Type v) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [FiniteDimensional K E]
    (h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K E) ψ₁.atT).natDegree)
    (h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K E) ψ₂.atT).natDegree)
    (δ : FrobeniusSkewPoly F K) :
    IsALD F E (ψ₁.baseChange (Algebra.algHom F K E) h₁)
      (ψ₂.baseChange (Algebra.algHom F K E) h₂)
      (baseChangeAlgHom F K (Algebra.algHom F K E) δ) ↔
      IsALD F K ψ₁ ψ₂ δ := by
  have hrk₁ := baseChange_rank ψ₁ (Algebra.algHom F K E) h₁
  have hrk₂ := baseChange_rank ψ₂ (Algebra.algHom F K E) h₂
  rw [isALD_iff, isALD_iff]
  constructor
  · rintro ⟨L, _, _, _, _, _, δred, hder, hlt, hle⟩
    let : Algebra K L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap K E))
    have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply F E L, IsScalarTower.algebraMap_apply F K E]; rfl
    have : FiniteDimensional K L := Module.Finite.trans E L
    obtain ⟨u, hu⟩ := (inDerIn_iff _ _ _).mp hder
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      δred, (inDerIn_iff _ _ _).mpr ⟨u, ?_⟩, by rwa [hrk₁, hrk₂] at hlt, by rwa [hrk₂] at hle⟩
    simpa only [DrinfeldModule.baseChange_atT, baseChangeAlgHom_comp,
      show (Algebra.algHom F E L).comp (Algebra.algHom F K E) = Algebra.algHom F K L from
        AlgHom.ext fun _ ↦ rfl] using hu
  · rintro ⟨L, _, _, _, _, _, δred, hder, hlt, hle⟩
    have : Nontrivial (TensorProduct K E L) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K E L
        (RingHom.injective _) (RingHom.injective _)
    obtain ⟨𝔪, hmax, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (TensorProduct K E L)) bot_ne_top
    let M := (TensorProduct K E L) ⧸ 𝔪; let : Field M := @Ideal.Quotient.field _ _ 𝔪 hmax
    have : FiniteDimensional E M := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ E 𝔪).toLinearMap (Ideal.Quotient.mkₐ_surjective E 𝔪)
    let g : L →ₐ[F] M :=
      ((Ideal.Quotient.mkₐ K 𝔪).comp Algebra.TensorProduct.includeRight).restrictScalars F
    have hcomm : g.comp (Algebra.algHom F K L) =
        (Algebra.algHom F E M).comp (Algebra.algHom F K E) := AlgHom.ext fun x ↦ by
      change ((Ideal.Quotient.mkₐ K 𝔪).comp Algebra.TensorProduct.includeRight)
        (algebraMap K L x) = algebraMap E M (algebraMap K E x)
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K E M]
    obtain ⟨u, hu⟩ := (inDerIn_iff _ _ _).mp hder
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      baseChangeAlgHom F L g δred, (inDerIn_iff _ _ _).mpr ⟨baseChangeAlgHom F L g u, ?_⟩,
      by rw [natDegree_baseChangeAlgHom, hrk₁, hrk₂]; exact hlt,
      by rw [natDegree_baseChangeAlgHom, hrk₂]; exact hle⟩
    simpa only [map_sub, map_mul, DrinfeldModule.baseChange_atT, baseChangeAlgHom_comp,
      hcomm] using congrArg (baseChangeAlgHom F L g) hu

end FrobeniusDescentAndReduced

end Papers.arxiv_2606_14399

end
