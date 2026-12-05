module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.PauliAlgebra

import Mathlib.Analysis.Matrix.Order

/-!
# Multi-Site Kronecker Embeddings and Sitewise Pauli Operators

This module develops multi-site local operator embeddings `siteOpMatrix`, `n`-site Kronecker
tensor products `kronSiteMatrix`, and sitewise Pauli operators `pauliXSite`, `pauliYSite`, and
`pauliZSite` on `Fin n → Bool`, together with product factorization, positivity preservation,
matrix exponentials, `QubitSpace` `mulVec` bridges, and sitewise commutation and anticommutation
laws, supporting Mathieu Gaudreault, *Approximate thermodynamics of the two-dimensional Ising model
in an external magnetic field* (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

- `Papers.arxiv_2607_16735.siteOpMatrix`, `Papers.arxiv_2607_16735.kronSiteMatrix`,
  `Papers.arxiv_2607_16735.pauliXSite`, `Papers.arxiv_2607_16735.pauliYSite`,
  `Papers.arxiv_2607_16735.pauliZSite`, `Papers.arxiv_2607_16735.siteOpAlgHom`: local
  site-`k` embeddings and `n`-fold Kronecker tensor products on `Fin n → Bool`.
- `Papers.arxiv_2607_16735.prod_siteOpMatrix_eq_kronSiteMatrix`,
  `Papers.arxiv_2607_16735.noncommProd_siteOpMatrix_eq_kronSiteMatrix`,
  `Papers.arxiv_2607_16735.partial_prod_siteOpMatrix`: factorization of ordered and unordered
  local operator products into `kronSiteMatrix`.
- `Papers.arxiv_2607_16735.kronSiteMatrix_posSemidef`,
  `Papers.arxiv_2607_16735.kronSiteMatrix_posDef`,
  `Papers.arxiv_2607_16735.siteOpMatrix_exp`: positivity transfer and matrix exponential
  compatibility.
- `Papers.arxiv_2607_16735.siteOpMatrix_mulVec_apply`,
  `Papers.arxiv_2607_16735.pauliXSite_mulVec_ofLp`,
  `Papers.arxiv_2607_16735.pauliYSite_mulVec_ofLp`,
  `Papers.arxiv_2607_16735.pauliZSite_mulVec_ofLp`: exact action bridges to `pauliXOp`,
  `pauliYOp`, and `pauliZOp` on `QubitSpace n`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section III.A (`lines 155–236`):
  - Multi-site Pauli operators (`lines 156–162`) and `\label{eq:V1_product}` (`lines 170–172`):
    `siteOpMatrix`, `kronSiteMatrix`, `pauliXSite`, `pauliYSite`, `pauliZSite`,
    `pauliXSite_mulVec_ofLp`, `pauliYSite_mulVec_ofLp`, `pauliZSite_mulVec_ofLp`,
    `prod_siteOpMatrix_eq_kronSiteMatrix`, `kronSiteMatrix_mul`, `kronSiteMatrix_posDef`,
    `siteOpMatrix_exp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open QuantumInformation Matrix Complex
open scoped Matrix BigOperators Kronecker ComplexConjugate ComplexOrder

section MultiSiteKronecker

variable {n : ℕ}

/-- Multi-site embedding of a `2 × 2` matrix `A : Matrix Bool Bool ℂ` acting on site `k : Fin n` and
as the identity on all other sites `j ≠ k`. -/
def siteOpMatrix (A : Matrix Bool Bool ℂ) (k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun σ τ ↦ if ∀ j ≠ k, σ j = τ j then A (σ k) (τ k) else 0

/-- Definitional formula for `siteOpMatrix`. -/
lemma siteOpMatrix_def (A : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix A k = Matrix.of fun σ τ ↦ if ∀ j ≠ k, σ j = τ j then A (σ k) (τ k) else 0 := rfl

@[simp, grind =]
lemma siteOpMatrix_apply (A : Matrix Bool Bool ℂ) (k : Fin n) (σ τ : Fin n → Bool) :
    siteOpMatrix A k σ τ = if ∀ j ≠ k, σ j = τ j then A (σ k) (τ k) else 0 := rfl

/-- `n`-site Kronecker tensor product `⨂_{k=0}^{n-1} M_k` on the bitstring basis `Fin n → Bool`. -/
def kronSiteMatrix (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun σ τ ↦ ∏ k : Fin n, M k (σ k) (τ k)

/-- Definitional formula for `kronSiteMatrix`. -/
lemma kronSiteMatrix_def (M : Fin n → Matrix Bool Bool ℂ) :
    kronSiteMatrix M = Matrix.of fun σ τ ↦ ∏ k : Fin n, M k (σ k) (τ k) := rfl

@[simp, grind =]
lemma kronSiteMatrix_apply (M : Fin n → Matrix Bool Bool ℂ) (σ τ : Fin n → Bool) :
    kronSiteMatrix M σ τ = ∏ k : Fin n, M k (σ k) (τ k) := rfl

/-- Multi-site Pauli-`X_k` matrix on `(Fin n → Bool)`. -/
def pauliXSite (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := siteOpMatrix pauliBoolX k

/-- Multi-site Pauli-`Y_k` matrix on `(Fin n → Bool)`. -/
noncomputable def pauliYSite (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOpMatrix pauliBoolY k

/-- Multi-site Pauli-`Z_k` matrix on `(Fin n → Bool)`. -/
noncomputable def pauliZSite (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOpMatrix pauliBoolZ k

lemma pauliXSite_def (k : Fin n) : pauliXSite k = siteOpMatrix pauliBoolX k := rfl
lemma pauliYSite_def (k : Fin n) : pauliYSite k = siteOpMatrix pauliBoolY k := rfl
lemma pauliZSite_def (k : Fin n) : pauliZSite k = siteOpMatrix pauliBoolZ k := rfl

/-- The `n`-fold sitewise Kronecker product of identity matrices is the identity matrix. -/
@[simp] lemma kronSiteMatrix_one :
    kronSiteMatrix (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext σ τ
  simp only [kronSiteMatrix_apply, Matrix.one_apply, Finset.prod_boole]
  by_cases h : σ = τ
  · subst h; simp
  · have hnot : ¬ ∀ k ∈ Finset.univ, σ k = τ k := fun hall ↦ h (funext fun k ↦ hall k (by simp))
    rw [ite_eq_right hnot, ite_eq_right h]

/-- Multiplicativity of `kronSiteMatrix`: `(⨂_k M_k) * (⨂_k N_k) = ⨂_k (M_k * N_k)`. -/
lemma kronSiteMatrix_mul (M N : Fin n → Matrix Bool Bool ℂ) :
    kronSiteMatrix M * kronSiteMatrix N = kronSiteMatrix (fun k ↦ M k * N k) := by
  ext σ τ
  simp only [Matrix.mul_apply, kronSiteMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun k b ↦ M k (σ k) b * N k b (τ k)).symm

/-- Conjugate transpose distributes sitewise across `kronSiteMatrix`. -/
@[simp] lemma kronSiteMatrix_conjTranspose (M : Fin n → Matrix Bool Bool ℂ) :
    (kronSiteMatrix M)ᴴ = kronSiteMatrix (fun k ↦ (M k)ᴴ) := by
  ext σ τ; simp [Matrix.conjTranspose_apply, star_prod]

/-- If every single-site factor `M k` is Hermitian, then `kronSiteMatrix M` is Hermitian. -/
lemma kronSiteMatrix_isHermitian {M : Fin n → Matrix Bool Bool ℂ}
    (hM : ∀ k, (M k).IsHermitian) : (kronSiteMatrix M).IsHermitian := by
  rw [Matrix.IsHermitian, kronSiteMatrix_conjTranspose]
  exact congrArg kronSiteMatrix (funext fun k ↦ hM k)

/-- The trace of `kronSiteMatrix M` equals the product of the traces of its single-site factors. -/
@[simp] lemma kronSiteMatrix_trace (M : Fin n → Matrix Bool Bool ℂ) :
    (kronSiteMatrix M).trace = ∏ k : Fin n, (M k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kronSiteMatrix_apply]
  exact (Fintype.prod_sum fun k b ↦ M k b b).symm

private lemma prod_erase_update (M : Fin n → Matrix Bool Bool ℂ) (k : Fin n)
    (A : Matrix Bool Bool ℂ) (σ τ : Fin n → Bool) :
    (∏ j ∈ Finset.univ.erase k, Function.update M k A j (σ j) (τ j)) =
      ∏ j ∈ Finset.univ.erase k, M j (σ j) (τ j) :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Inserting the `0` matrix at any site `k` makes `kronSiteMatrix` vanish. -/
@[simp] lemma kronSiteMatrix_update_zero (M : Fin n → Matrix Bool Bool ℂ) (k : Fin n) :
    kronSiteMatrix (Function.update M k 0) = 0 := by
  ext σ τ; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Single-site additivity of `kronSiteMatrix` at coordinate `k`. -/
lemma kronSiteMatrix_update_add (M : Fin n → Matrix Bool Bool ℂ) (k : Fin n)
    (A B : Matrix Bool Bool ℂ) :
    kronSiteMatrix (Function.update M k (A + B)) =
      kronSiteMatrix (Function.update M k A) + kronSiteMatrix (Function.update M k B) := by
  ext σ τ
  simp only [kronSiteMatrix_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    prod_erase_update, prod_erase_update, prod_erase_update]
  simp only [Function.update_self, Matrix.add_apply, add_mul]

/-- Single-site scalar linearity of `kronSiteMatrix` at coordinate `k`. -/
lemma kronSiteMatrix_update_smul (M : Fin n → Matrix Bool Bool ℂ) (k : Fin n) (c : ℂ)
    (A : Matrix Bool Bool ℂ) :
    kronSiteMatrix (Function.update M k (c • A)) =
      c • kronSiteMatrix (Function.update M k A) := by
  ext σ τ
  simp only [kronSiteMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    prod_erase_update, prod_erase_update]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Absorbing a scalar `c` into coordinate `k` of `kronSiteMatrix`. -/
lemma smul_kronSiteMatrix (c : ℂ) (M : Fin n → Matrix Bool Bool ℂ) (k : Fin n) :
    c • kronSiteMatrix M = kronSiteMatrix (Function.update M k (c • M k)) := by
  conv_lhs => rw [← Function.update_eq_self k M]
  exact (kronSiteMatrix_update_smul M k c (M k)).symm

/-- Representation of `siteOpMatrix A k` as `kronSiteMatrix` with `A` at site `k` and `1` at all
other sites. -/
lemma siteOpMatrix_eq_kronSiteMatrix_update (A : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix A k =
      kronSiteMatrix (Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) k A) := by
  ext σ τ
  simp only [siteOpMatrix_apply, kronSiteMatrix_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), prod_erase_update,
    Function.update_self]
  simp only [Matrix.one_apply, Finset.prod_boole]
  by_cases h : ∀ j ≠ k, σ j = τ j
  · have he : ∀ j ∈ Finset.univ.erase k, σ j = τ j :=
      fun j hj ↦ h j (Finset.ne_of_mem_erase hj)
    rw [ite_eq_left h, ite_eq_left he, mul_one]
  · have he : ¬ ∀ j ∈ Finset.univ.erase k, σ j = τ j :=
      fun hall ↦ h fun j hj ↦ hall j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rw [ite_eq_right h, ite_eq_right he, mul_zero]

/-- Embedding the `2 × 2` identity matrix at any site `k` yields the `2^n × 2^n` identity matrix. -/
@[simp] lemma siteOpMatrix_one (k : Fin n) : siteOpMatrix (1 : Matrix Bool Bool ℂ) k = 1 := by
  rw [siteOpMatrix_eq_kronSiteMatrix_update, Function.update_eq_self, kronSiteMatrix_one]

/-- Embedding `pauliBoolI` at any site `k` yields the `2^n × 2^n` identity matrix. -/
@[simp] lemma siteOpMatrix_pauliBoolI (k : Fin n) : siteOpMatrix pauliBoolI k = 1 := by
  rw [pauliBoolI_def, siteOpMatrix_one]

/-- Embedding the zero matrix at site `k` yields `0`. -/
@[simp] lemma siteOpMatrix_zero (k : Fin n) : siteOpMatrix (0 : Matrix Bool Bool ℂ) k = 0 := by
  rw [siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_update_zero]

/-- Multiplicativity of `siteOpMatrix` at the same site `k`. -/
lemma siteOpMatrix_mul (A B : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix A k * siteOpMatrix B k = siteOpMatrix (A * B) k := by
  rw [siteOpMatrix_eq_kronSiteMatrix_update A k, siteOpMatrix_eq_kronSiteMatrix_update B k,
    kronSiteMatrix_mul, siteOpMatrix_eq_kronSiteMatrix_update]
  refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- Additivity of `siteOpMatrix` at site `k`. -/
lemma siteOpMatrix_add (A B : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix (A + B) k = siteOpMatrix A k + siteOpMatrix B k := by
  rw [siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_update_add,
    ← siteOpMatrix_eq_kronSiteMatrix_update, ← siteOpMatrix_eq_kronSiteMatrix_update]

/-- Scalar multiplication compatibility of `siteOpMatrix` at site `k`. -/
lemma siteOpMatrix_smul (c : ℂ) (A : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix (c • A) k = c • siteOpMatrix A k := by
  rw [siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_update_smul,
    ← siteOpMatrix_eq_kronSiteMatrix_update]

/-- Negation compatibility of `siteOpMatrix` at site `k`. -/
@[simp] lemma siteOpMatrix_neg (A : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix (-A) k = -siteOpMatrix A k := by simpa using siteOpMatrix_smul (-1) A k

/-- Subtraction compatibility of `siteOpMatrix` at site `k`. -/
lemma siteOpMatrix_sub (A B : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix (A - B) k = siteOpMatrix A k - siteOpMatrix B k := by
  rw [sub_eq_add_neg, siteOpMatrix_add, siteOpMatrix_neg, ← sub_eq_add_neg]

/-- `siteOpMatrix · k` bundled as a unital `ℂ`-algebra homomorphism. -/
def siteOpAlgHom (n : ℕ) (k : Fin n) :
    Matrix Bool Bool ℂ →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun A := siteOpMatrix A k
  map_one' := siteOpMatrix_one k
  map_mul' A B := (siteOpMatrix_mul A B k).symm
  map_zero' := siteOpMatrix_zero k
  map_add' A B := siteOpMatrix_add A B k
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, siteOpMatrix_smul,
      siteOpMatrix_one]

@[simp, grind =]
lemma siteOpAlgHom_apply (n : ℕ) (k : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOpAlgHom n k A = siteOpMatrix A k := rfl

/-- Multi-site embedding commutes with the matrix exponential:
`siteOpMatrix (exp B) k = exp (siteOpMatrix B k)`. -/
lemma siteOpMatrix_exp (B : Matrix Bool Bool ℂ) (k : Fin n) :
    siteOpMatrix (NormedSpace.exp B) k = NormedSpace.exp (siteOpMatrix B k) := by
  let φ := siteOpAlgHom n k
  have hcont : Continuous φ := by
    refine continuous_matrix fun σ τ ↦ ?_
    simp_rw [φ, siteOpAlgHom_apply, siteOpMatrix_apply]
    by_cases h : ∀ j ≠ k, σ j = τ j
    · simp_rw [ite_eq_left h]
      exact (continuous_apply (τ k)).comp (continuous_apply (σ k))
    · simp_rw [ite_eq_right h]
      exact continuous_const
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp φ hcont B

/-- Local operators supported on distinct sites `k ≠ l` commute. -/
lemma siteOpMatrix_commute_of_ne (A B : Matrix Bool Bool ℂ) {k l : Fin n} (hkl : k ≠ l) :
    Commute (siteOpMatrix A k) (siteOpMatrix B l) := by
  rw [Commute, SemiconjBy, siteOpMatrix_eq_kronSiteMatrix_update A k,
    siteOpMatrix_eq_kronSiteMatrix_update B l, kronSiteMatrix_mul, kronSiteMatrix_mul]
  refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; simp [hkl]
  · by_cases hjl : j = l
    · subst hjl; simp [hjk]
    · simp [hjk, hjl]

private lemma commute_siteOpMatrix (A : Matrix Bool Bool ℂ) (k l : Fin n) :
    Commute (siteOpMatrix A k) (siteOpMatrix A l) := by
  by_cases hkl : k = l
  · subst hkl; exact Commute.refl _
  · exact siteOpMatrix_commute_of_ne _ _ hkl

/-- Conjugate transpose commutes with `siteOpMatrix`. -/
@[simp] lemma siteOpMatrix_conjTranspose (A : Matrix Bool Bool ℂ) (k : Fin n) :
    (siteOpMatrix A k)ᴴ = siteOpMatrix Aᴴ k := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, siteOpMatrix_apply]
  by_cases h : ∀ j ≠ k, σ j = τ j
  · have h' : ∀ j ≠ k, τ j = σ j := fun j hj ↦ (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j ≠ k, τ j = σ j := fun hall ↦ h fun j hj ↦ (hall j hj).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

/-- If `A` is Hermitian, then `siteOpMatrix A k` is Hermitian. -/
lemma siteOpMatrix_isHermitian {A : Matrix Bool Bool ℂ} (hA : A.IsHermitian) (k : Fin n) :
    (siteOpMatrix A k).IsHermitian := by
  rw [Matrix.IsHermitian, siteOpMatrix_conjTranspose, hA.eq]

/-- Partial ordered product of local site operators over indices `s < m` equals a prefix
Kronecker product. -/
lemma partial_prod_siteOpMatrix (M : Fin n → Matrix Bool Bool ℂ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (List.ofFn fun s : Fin m ↦ siteOpMatrix (M (Fin.castLE hm s)) (Fin.castLE hm s)).prod =
        kronSiteMatrix (fun j : Fin n ↦ if j.val < m then M j else 1)
  | 0, _ => by
    simp only [List.ofFn_zero, List.prod_nil, Nat.not_lt_zero, ↓reduceIte, kronSiteMatrix_one]
  | m + 1, hm => by
    rw [List.ofFn_succ', List.prod_concat]
    have hinit :
        (List.ofFn fun s : Fin m ↦
            siteOpMatrix (M (Fin.castLE hm s.castSucc)) (Fin.castLE hm s.castSucc)) =
          List.ofFn fun s : Fin m ↦
            siteOpMatrix (M (Fin.castLE (Nat.le_of_succ_le hm) s))
              (Fin.castLE (Nat.le_of_succ_le hm) s) :=
      congrArg List.ofFn (funext fun _ ↦ rfl)
    let km : Fin n := Fin.castLE hm (Fin.last m)
    have hkm : km.val = m := Fin.val_last m
    rw [hinit, partial_prod_siteOpMatrix M m (Nat.le_of_succ_le hm),
      siteOpMatrix_eq_kronSiteMatrix_update _ km, kronSiteMatrix_mul]
    refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
    rcases lt_trichotomy j.val m with hlt | heq | hgt
    · have hne : j ≠ km := fun h ↦ by have hv := congrArg Fin.val h; omega
      rw [ite_eq_left hlt, ite_eq_left (by omega : j.val < m + 1), Function.update_of_ne hne,
        mul_one]
    · have hj : j = km := Fin.ext (heq.trans hkm.symm)
      rw [ite_eq_right (by omega : ¬ j.val < m), ite_eq_left (by omega : j.val < m + 1), hj,
        Function.update_self, one_mul]
    · have hne : j ≠ km := fun h ↦ by have hv := congrArg Fin.val h; omega
      rw [ite_eq_right (by omega : ¬ j.val < m), ite_eq_right (by omega : ¬ j.val < m + 1),
        Function.update_of_ne hne, one_mul]

/-- The ordered product of `siteOpMatrix (M k) k` across all sites `k : Fin n` equals the `n`-site
Kronecker tensor product `kronSiteMatrix M`. -/
theorem prod_siteOpMatrix_eq_kronSiteMatrix (M : Fin n → Matrix Bool Bool ℂ) :
    (List.ofFn fun k : Fin n ↦ siteOpMatrix (M k) k).prod = kronSiteMatrix M := by
  simpa [Fin.is_lt] using partial_prod_siteOpMatrix M n le_rfl

/-- `Finset.noncommProd` formulation of `prod_siteOpMatrix_eq_kronSiteMatrix`. -/
theorem noncommProd_siteOpMatrix_eq_kronSiteMatrix (M : Fin n → Matrix Bool Bool ℂ) :
    Finset.univ.noncommProd (fun k : Fin n ↦ siteOpMatrix (M k) k)
      (fun _ _ _ _ hne ↦ siteOpMatrix_commute_of_ne _ _ hne) = kronSiteMatrix M := by
  have huniv : (List.finRange n).toFinset = Finset.univ := List.toFinset_finRange n
  rw [← prod_siteOpMatrix_eq_kronSiteMatrix, List.ofFn_eq_map,
    ← Finset.noncommProd_toFinset (List.finRange n) _
      (fun _ _ _ _ hne ↦ siteOpMatrix_commute_of_ne _ _ hne) (List.nodup_finRange n)]
  exact Finset.noncommProd_congr huniv.symm (fun _ _ ↦ rfl) _

private def finSuccBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun σ := (σ 0, Fin.tail σ)
  invFun p := Fin.cons p.1 p.2
  left_inv σ := Fin.cons_self_tail σ
  right_inv p := by ext <;> simp

private lemma kronSiteMatrix_succ_eq_submatrix_kronecker {m : ℕ}
    (M : Fin (m + 1) → Matrix Bool Bool ℂ) :
    kronSiteMatrix M =
      (M 0 ⊗ₖ kronSiteMatrix (Fin.tail M)).submatrix (finSuccBoolEquiv m) (finSuccBoolEquiv m) := by
  ext σ τ
  simp [kronSiteMatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finSuccBoolEquiv,
    Fin.tail, Fin.prod_univ_succ]

/-- If each single-site `2 × 2` matrix `M k` is positive semidefinite, then `kronSiteMatrix M` is
positive semidefinite. -/
theorem kronSiteMatrix_posSemidef {M : Fin n → Matrix Bool Bool ℂ}
    (hM : ∀ k, (M k).PosSemidef) : (kronSiteMatrix M).PosSemidef := by
  induction n with
  | zero =>
    have hone : kronSiteMatrix M = 1 := by ext σ τ; rw [Subsingleton.elim σ τ]; simp
    exact hone ▸ Matrix.PosSemidef.one
  | succ m ih =>
    rw [kronSiteMatrix_succ_eq_submatrix_kronecker]
    exact ((hM 0).kronecker (ih fun k ↦ hM k.succ)).submatrix _

/-- If each single-site `2 × 2` matrix `M k` is positive definite, then `kronSiteMatrix M` is
positive definite. -/
theorem kronSiteMatrix_posDef {M : Fin n → Matrix Bool Bool ℂ}
    (hM : ∀ k, (M k).PosDef) : (kronSiteMatrix M).PosDef := by
  induction n with
  | zero =>
    have hone : kronSiteMatrix M = 1 := by ext σ τ; rw [Subsingleton.elim σ τ]; simp
    exact hone ▸ Matrix.PosDef.one
  | succ m ih =>
    rw [kronSiteMatrix_succ_eq_submatrix_kronecker]
    exact ((hM 0).kronecker (ih fun k ↦ hM k.succ)).submatrix (finSuccBoolEquiv m).injective

/-- Action of `siteOpMatrix A k` via `mulVec` on any vector `v : (Fin n → Bool) → ℂ`. -/
lemma siteOpMatrix_mulVec_apply (A : Matrix Bool Bool ℂ) (k : Fin n)
    (v : (Fin n → Bool) → ℂ) (σ : Fin n → Bool) :
    (siteOpMatrix A k *ᵥ v) σ =
      A (σ k) false * v (Function.update σ k false) +
        A (σ k) true * v (Function.update σ k true) := by
  simp only [Matrix.mulVec, dotProduct, siteOpMatrix_apply]
  let s : Finset (Fin n → Bool) := {Function.update σ k false, Function.update σ k true}
  have hsub :
      (∑ τ : Fin n → Bool, (if ∀ j ≠ k, σ j = τ j then A (σ k) (τ k) else 0) * v τ) =
        ∑ τ ∈ s, (if ∀ j ≠ k, σ j = τ j then A (σ k) (τ k) else 0) * v τ := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ _ hτs ↦ ?_).symm
    have hnot : ¬ ∀ j ≠ k, σ j = τ j := fun hall ↦ hτs <| by
      have hτeq : τ = Function.update σ k (τ k) := by
        ext j; by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, hall j hjk]
      rw [hτeq]; cases τ k <;> simp [s]
    rw [ite_eq_right hnot, zero_mul]
  have hne : Function.update σ k false ≠ Function.update σ k true := fun h ↦ by
    have hk := congrFun h k; simp at hk
  rw [hsub, Finset.sum_pair hne]
  have hf : ∀ j ≠ k, σ j = Function.update σ k false j := fun j hj ↦ by simp [hj]
  have ht : ∀ j ≠ k, σ j = Function.update σ k true j := fun j hj ↦ by simp [hj]
  rw [ite_eq_left hf, ite_eq_left ht, Function.update_self, Function.update_self]

/-- Exact operator-to-matrix bridge `(pauliXSite k).mulVec ψ.ofLp = (pauliXOp k ψ).ofLp`. -/
theorem pauliXSite_mulVec_ofLp (k : Fin n) (ψ : QubitSpace n) :
    (pauliXSite k).mulVec ψ.ofLp = (pauliXOp k ψ).ofLp := by
  ext σ
  rw [pauliXSite_def, siteOpMatrix_mulVec_apply, pauliXOp_apply, bitFlip_apply]
  cases σ k <;> simp

/-- Exact operator-to-matrix bridge `(pauliYSite k).mulVec ψ.ofLp = (pauliYOp k ψ).ofLp`. -/
theorem pauliYSite_mulVec_ofLp (k : Fin n) (ψ : QubitSpace n) :
    (pauliYSite k).mulVec ψ.ofLp = (pauliYOp k ψ).ofLp := by
  ext σ
  rw [pauliYSite_def, siteOpMatrix_mulVec_apply, pauliYOp_apply, bitFlip_apply]
  cases σ k <;> simp

/-- Exact operator-to-matrix bridge `(pauliZSite k).mulVec ψ.ofLp = (pauliZOp k ψ).ofLp`. -/
theorem pauliZSite_mulVec_ofLp (k : Fin n) (ψ : QubitSpace n) :
    (pauliZSite k).mulVec ψ.ofLp = (pauliZOp k ψ).ofLp := by
  ext σ
  rw [pauliZSite_def, siteOpMatrix_mulVec_apply, pauliZOp_apply]
  cases h : σ k
  · have h0 : Function.update σ k false = σ := h ▸ Function.update_eq_self k σ
    simp [h0]
  · have h1 : Function.update σ k true = σ := h ▸ Function.update_eq_self k σ
    simp [h1]

/-- `pauliXSite k` is Hermitian. -/
lemma pauliXSite_isHermitian (k : Fin n) : (pauliXSite k).IsHermitian :=
  siteOpMatrix_isHermitian pauliBoolX_isHermitian k

/-- `pauliYSite k` is Hermitian. -/
lemma pauliYSite_isHermitian (k : Fin n) : (pauliYSite k).IsHermitian :=
  siteOpMatrix_isHermitian pauliBoolY_isHermitian k

/-- `pauliZSite k` is Hermitian. -/
lemma pauliZSite_isHermitian (k : Fin n) : (pauliZSite k).IsHermitian :=
  siteOpMatrix_isHermitian pauliBoolZ_isHermitian k

@[simp] lemma pauliXSite_conjTranspose (k : Fin n) : (pauliXSite k)ᴴ = pauliXSite k :=
  pauliXSite_isHermitian k
@[simp] lemma pauliYSite_conjTranspose (k : Fin n) : (pauliYSite k)ᴴ = pauliYSite k :=
  pauliYSite_isHermitian k
@[simp] lemma pauliZSite_conjTranspose (k : Fin n) : (pauliZSite k)ᴴ = pauliZSite k :=
  pauliZSite_isHermitian k

/-- Multi-site Pauli-`X_k` is an involution: `X_k * X_k = 1`. -/
@[simp] lemma pauliXSite_mul_self (k : Fin n) : pauliXSite k * pauliXSite k = 1 := by
  rw [pauliXSite_def, siteOpMatrix_mul, pauliBoolX_mul_self, siteOpMatrix_one]

/-- Multi-site Pauli-`Y_k` is an involution: `Y_k * Y_k = 1`. -/
@[simp] lemma pauliYSite_mul_self (k : Fin n) : pauliYSite k * pauliYSite k = 1 := by
  rw [pauliYSite_def, siteOpMatrix_mul, pauliBoolY_mul_self, siteOpMatrix_one]

/-- Multi-site Pauli-`Z_k` is an involution: `Z_k * Z_k = 1`. -/
@[simp] lemma pauliZSite_mul_self (k : Fin n) : pauliZSite k * pauliZSite k = 1 := by
  rw [pauliZSite_def, siteOpMatrix_mul, pauliBoolZ_mul_self, siteOpMatrix_one]

lemma pauliXSite_sq (k : Fin n) : pauliXSite k ^ 2 = 1 := by rw [sq, pauliXSite_mul_self]
lemma pauliYSite_sq (k : Fin n) : pauliYSite k ^ 2 = 1 := by rw [sq, pauliYSite_mul_self]
lemma pauliZSite_sq (k : Fin n) : pauliZSite k ^ 2 = 1 := by rw [sq, pauliZSite_mul_self]

/-- Same-site multi-qubit Pauli product `X_k * Y_k = i • Z_k`. -/
lemma pauliXSite_mul_pauliYSite (k : Fin n) :
    pauliXSite k * pauliYSite k = Complex.I • pauliZSite k := by
  rw [pauliXSite_def, pauliYSite_def, pauliZSite_def, siteOpMatrix_mul,
    pauliBoolX_mul_pauliBoolY, siteOpMatrix_smul]

/-- Same-site multi-qubit Pauli product `Y_k * X_k = (-i) • Z_k`. -/
lemma pauliYSite_mul_pauliXSite (k : Fin n) :
    pauliYSite k * pauliXSite k = (-Complex.I) • pauliZSite k := by
  rw [pauliYSite_def, pauliXSite_def, pauliZSite_def, siteOpMatrix_mul,
    pauliBoolY_mul_pauliBoolX, siteOpMatrix_smul]

/-- Same-site multi-qubit Pauli product `Y_k * Z_k = i • X_k`. -/
lemma pauliYSite_mul_pauliZSite (k : Fin n) :
    pauliYSite k * pauliZSite k = Complex.I • pauliXSite k := by
  rw [pauliYSite_def, pauliZSite_def, pauliXSite_def, siteOpMatrix_mul,
    pauliBoolY_mul_pauliBoolZ, siteOpMatrix_smul]

/-- Same-site multi-qubit Pauli product `Z_k * Y_k = (-i) • X_k`. -/
lemma pauliZSite_mul_pauliYSite (k : Fin n) :
    pauliZSite k * pauliYSite k = (-Complex.I) • pauliXSite k := by
  rw [pauliZSite_def, pauliYSite_def, pauliXSite_def, siteOpMatrix_mul,
    pauliBoolZ_mul_pauliBoolY, siteOpMatrix_smul]

/-- Same-site multi-qubit Pauli product `Z_k * X_k = i • Y_k`. -/
lemma pauliZSite_mul_pauliXSite (k : Fin n) :
    pauliZSite k * pauliXSite k = Complex.I • pauliYSite k := by
  rw [pauliZSite_def, pauliXSite_def, pauliYSite_def, siteOpMatrix_mul,
    pauliBoolZ_mul_pauliBoolX, siteOpMatrix_smul]

/-- Same-site multi-qubit Pauli product `X_k * Z_k = (-i) • Y_k`. -/
lemma pauliXSite_mul_pauliZSite (k : Fin n) :
    pauliXSite k * pauliZSite k = (-Complex.I) • pauliYSite k := by
  rw [pauliXSite_def, pauliZSite_def, pauliYSite_def, siteOpMatrix_mul,
    pauliBoolX_mul_pauliBoolZ, siteOpMatrix_smul]

@[simp] lemma pauliXSite_mul_pauliYSite_add (k : Fin n) :
    pauliXSite k * pauliYSite k + pauliYSite k * pauliXSite k = 0 := by
  rw [pauliXSite_mul_pauliYSite, pauliYSite_mul_pauliXSite, neg_smul, add_neg_cancel]
@[simp] lemma pauliYSite_mul_pauliZSite_add (k : Fin n) :
    pauliYSite k * pauliZSite k + pauliZSite k * pauliYSite k = 0 := by
  rw [pauliYSite_mul_pauliZSite, pauliZSite_mul_pauliYSite, neg_smul, add_neg_cancel]
@[simp] lemma pauliXSite_mul_pauliZSite_add (k : Fin n) :
    pauliXSite k * pauliZSite k + pauliZSite k * pauliXSite k = 0 := by
  rw [pauliXSite_mul_pauliZSite, pauliZSite_mul_pauliXSite, neg_smul, neg_add_cancel]

/-- All `pauliXSite` operators pairwise commute across all sites `k, l : Fin n`. -/
lemma commute_pauliXSite (k l : Fin n) : Commute (pauliXSite k) (pauliXSite l) :=
  commute_siteOpMatrix pauliBoolX k l
/-- All `pauliYSite` operators pairwise commute across all sites `k, l : Fin n`. -/
lemma commute_pauliYSite (k l : Fin n) : Commute (pauliYSite k) (pauliYSite l) :=
  commute_siteOpMatrix pauliBoolY k l
/-- All `pauliZSite` operators pairwise commute across all sites `k, l : Fin n`. -/
lemma commute_pauliZSite (k l : Fin n) : Commute (pauliZSite k) (pauliZSite l) :=
  commute_siteOpMatrix pauliBoolZ k l

/-- On distinct sites `k ≠ l`, `pauliXSite k` and `pauliYSite l` commute. -/
lemma commute_pauliXSite_pauliYSite_of_ne {k l : Fin n} (hkl : k ≠ l) :
    Commute (pauliXSite k) (pauliYSite l) := siteOpMatrix_commute_of_ne _ _ hkl
/-- On distinct sites `k ≠ l`, `pauliXSite k` and `pauliZSite l` commute. -/
lemma commute_pauliXSite_pauliZSite_of_ne {k l : Fin n} (hkl : k ≠ l) :
    Commute (pauliXSite k) (pauliZSite l) := siteOpMatrix_commute_of_ne _ _ hkl
/-- On distinct sites `k ≠ l`, `pauliYSite k` and `pauliZSite l` commute. -/
lemma commute_pauliYSite_pauliZSite_of_ne {k l : Fin n} (hkl : k ≠ l) :
    Commute (pauliYSite k) (pauliZSite l) := siteOpMatrix_commute_of_ne _ _ hkl

/-- Every two-site Ising bond operator `Z_k * Z_l` is an involution. -/
@[simp] lemma pauliZSite_mul_pauliZSite_mul_self (k l : Fin n) :
    (pauliZSite k * pauliZSite l) * (pauliZSite k * pauliZSite l) = 1 := by
  rw [(commute_pauliZSite l k).mul_mul_mul_comm, pauliZSite_mul_self, pauliZSite_mul_self,
    one_mul]

end MultiSiteKronecker

end Papers.arxiv_2607_16735
