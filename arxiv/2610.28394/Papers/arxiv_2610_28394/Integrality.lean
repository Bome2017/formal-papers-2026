module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Monomial
public import Papers.arxiv_2610_28394.Defs
public import Papers.arxiv_2610_28394.ButsonMorphisms

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Integrality Conditions, Monomial Equivalence, and Galois Action

This module formalizes monomial equivalence over $t$-th roots of unity, the Galois power-map
equivalence $U \mapsto U^a$ ($\gcd(a, k) = 1$), the cyclotomic integrality and degree-divisibility
conditions, and cyclotomic irreducibility over $\mathbb{Q}(\zeta_t)$ for Ronan Egan and
Pádraig Ó Catháin, *On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`).

## Main declarations

- Monomial equivalence over $\mu_t$:
  `IsRootMonomial`, `isRootMonomial_def`, `isRootMonomial_iff`,
  `IsRootMonomial.one`, `IsRootMonomial.diagonal`, `IsRootMonomial.permMatrix`,
  `IsRootMonomial.mono_dvd`, `IsRootMonomial.conjTranspose`, `IsRootMonomial.reindex`,
  `IsRootMonomial.isGeneralizedPermutation`, `IsRootMonomial.mul`, `IsRootMonomial.pow`,
  `IsRootMonomial.mem_unitaryGroup`, `IsRootMonomial.inv_eq_conjTranspose`,
  `IsFlatPair.conjTranspose_isRootMonomial`, `IsFlatPair.conj_isRootMonomial`,
  `IsAmiablePair.conjTranspose_isRootMonomial`, `IsAmiablePair.conj_isRootMonomial`,
  `AmiablePair.conjTransposeOfRootMonomial`, `AmiablePair.conjOfRootMonomial`
- Galois power-map equivalence:
  `IsFlatPair.pow_of_coprime`, `IsAmiablePair.pow_of_coprime`, `AmiablePair.powOfCoprime`
- Integrality and cyclotomic degree bounds:
  `IsAmiablePair.smul_U_entry_mem_adjoin_int`, `IsAmiablePair.smul_U_entry_mem_adjoin_zetaRoot`,
  `AmiablePair.smul_U_entry_mem_adjoin_int`, `AmiablePair.smul_U_entry_mem_adjoin_zetaRoot`,
  `CompleteMorphism.smul_U_entry_mem_adjoin_int`,
  `CompleteMorphism.smul_U_entry_mem_adjoin_zetaRoot`,
  `IsAmiablePair.U_entry_mem_adjoin_rat`, `AmiablePair.U_entry_mem_adjoin_rat`,
  `totient_dvd_totient_lcm_right`, `irreducible_cyclotomic_adjoin_of_prime_not_dvd`,
  `IsAmiablePair.totient_lcm_div_totient_dvd`, `AmiablePair.totient_lcm_div_totient_dvd`,
  `CompleteMorphism.totient_lcm_div_totient_dvd`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Proposition 2.5 (`\label{prop:integrality}`):
    `IsAmiablePair.smul_U_entry_mem_adjoin_int`,
    `IsAmiablePair.smul_U_entry_mem_adjoin_zetaRoot`,
    `AmiablePair.smul_U_entry_mem_adjoin_int`, `AmiablePair.smul_U_entry_mem_adjoin_zetaRoot`,
    `CompleteMorphism.smul_U_entry_mem_adjoin_int`,
    `CompleteMorphism.smul_U_entry_mem_adjoin_zetaRoot`,
    `IsAmiablePair.U_entry_mem_adjoin_rat`, `AmiablePair.U_entry_mem_adjoin_rat`,
    `totient_dvd_totient_lcm_right`, `IsAmiablePair.totient_lcm_div_totient_dvd`,
    `AmiablePair.totient_lcm_div_totient_dvd`, `CompleteMorphism.totient_lcm_div_totient_dvd`.
  - Section 3, Galois power-map equivalence $U \mapsto U^a$ for $\gcd(a, k) = 1$ (line 176):
    `IsFlatPair.pow_of_coprime`, `IsAmiablePair.pow_of_coprime`, `AmiablePair.powOfCoprime`.
  - Section 3, monomial equivalence over $\mu_t$ (line 209):
    `IsRootMonomial`, `IsRootMonomial.inv_eq_conjTranspose`,
    `IsFlatPair.conjTranspose_isRootMonomial`, `IsFlatPair.conj_isRootMonomial`,
    `IsAmiablePair.conjTranspose_isRootMonomial`, `IsAmiablePair.conj_isRootMonomial`,
    `AmiablePair.conjTransposeOfRootMonomial`, `AmiablePair.conjOfRootMonomial`.
  - Section 3, cyclotomic irreducibility and $\mathbb{Q}(\zeta_t)$-rationality for Lemma 3.4
    (`\label{lem:nondegenerate}`): `irreducible_cyclotomic_adjoin_of_prime_not_dvd`,
    `IsAmiablePair.U_entry_mem_adjoin_rat`, `AmiablePair.U_entry_mem_adjoin_rat`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Kronecker Polynomial

section RootMonomial

/-- A square complex matrix `P : Matrix d d ℂ` is monomial over $\mu_t$ (`IsRootMonomial t P`) if
there exist a permutation `σ : Equiv.Perm d` and weights `w : d → ℂ` with `w i ^ t = 1` such that
`P i j = w i` when `σ j = i` and `0` otherwise. -/
def IsRootMonomial (t : ℕ) {d : Type*} [DecidableEq d] (P : Matrix d d ℂ) : Prop :=
  ∃ (σ : Equiv.Perm d) (w : d → ℂ), (∀ i, w i ^ t = 1) ∧
    ∀ i j, P i j = if σ j = i then w i else 0

/-- Definitional equation for `IsRootMonomial`. -/
lemma isRootMonomial_def (t : ℕ) {d : Type*} [DecidableEq d] (P : Matrix d d ℂ) :
    IsRootMonomial t P =
      (∃ (σ : Equiv.Perm d) (w : d → ℂ), (∀ i, w i ^ t = 1) ∧
        ∀ i j, P i j = if σ j = i then w i else 0) := (rfl)

/-- Entrywise characterization of `IsRootMonomial`. -/
@[simp, grind =]
theorem isRootMonomial_iff {t : ℕ} {d : Type*} [DecidableEq d] {P : Matrix d d ℂ} :
    IsRootMonomial t P ↔
      ∃ (σ : Equiv.Perm d) (w : d → ℂ), (∀ i, w i ^ t = 1) ∧
        ∀ i j, P i j = if σ j = i then w i else 0 := Iff.rfl

section RootMonomialClosure

variable {t : ℕ} {d : Type*} [DecidableEq d]

/-- The identity matrix is monomial over $\mu_t$. -/
theorem IsRootMonomial.one : IsRootMonomial t (1 : Matrix d d ℂ) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ one_pow t, fun i j ↦ by
    simp only [Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h, h']⟩

/-- Every diagonal matrix whose diagonal entries satisfy `w i ^ t = 1` is monomial over $\mu_t$. -/
theorem IsRootMonomial.diagonal {w : d → ℂ} (hw : ∀ i, w i ^ t = 1) :
    IsRootMonomial t (Matrix.diagonal w) :=
  ⟨1, w, hw, fun i j ↦ by
    simp only [Equiv.Perm.coe_one, id_eq, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h, h']⟩

/-- Every permutation matrix `σ.permMatrix ℂ` is monomial over $\mu_t$. -/
theorem IsRootMonomial.permMatrix (t : ℕ) (σ : Equiv.Perm d) :
    IsRootMonomial t (σ.permMatrix ℂ) := by
  refine ⟨σ⁻¹, fun _ ↦ 1, fun _ ↦ one_pow t, fun i j ↦ ?_⟩
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  by_cases h : σ i = j
  · have h' : σ.symm j = i := by rw [← h]; exact σ.symm_apply_apply i
    simp [h, h']
  · have h' : σ.symm j ≠ i := fun h1 ↦ h (by rw [← h1]; exact σ.apply_symm_apply j)
    simp [h, h']

/-- Monotonicity of `IsRootMonomial` under divisibility of the root order. -/
theorem IsRootMonomial.mono_dvd {t₁ t₂ : ℕ} {P : Matrix d d ℂ} (hdvd : t₁ ∣ t₂)
    (hP : IsRootMonomial t₁ P) : IsRootMonomial t₂ P := by
  obtain ⟨k, rfl⟩ := hdvd
  rcases hP with ⟨σ, w, hw, hP⟩
  exact ⟨σ, w, fun i ↦ by rw [pow_mul, hw i, one_pow], hP⟩

/-- The conjugate transpose of a matrix monomial over $\mu_t$ is monomial over $\mu_t$. -/
theorem IsRootMonomial.conjTranspose {P : Matrix d d ℂ} (hP : IsRootMonomial t P) :
    IsRootMonomial t Pᴴ := by
  rcases hP with ⟨σ, w, hw, hP⟩
  refine ⟨σ⁻¹, fun i ↦ star (w (σ i)), fun i ↦ by rw [← star_pow, hw, star_one], fun i j ↦ ?_⟩
  rw [Matrix.conjTranspose_apply, hP j i, Equiv.Perm.inv_def]
  by_cases h : σ.symm j = i
  · have hji : σ i = j := by rw [← h]; exact σ.apply_symm_apply j
    simp [h, hji]
  · have hji : σ i ≠ j := fun h1 ↦ h (by rw [← h1]; exact σ.symm_apply_apply i)
    simp [h, hji]

/-- Reindexing along an equivalence preserves `IsRootMonomial`. -/
theorem IsRootMonomial.reindex {d' : Type*} [DecidableEq d'] (e : d ≃ d') {P : Matrix d d ℂ}
    (hP : IsRootMonomial t P) : IsRootMonomial t (Matrix.reindex e e P) := by
  rcases hP with ⟨σ, w, hw, hP⟩
  let τ : Equiv.Perm d' := e.symm.trans (σ.trans e)
  refine ⟨τ, fun i ↦ w (e.symm i), fun i ↦ hw _, fun i j ↦ ?_⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hP (e.symm i) (e.symm j)]
  by_cases h : σ (e.symm j) = e.symm i
  · have h' : τ j = i := by
      change e (σ (e.symm j)) = i
      rw [h, e.apply_symm_apply]
    simp [h, h']
  · have h' : τ j ≠ i := fun h1 ↦ h (by simpa [τ] using congrArg e.symm h1)
    simp [h, h']

/-- For $t > 0$, every matrix monomial over $\mu_t$ is a generalized permutation matrix. -/
theorem IsRootMonomial.isGeneralizedPermutation {P : Matrix d d ℂ} (hP : IsRootMonomial t P)
    (ht : 0 < t) : P.IsGeneralizedPermutation := by
  rcases hP with ⟨σ, w, hw, hP⟩
  exact isGeneralizedPermutation_iff.mpr
    ⟨σ, w, fun i ↦ Complex.norm_eq_one_of_pow_eq_one (hw i) ht.ne', hP⟩

end RootMonomialClosure

section RootMonomialFintype

variable {t : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- The product of two matrices monomial over $\mu_t$ is monomial over $\mu_t$. -/
theorem IsRootMonomial.mul {P Q : Matrix d d ℂ} (hP : IsRootMonomial t P)
    (hQ : IsRootMonomial t Q) : IsRootMonomial t (P * Q) := by
  rcases hP with ⟨σ, w, hw, hP⟩
  rcases hQ with ⟨τ, v, hv, hQ⟩
  refine ⟨σ * τ, fun i ↦ w i * v (σ⁻¹ i),
    fun i ↦ by rw [mul_pow, hw i, hv _, one_mul], fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (τ j) (fun k hk ↦ by simp [hQ k j, Ne.symm hk]),
    hP i (τ j), hQ (τ j) j, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
  by_cases h : (σ * τ) j = i
  · have h' : σ (τ j) = i := h
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne h').elim),
      ite_eq_left_iff.mpr (fun hne ↦ (hne h).elim)]
    dsimp only
    rw [← h', Equiv.Perm.inv_def, σ.symm_apply_apply]
  · have h' : σ (τ j) ≠ i := h
    rw [ite_eq_right_iff.mpr (fun h1 ↦ (h' h1).elim),
      ite_eq_right_iff.mpr (fun h1 ↦ (h h1).elim), zero_mul]

/-- Natural-number powers preserve `IsRootMonomial`. -/
theorem IsRootMonomial.pow {P : Matrix d d ℂ} (hP : IsRootMonomial t P) (n : ℕ) :
    IsRootMonomial t (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsRootMonomial.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- For $t > 0$, every matrix monomial over $\mu_t$ is unitary. -/
theorem IsRootMonomial.mem_unitaryGroup {P : Matrix d d ℂ} (hP : IsRootMonomial t P)
    (ht : 0 < t) : P ∈ Matrix.unitaryGroup d ℂ :=
  (hP.isGeneralizedPermutation ht).mem_unitaryGroup

/-- For $t > 0$, the nonsingular inverse of a matrix monomial over $\mu_t$ equals its conjugate
transpose. -/
theorem IsRootMonomial.inv_eq_conjTranspose {P : Matrix d d ℂ} (hP : IsRootMonomial t P)
    (ht : 0 < t) : P⁻¹ = Pᴴ :=
  Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp (hP.mem_unitaryGroup ht))

private lemma isRootMonomial_mul_entry_pow {P A : Matrix d d ℂ} (hP : IsRootMonomial t P)
    (hA : ∀ r s, (A r s) ^ t = 1) (r s : d) : ((P * A) r s) ^ t = 1 := by
  rcases hP with ⟨σ, w, hw, hP⟩
  have hsingle : ∀ l : d, l ≠ σ⁻¹ r → P r l * A l s = 0 := fun l hl ↦ by
    have hne : σ l ≠ r := fun h ↦ hl (by rw [← h]; exact (σ.symm_apply_apply l).symm)
    simp [hP r l, hne]
  have happ : σ (σ⁻¹ r) = r := by rw [Equiv.Perm.inv_def, σ.apply_symm_apply]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ⁻¹ r) hsingle, hP r (σ⁻¹ r),
    ite_eq_left_iff.mpr (fun hne ↦ (hne happ).elim), mul_pow, hw r, hA _ s, one_mul]

private lemma entry_pow_mul_isRootMonomial {A Q : Matrix d d ℂ}
    (hA : ∀ r s, (A r s) ^ t = 1) (hQ : IsRootMonomial t Q) (r s : d) : ((A * Q) r s) ^ t = 1 := by
  rcases hQ with ⟨τ, v, hv, hQ⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (τ s) (fun l hl ↦ by simp [hQ l s, Ne.symm hl]),
    hQ (τ s) s, ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim), mul_pow, hA r (τ s), hv (τ s),
    one_mul]

end RootMonomialFintype

section PairEquivalence

variable {k t m : ℕ} {U Z P Q : Matrix (Fin m) (Fin m) ℂ}

private lemma unitary_conj_algHom_pow {M A : Matrix (Fin m) (Fin m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin m) ℂ) (j : ℕ) :
    (M * A * Mᴴ) ^ j = M * A ^ j * Mᴴ := by
  have hMMs : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hMsM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  induction j with
  | zero => simp [hMMs]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc Mᴴ M (A * Mᴴ), hMsM, one_mul]

private def unitaryConjAlgHom {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun A := M * A * Mᴴ
  map_one' := by rw [mul_one]; exact Matrix.mem_unitaryGroup_iff.mp hM
  map_mul' A B := by
    have hMsM : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
    calc
      M * (A * B) * Mᴴ = M * A * 1 * B * Mᴴ := by simp only [mul_one, mul_assoc]
      _ = (M * A * Mᴴ) * (M * B * Mᴴ) := by rw [← hMsM]; simp only [mul_assoc]
  map_zero' := by simp
  map_add' A B := by rw [mul_add, add_mul]
  commutes' c := by
    have hMMs : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
    change M * (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c) * Mᴴ =
      algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hMMs]

/-- If $(U, Z)$ is $(k, t)$-flat ($t > 0$) and $P, Q$ are monomial over $\mu_t$, then
$(P U P^\ast, P Z Q)$ is $(k, t)$-flat. -/
theorem IsFlatPair.conjTranspose_isRootMonomial (h : IsFlatPair k t U Z) (ht : 0 < t)
    (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    IsFlatPair k t (P * U * Pᴴ) (P * Z * Q) := by
  have hPu : P ∈ Matrix.unitaryGroup (Fin m) ℂ := hP.mem_unitaryGroup ht
  have hPhu : Pᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := hP.conjTranspose.mem_unitaryGroup ht
  have hPsP : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hPu
  refine isFlatPair_iff.mpr ⟨mul_mem (mul_mem hPu h.mem_unitaryGroup) hPhu, ?_, ?_⟩
  · change Polynomial.aeval (unitaryConjAlgHom hPu U) (Polynomial.cyclotomic k ℂ) = 0
    rw [Polynomial.aeval_algHom_apply, h.aeval_cyclotomic, map_zero]
  · intro j hj r s
    have hpow : (P * U * Pᴴ) ^ j * (P * Z * Q) = (P * (U ^ j * Z)) * Q := by
      rw [unitary_conj_algHom_pow hPu j]
      simp only [mul_assoc]
      rw [← mul_assoc Pᴴ P (Z * Q), hPsP, one_mul]
    rw [hpow]
    exact entry_pow_mul_isRootMonomial
      (isRootMonomial_mul_entry_pow hP (h.pow_mul_entry_pow_eq_one hj)) hQ r s

/-- If $(U, Z)$ is $(k, t)$-flat ($t > 0$) and $P, Q$ are monomial over $\mu_t$, then
$(P U P^{-1}, P Z Q)$ is $(k, t)$-flat. -/
theorem IsFlatPair.conj_isRootMonomial (h : IsFlatPair k t U Z) (ht : 0 < t)
    (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    IsFlatPair k t (P * U * P⁻¹) (P * Z * Q) := by
  rw [hP.inv_eq_conjTranspose ht]
  exact h.conjTranspose_isRootMonomial ht hP hQ

/-- If $(U, Z)$ is $(k, t)$-amiable ($t > 0$) and $P, Q$ are monomial over $\mu_t$, then
$(P U P^\ast, P Z Q)$ is $(k, t)$-amiable. -/
theorem IsAmiablePair.conjTranspose_isRootMonomial (h : IsAmiablePair k t U Z) (ht : 0 < t)
    (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    IsAmiablePair k t (P * U * Pᴴ) (P * Z * Q) := by
  refine isAmiablePair_iff.mpr ⟨h.isFlatPair.conjTranspose_isRootMonomial ht hP hQ, ?_⟩
  have hPP : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hP.mem_unitaryGroup ht)
  have hQQ : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hQ.mem_unitaryGroup ht)
  simp only [conjTranspose_mul, mul_assoc]
  rw [← mul_assoc Q Qᴴ (Zᴴ * Pᴴ), hQQ, one_mul, ← mul_assoc Z Zᴴ Pᴴ,
    h.mul_conjTranspose_Z, smul_mul_assoc, one_mul, mul_smul_comm, hPP]

/-- If $(U, Z)$ is $(k, t)$-amiable ($t > 0$) and $P, Q$ are monomial over $\mu_t$, then
$(P U P^{-1}, P Z Q)$ is $(k, t)$-amiable. -/
theorem IsAmiablePair.conj_isRootMonomial (h : IsAmiablePair k t U Z) (ht : 0 < t)
    (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    IsAmiablePair k t (P * U * P⁻¹) (P * Z * Q) := by
  rw [hP.inv_eq_conjTranspose ht]
  exact h.conjTranspose_isRootMonomial ht hP hQ

/-- Bundled monomial equivalence $(U, Z) \mapsto (P U P^\ast, P Z Q)$ on `AmiablePair` for $t > 0$
and matrices $P, Q$ monomial over $\mu_t$. -/
def AmiablePair.conjTransposeOfRootMonomial {m k t : ℕ} (A : AmiablePair m k t) (ht : 0 < t)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    AmiablePair m k t :=
  AmiablePair.ofIsAmiablePair (P * A.U * Pᴴ) (P * A.Z * Q)
    (A.isAmiablePair.conjTranspose_isRootMonomial ht hP hQ)

/-- Definitional equation for `AmiablePair.conjTransposeOfRootMonomial`. -/
lemma AmiablePair.conjTransposeOfRootMonomial_def {m k t : ℕ} (A : AmiablePair m k t)
    (ht : 0 < t) {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P)
    (hQ : IsRootMonomial t Q) :
    A.conjTransposeOfRootMonomial ht hP hQ =
      AmiablePair.ofIsAmiablePair (P * A.U * Pᴴ) (P * A.Z * Q)
        (A.isAmiablePair.conjTranspose_isRootMonomial ht hP hQ) := (rfl)

/-- Projection of `U` for `AmiablePair.conjTransposeOfRootMonomial`. -/
@[simp, grind =]
theorem AmiablePair.conjTransposeOfRootMonomial_U {m k t : ℕ} (A : AmiablePair m k t)
    (ht : 0 < t) {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P)
    (hQ : IsRootMonomial t Q) :
    (A.conjTransposeOfRootMonomial ht hP hQ).U = P * A.U * Pᴴ :=
  AmiablePair.ofIsAmiablePair_U _ _ _

/-- Projection of `Z` for `AmiablePair.conjTransposeOfRootMonomial`. -/
@[simp, grind =]
theorem AmiablePair.conjTransposeOfRootMonomial_Z {m k t : ℕ} (A : AmiablePair m k t)
    (ht : 0 < t) {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P)
    (hQ : IsRootMonomial t Q) :
    (A.conjTransposeOfRootMonomial ht hP hQ).Z = P * A.Z * Q :=
  AmiablePair.ofIsAmiablePair_Z _ _ _

/-- Bundled monomial equivalence $(U, Z) \mapsto (P U P^{-1}, P Z Q)$ on `AmiablePair` for $t > 0$
and matrices $P, Q$ monomial over $\mu_t$. -/
noncomputable def AmiablePair.conjOfRootMonomial {m k t : ℕ} (A : AmiablePair m k t) (ht : 0 < t)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    AmiablePair m k t :=
  AmiablePair.ofIsAmiablePair (P * A.U * P⁻¹) (P * A.Z * Q)
    (A.isAmiablePair.conj_isRootMonomial ht hP hQ)

/-- Definitional equation for `AmiablePair.conjOfRootMonomial`. -/
lemma AmiablePair.conjOfRootMonomial_def {m k t : ℕ} (A : AmiablePair m k t) (ht : 0 < t)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    A.conjOfRootMonomial ht hP hQ =
      AmiablePair.ofIsAmiablePair (P * A.U * P⁻¹) (P * A.Z * Q)
        (A.isAmiablePair.conj_isRootMonomial ht hP hQ) := (rfl)

/-- Projection of `U` for `AmiablePair.conjOfRootMonomial`. -/
@[simp, grind =]
theorem AmiablePair.conjOfRootMonomial_U {m k t : ℕ} (A : AmiablePair m k t) (ht : 0 < t)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    (A.conjOfRootMonomial ht hP hQ).U = P * A.U * P⁻¹ :=
  AmiablePair.ofIsAmiablePair_U _ _ _

/-- Projection of `Z` for `AmiablePair.conjOfRootMonomial`. -/
@[simp, grind =]
theorem AmiablePair.conjOfRootMonomial_Z {m k t : ℕ} (A : AmiablePair m k t) (ht : 0 < t)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) (hQ : IsRootMonomial t Q) :
    (A.conjOfRootMonomial ht hP hQ).Z = P * A.Z * Q :=
  AmiablePair.ofIsAmiablePair_Z _ _ _

end PairEquivalence

end RootMonomial

section GaloisPowerEquivalence

private lemma cyclotomic_dvd_comp_pow {k a : ℕ} (hk : 0 < k) (ha : a.Coprime k) :
    Polynomial.cyclotomic k ℂ ∣ (Polynomial.cyclotomic k ℂ).comp (Polynomial.X ^ a) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hζ : IsPrimitiveRoot (((zetaRoot k hk : ℂˣ) : ℂ)) k := isPrimitiveRoot_zetaRoot k hk
  conv_lhs => rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  refine Finset.prod_dvd_of_coprime
    ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
    (fun μ hμ ↦ ?_)
  have hμ_prim : IsPrimitiveRoot μ k := (mem_primitiveRoots hk).mp hμ
  have hμ_pow : IsPrimitiveRoot (μ ^ a) k := hμ_prim.pow_of_coprime a ha
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hμ_pow

/-- Galois power-map equivalence on flat pairs: if $(U, Z)$ is $(k, t)$-flat and $\gcd(a, k) = 1$,
then $(U^a, Z)$ is $(k, t)$-flat. -/
theorem IsFlatPair.pow_of_coprime {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsFlatPair k t U Z) {a : ℕ} (ha : a.Coprime k) :
    IsFlatPair k t (U ^ a) Z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.coprime_zero_right] at ha
    rw [ha, pow_one]
    exact h
  · refine isFlatPair_iff.mpr ⟨pow_mem h.mem_unitaryGroup a, ?_, ?_⟩
    · obtain ⟨Q, hQ⟩ := cyclotomic_dvd_comp_pow hk ha
      have hcomp : Polynomial.aeval (U ^ a) (Polynomial.cyclotomic k ℂ) =
          Polynomial.aeval U ((Polynomial.cyclotomic k ℂ).comp (Polynomial.X ^ a)) := by
        rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
      rw [hcomp, hQ, map_mul, h.aeval_cyclotomic, zero_mul]
    · intro j _ r s
      rw [← pow_mul]
      exact h.pow_mul_entry_pow_eq_one_all hk (a * j) r s

/-- Galois power-map equivalence on amiable pairs: if $(U, Z)$ is $(k, t)$-amiable and
$\gcd(a, k) = 1$, then $(U^a, Z)$ is $(k, t)$-amiable. -/
theorem IsAmiablePair.pow_of_coprime {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair k t U Z) {a : ℕ} (ha : a.Coprime k) :
    IsAmiablePair k t (U ^ a) Z :=
  isAmiablePair_iff.mpr ⟨h.isFlatPair.pow_of_coprime ha, h.mul_conjTranspose_Z⟩

/-- Bundled Galois power-map equivalence $(U, Z) \mapsto (U^a, Z)$ on `AmiablePair` for
$\gcd(a, k) = 1$. -/
def AmiablePair.powOfCoprime {m k t : ℕ} (A : AmiablePair m k t) {a : ℕ} (ha : a.Coprime k) :
    AmiablePair m k t :=
  AmiablePair.ofIsAmiablePair (A.U ^ a) A.Z (A.isAmiablePair.pow_of_coprime ha)

/-- Definitional equation for `AmiablePair.powOfCoprime`. -/
lemma AmiablePair.powOfCoprime_def {m k t : ℕ} (A : AmiablePair m k t) {a : ℕ}
    (ha : a.Coprime k) :
    A.powOfCoprime ha =
      AmiablePair.ofIsAmiablePair (A.U ^ a) A.Z (A.isAmiablePair.pow_of_coprime ha) := (rfl)

/-- Projection of `U` for `AmiablePair.powOfCoprime`. -/
@[simp, grind =]
theorem AmiablePair.powOfCoprime_U {m k t : ℕ} (A : AmiablePair m k t) {a : ℕ}
    (ha : a.Coprime k) : (A.powOfCoprime ha).U = A.U ^ a :=
  AmiablePair.ofIsAmiablePair_U _ _ _

/-- Projection of `Z` for `AmiablePair.powOfCoprime`. -/
@[simp, grind =]
theorem AmiablePair.powOfCoprime_Z {m k t : ℕ} (A : AmiablePair m k t) {a : ℕ}
    (ha : a.Coprime k) : (A.powOfCoprime ha).Z = A.Z :=
  AmiablePair.ofIsAmiablePair_Z _ _ _

end GaloisPowerEquivalence

section Integrality

/-- For $k, t > 0$, any primitive $t$-th root of unity $\zeta_t \in \mathbb{C}$, and any
$(k, t)$-amiable pair $(U, Z)$ of $m \times m$ matrices, every entry of $m U$ lies in
$\mathbb{Z}[\zeta_t]$. -/
theorem IsAmiablePair.smul_U_entry_mem_adjoin_int {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t) {ζt : ℂ} (hζt : IsPrimitiveRoot ζt t)
    (r s : Fin m) : ((m : ℂ) • U) r s ∈ Algebra.adjoin ℤ ({ζt} : Set ℂ) := by
  let _ : NeZero t := ⟨ht.ne'⟩
  have hsmul : ((m : ℂ) • U) = (U * Z) * Zᴴ := by
    rw [mul_assoc, h.mul_conjTranspose_Z, mul_smul_comm, mul_one]
  have hmem_of_pow : ∀ {z : ℂ}, z ^ t = 1 → z ∈ Algebra.adjoin ℤ ({ζt} : Set ℂ) := fun {z} hz ↦ by
    obtain ⟨i, _, rfl⟩ := hζt.eq_pow_of_pow_eq_one hz
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζt) i
  rw [hsmul, Matrix.mul_apply]
  refine sum_mem fun l _ ↦ mul_mem ?_ ?_
  · have hUZ : ((U ^ 1 * Z) r l) ^ t = 1 := h.isFlatPair.pow_mul_entry_pow_eq_one_all hk 1 r l
    rw [pow_one] at hUZ
    exact hmem_of_pow hUZ
  · have hZ0 : ((U ^ 0 * Z) s l) ^ t = 1 := h.isFlatPair.pow_mul_entry_pow_eq_one_all hk 0 s l
    rw [pow_zero, one_mul] at hZ0
    refine hmem_of_pow ?_
    rw [Matrix.conjTranspose_apply, ← star_pow, hZ0, star_one]

/-- Specialization of `IsAmiablePair.smul_U_entry_mem_adjoin_int` to the canonical primitive root
`zetaRoot t ht`. -/
theorem IsAmiablePair.smul_U_entry_mem_adjoin_zetaRoot {k t m : ℕ}
    {U Z : Matrix (Fin m) (Fin m) ℂ} (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t)
    (r s : Fin m) :
    ((m : ℂ) • U) r s ∈ Algebra.adjoin ℤ ({(((zetaRoot t ht : ℂˣ) : ℂ))} : Set ℂ) :=
  h.smul_U_entry_mem_adjoin_int hk ht (isPrimitiveRoot_zetaRoot t ht) r s

/-- Bundled `AmiablePair` form of `IsAmiablePair.smul_U_entry_mem_adjoin_int`. -/
theorem AmiablePair.smul_U_entry_mem_adjoin_int {m k t : ℕ} (P : AmiablePair m k t)
    (hk : 0 < k) (ht : 0 < t) {ζt : ℂ} (hζt : IsPrimitiveRoot ζt t) (r s : Fin m) :
    ((m : ℂ) • P.U) r s ∈ Algebra.adjoin ℤ ({ζt} : Set ℂ) :=
  P.isAmiablePair.smul_U_entry_mem_adjoin_int hk ht hζt r s

/-- Bundled `AmiablePair` form of `IsAmiablePair.smul_U_entry_mem_adjoin_zetaRoot`. -/
theorem AmiablePair.smul_U_entry_mem_adjoin_zetaRoot {m k t : ℕ} (P : AmiablePair m k t)
    (hk : 0 < k) (ht : 0 < t) (r s : Fin m) :
    ((m : ℂ) • P.U) r s ∈ Algebra.adjoin ℤ ({(((zetaRoot t ht : ℂˣ) : ℂ))} : Set ℂ) :=
  P.isAmiablePair.smul_U_entry_mem_adjoin_zetaRoot hk ht r s

/-- For $k, m, t > 0$ and a complete morphism $\phi$, every entry of $m U$ lies in
$\mathbb{Z}[\zeta_t]$ for any primitive $t$-th root of unity $\zeta_t \in \mathbb{C}$. -/
theorem CompleteMorphism.smul_U_entry_mem_adjoin_int {k m t : ℕ} (φ : CompleteMorphism k m t)
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) {ζt : ℂ} (hζt : IsPrimitiveRoot ζt t) (r s : Fin m) :
    ((m : ℂ) • (completeMorphismEquivAmiablePair hk hm ht φ).U) r s ∈
      Algebra.adjoin ℤ ({ζt} : Set ℂ) :=
  (completeMorphismEquivAmiablePair hk hm ht φ).smul_U_entry_mem_adjoin_int hk ht hζt r s

/-- Specialization of `CompleteMorphism.smul_U_entry_mem_adjoin_int` to `zetaRoot t ht`. -/
theorem CompleteMorphism.smul_U_entry_mem_adjoin_zetaRoot {k m t : ℕ} (φ : CompleteMorphism k m t)
    (hk : 0 < k) (hm : 0 < m) (ht : 0 < t) (r s : Fin m) :
    ((m : ℂ) • (completeMorphismEquivAmiablePair hk hm ht φ).U) r s ∈
      Algebra.adjoin ℤ ({(((zetaRoot t ht : ℂˣ) : ℂ))} : Set ℂ) :=
  (completeMorphismEquivAmiablePair hk hm ht φ).smul_U_entry_mem_adjoin_zetaRoot hk ht r s

/-- For $k, t, m > 0$, any primitive $t$-th root of unity $\zeta_t \in \mathbb{C}$, and any
$(k, t)$-amiable pair $(U, Z)$ of $m \times m$ matrices, every entry of $U$ lies in
$\mathbb{Q}(\zeta_t)$. -/
theorem IsAmiablePair.U_entry_mem_adjoin_rat {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t) (hm : 0 < m)
    {ζt : ℂ} (hζt : IsPrimitiveRoot ζt t) (r s : Fin m) :
    U r s ∈ IntermediateField.adjoin ℚ ({ζt} : Set ℂ) := by
  set K := IntermediateField.adjoin ℚ ({ζt} : Set ℂ)
  have hZ_sub : Algebra.adjoin ℤ ({ζt} : Set ℂ) ≤ K.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ ζt))
  have hsmul : (m : ℂ) * U r s ∈ K := hZ_sub (h.smul_U_entry_mem_adjoin_int hk ht hζt r s)
  have hinv : ((m : ℂ))⁻¹ ∈ K := inv_mem (natCast_mem K m)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heq : U r s = ((m : ℂ))⁻¹ * ((m : ℂ) * U r s) := by
    rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  rw [heq]
  exact mul_mem hinv hsmul

/-- Bundled `AmiablePair` form of `IsAmiablePair.U_entry_mem_adjoin_rat`. -/
theorem AmiablePair.U_entry_mem_adjoin_rat {m k t : ℕ} (P : AmiablePair m k t)
    (hk : 0 < k) (ht : 0 < t) (hm : 0 < m) {ζt : ℂ} (hζt : IsPrimitiveRoot ζt t)
    (r s : Fin m) : P.U r s ∈ IntermediateField.adjoin ℚ ({ζt} : Set ℂ) :=
  P.isAmiablePair.U_entry_mem_adjoin_rat hk ht hm hζt r s

/-- Exact divisibility $\varphi(t) \mid \varphi(\mathrm{lcm}(k, t))$ ensuring that the cyclotomic
degree ratio $\varphi(\mathrm{lcm}(k, t)) / \varphi(t)$ is an exact natural-number quotient. -/
theorem totient_dvd_totient_lcm_right (k t : ℕ) : t.totient ∣ (Nat.lcm k t).totient :=
  Nat.totient_dvd_of_dvd (Nat.dvd_lcm_right k t)

private lemma finrank_adjoin_primitiveRoot_over_adjoin {k t : ℕ} {μ ζt : ℂ}
    (hk : 0 < k) (ht : 0 < t) (hμ : IsPrimitiveRoot μ k) (hζt : IsPrimitiveRoot ζt t) :
    Module.finrank (IntermediateField.adjoin ℚ ({ζt} : Set ℂ))
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζt} : Set ℂ)) ({μ} : Set ℂ)) =
        (Nat.lcm k t).totient / t.totient := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero t := ⟨ht.ne'⟩
  have hN : 0 < Nat.lcm k t := Nat.lcm_pos hk ht
  let _ : NeZero (Nat.lcm k t) := ⟨hN.ne'⟩
  let ζN : ℂ := μ ^ (k / Nat.factorizationLCMLeft k t) * ζt ^ (t / Nat.factorizationLCMRight k t)
  have hζN : IsPrimitiveRoot ζN (Nat.lcm k t) := by
    simpa [ζN] using hμ.pow_mul_pow_lcm hζt hk.ne' ht.ne'
  let K := IntermediateField.adjoin ℚ ({ζt} : Set ℂ)
  let L := IntermediateField.adjoin K ({μ} : Set ℂ)
  let M := IntermediateField.adjoin ℚ ({ζN} : Set ℂ)
  have hadj_eq : L.restrictScalars ℚ = M := by
    rw [IntermediateField.adjoin_adjoin_left]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · rw [Set.mem_singleton_iff.mp hx]
        obtain ⟨d, hd⟩ := Nat.dvd_lcm_right k t
        have hpow : ζt ^ Nat.lcm k t = 1 := by rw [hd, pow_mul, hζt.pow_eq_one, one_pow]
        obtain ⟨i, _, hi⟩ := hζN.eq_pow_of_pow_eq_one hpow
        rw [← hi]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζN) i
      · rw [Set.mem_singleton_iff.mp hx]
        obtain ⟨d, hd⟩ := Nat.dvd_lcm_left k t
        have hpow : μ ^ Nat.lcm k t = 1 := by rw [hd, pow_mul, hμ.pow_eq_one, one_pow]
        obtain ⟨i, _, hi⟩ := hζN.eq_pow_of_pow_eq_one hpow
        rw [← hi]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζN) i
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact mul_mem
        (pow_mem (IntermediateField.subset_adjoin ℚ ({ζt} ∪ {μ}) (Or.inr rfl)) _)
        (pow_mem (IntermediateField.subset_adjoin ℚ ({ζt} ∪ {μ}) (Or.inl rfl)) _)
  have hK_cyc : IsCyclotomicExtension {t} ℚ K := hζt.isCyclotomicExtension_adjoin_singleton
  have hM_cyc : IsCyclotomicExtension {Nat.lcm k t} ℚ M :=
    hζN.isCyclotomicExtension_adjoin_singleton
  have hfinK : Module.finrank ℚ K = t.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat ht)
  have hfinM : Module.finrank ℚ M = (Nat.lcm k t).totient :=
    IsCyclotomicExtension.finrank M (Polynomial.cyclotomic.irreducible_rat hN)
  have hfinL : Module.finrank ℚ L = (Nat.lcm k t).totient := by
    have heq : Module.finrank ℚ (L.restrictScalars ℚ) = Module.finrank ℚ M :=
      congrArg (fun F : IntermediateField ℚ ℂ ↦ Module.finrank ℚ F) hadj_eq
    exact heq.trans hfinM
  have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  rw [hfinK, hfinL] at hmul
  exact Nat.eq_div_of_mul_eq_right (Nat.totient_pos.mpr ht).ne' hmul

/-- For a prime $p$ and $t > 0$ with $p \nmid t$, the cyclotomic polynomial $\Phi_p(X)$ is
irreducible over $\mathbb{Q}(\zeta_t)$ for any primitive $t$-th root of unity
$\zeta_t \in \mathbb{C}$. -/
theorem irreducible_cyclotomic_adjoin_of_prime_not_dvd {p t : ℕ} {ζt : ℂ}
    (hp : p.Prime) (ht : 0 < t) (hpt : ¬ p ∣ t) (hζt : IsPrimitiveRoot ζt t) :
    Irreducible (Polynomial.cyclotomic p (IntermediateField.adjoin ℚ ({ζt} : Set ℂ))) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  set K := IntermediateField.adjoin ℚ ({ζt} : Set ℂ)
  let ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζp : IsPrimitiveRoot ζp p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set L := IntermediateField.adjoin K ({ζp} : Set ℂ)
  have hL_cyc : IsCyclotomicExtension {p} K L := hζp.isCyclotomicExtension_adjoin_singleton
  have hdeg : Module.finrank K L = (Nat.lcm p t).totient / t.totient :=
    finrank_adjoin_primitiveRoot_over_adjoin hp.pos ht hζp hζt
  have hcop : p.Coprime t := hp.coprime_iff_not_dvd.mpr hpt
  rw [hcop.lcm_eq_mul, Nat.totient_mul hcop,
    Nat.mul_div_cancel _ (Nat.totient_pos.mpr ht)] at hdeg
  exact IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank K L hdeg.ge

private lemma dvd_natDegree_of_monic_of_irreducible_factors {F : Type*} [Field F] {d : ℕ}
    {P : F[X]} (hP : P.Monic)
    (hfac : ∀ g : F[X], Irreducible g → g ∣ P → g.natDegree = d) :
    d ∣ P.natDegree := by
  suffices ∀ n : ℕ, ∀ Q : F[X], Q.Monic → Q.natDegree = n →
      (∀ g : F[X], Irreducible g → g ∣ Q → g.natDegree = d) → d ∣ n from
    this P.natDegree P hP rfl hfac
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQ hn hQfac
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact dvd_zero d
    · have hnot_unit : ¬ IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact_mod_cast hn.trans_ne hn_pos.ne'
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hQ.ne_zero
      have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero
      let u : F[X]ˣ :=
        Units.map Polynomial.C.toMonoidHom (Units.mk0 g.leadingCoeff⁻¹ (inv_ne_zero hlc))
      let g₁ : F[X] := g * Polynomial.C g.leadingCoeff⁻¹
      have hg₁_monic : g₁.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          mul_inv_cancel₀ hlc]
      have hg₁_assoc : Associated g g₁ := ⟨u, rfl⟩
      have hg₁_irr : Irreducible g₁ := hg₁_assoc.irreducible hg_irr
      obtain ⟨R, hQR⟩ := hg_dvd
      let R₁ : F[X] := Polynomial.C g.leadingCoeff * R
      have hQR₁ : Q = g₁ * R₁ := by
        calc
          Q = g * (1 * R) := by rw [hQR, one_mul]
          _ = g * ((Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * R) := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1]
          _ = g₁ * R₁ := by simp only [g₁, R₁, mul_assoc]
      have hR₁_monic : R₁.Monic := hg₁_monic.of_mul_monic_left (hQR₁ ▸ hQ)
      have hg₁_deg : g₁.natDegree = d := hQfac g₁ hg₁_irr ⟨R₁, hQR₁⟩
      have hdeg_add : n = d + R₁.natDegree := by
        rw [← hn, hQR₁, hg₁_monic.natDegree_mul hR₁_monic, hg₁_deg]
      have hd_pos : 0 < d := by
        rw [← hg₁_deg]
        exact Polynomial.natDegree_pos_iff_degree_pos.mpr hg₁_irr.degree_pos
      have hR₁_lt : R₁.natDegree < n := by omega
      have hR₁_dvd : d ∣ R₁.natDegree := ih R₁.natDegree hR₁_lt R₁ hR₁_monic rfl
        fun f hf hf_dvd ↦ hQfac f hf (hf_dvd.trans ⟨g₁, by rw [hQR₁, mul_comm]⟩)
      rw [hdeg_add]
      exact dvd_add (dvd_refl d) hR₁_dvd

private lemma aeval_mulVec_of_mulVec_eq_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {v : Fin m → ℂ} {μ : ℂ} (hv : A *ᵥ v = μ • v) (Q : ℂ[X]) :
    (Polynomial.aeval A Q) *ᵥ v = (Polynomial.aeval μ Q) • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, map_add, add_smul]
  | monomial n c =>
    have hpow : ∀ r : ℕ, (A ^ r) *ᵥ v = (μ ^ r) • v := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    have hc : algebraMap ℂ ℂ c = c := rfl
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hc,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow n, smul_smul]

/-- For $k, t > 0$ and any $(k, t)$-amiable pair $(U, Z)$ of $m \times m$ complex matrices,
$\varphi(\mathrm{lcm}(k, t)) / \varphi(t)$ divides $m$. -/
theorem IsAmiablePair.totient_lcm_div_totient_dvd {k t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair k t U Z) (hk : 0 < k) (ht : 0 < t) :
    (Nat.lcm k t).totient / t.totient ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  set ζt : ℂ := ((zetaRoot t ht : ℂˣ) : ℂ)
  have hζt : IsPrimitiveRoot ζt t := isPrimitiveRoot_zetaRoot t ht
  set K := IntermediateField.adjoin ℚ ({ζt} : Set ℂ)
  have hU_mem : ∀ r s : Fin m, U r s ∈ K :=
    fun r s ↦ h.U_entry_mem_adjoin_rat hk ht hm hζt r s
  let U_K : Matrix (Fin m) (Fin m) K := fun r s ↦ ⟨U r s, hU_mem r s⟩
  have hmap_U : U_K.map (algebraMap K ℂ) = U := by ext r s; rfl
  have hdim : U_K.charpoly.natDegree = m := by simp
  rw [← hdim]
  refine dvd_natDegree_of_monic_of_irreducible_factors (Matrix.charpoly_monic U_K) ?_
  intro g hg_irr hg_dvd
  obtain ⟨μ, hμ_root⟩ :=
    IsAlgClosed.exists_aeval_eq_zero ℂ g (Polynomial.degree_pos_of_irreducible hg_irr).ne'
  have hμ_charK : Polynomial.aeval μ U_K.charpoly = 0 := by
    obtain ⟨Q, hQ⟩ := hg_dvd
    rw [hQ, map_mul, hμ_root, zero_mul]
  have hμ_charU : U.charpoly.eval μ = 0 := by
    rw [← hmap_U, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hμ_charK
  have hdet : (Matrix.diagonal (fun _ : Fin m ↦ μ) - U).det = 0 := by
    simpa [Matrix.eval_charpoly] using hμ_charU
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : U *ᵥ v = μ • v := by
    have hdiag : Matrix.diagonal (fun _ : Fin m ↦ μ) *ᵥ v = μ • v := by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, hdiag] at hv_ker
    exact (sub_eq_zero.mp hv_ker).symm
  have hcyc_v : (Polynomial.aeval U (Polynomial.cyclotomic k ℂ)) *ᵥ v =
      (Polynomial.aeval μ (Polynomial.cyclotomic k ℂ)) • v :=
    aeval_mulVec_of_mulVec_eq_smul hv_eig (Polynomial.cyclotomic k ℂ)
  rw [h.isFlatPair.aeval_cyclotomic, Matrix.zero_mulVec] at hcyc_v
  have hμ_cyc : Polynomial.IsRoot (Polynomial.cyclotomic k ℂ) μ := by
    have haeval0 : Polynomial.aeval μ (Polynomial.cyclotomic k ℂ) = 0 :=
      (smul_eq_zero.mp hcyc_v.symm).resolve_right hv_ne
    simpa [Polynomial.IsRoot.def] using haeval0
  let _ : NeZero k := ⟨hk.ne'⟩
  have hμ_prim : IsPrimitiveRoot μ k := (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp hμ_cyc
  have hint : IsIntegral K μ := (hμ_prim.isIntegral hk).tower_top
  have hlc_inv : g.leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero)
  have hg_eq : g * Polynomial.C g.leadingCoeff⁻¹ = minpoly K μ :=
    minpoly.eq_of_irreducible hg_irr hμ_root
  have hg_deg : g.natDegree = (minpoly K μ).natDegree := by
    rw [← hg_eq, Polynomial.natDegree_mul_C hlc_inv]
  rw [hg_deg, ← IntermediateField.adjoin.finrank hint]
  exact finrank_adjoin_primitiveRoot_over_adjoin hk ht hμ_prim hζt

/-- Bundled `AmiablePair` form of `IsAmiablePair.totient_lcm_div_totient_dvd`. -/
theorem AmiablePair.totient_lcm_div_totient_dvd {m k t : ℕ} (P : AmiablePair m k t)
    (hk : 0 < k) (ht : 0 < t) : (Nat.lcm k t).totient / t.totient ∣ m :=
  P.isAmiablePair.totient_lcm_div_totient_dvd hk ht

/-- For $k, t > 0$ and any complete morphism $\mathrm{BH}(n, k) \to \mathrm{BH}(m n, t)$,
$\varphi(\mathrm{lcm}(k, t)) / \varphi(t)$ divides $m$. -/
theorem CompleteMorphism.totient_lcm_div_totient_dvd {k m t : ℕ} (φ : CompleteMorphism k m t)
    (hk : 0 < k) (ht : 0 < t) : (Nat.lcm k t).totient / t.totient ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  · exact (completeMorphismEquivAmiablePair hk hm ht φ).totient_lcm_div_totient_dvd hk ht

end Integrality

end Papers.arxiv_2610_28394
