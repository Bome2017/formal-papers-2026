module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.InductiveStructure
public import Papers.arxiv_2605_20775.AdmissibleDim2
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Section 6.2 (Part 2): 3- and 4-Dimensional Even Degenerate Classification

Formalization of the 3-dimensional and 4-dimensional even degenerate classification results from
Section 6.2 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean Novikov
Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- 3-dimensional even degenerate coordinate models `A^3_5(λ)` and `A^3_6(λ)` (`modelA3_5*`,
  `modelA3_6*`), together with their pseudo-Euclidean Novikov superalgebra and degenerate-square
  verifications.
- Classification of 3-dimensional even pseudo-Euclidean Novikov superalgebras with degenerate
  square `A • A` (`prop_dim3_even_degenerate`).
- 4-dimensional even degenerate coordinate models `A^4_7` through `A^4_{13}` (`modelA4_7*` through
  `modelA4_13*`), together with their pseudo-Euclidean Novikov superalgebra verifications.
- Classification of 4-dimensional even pseudo-Euclidean Novikov superalgebras with degenerate
  square `A • A` (`theorem_dim4_even_degenerate`), routing the nilpotent `(0|2)` admissible data
  from repaired Proposition `\ref{solutioneven}`(i) into the listed families `A^4_{12}` and
  `A^4_{13}`.

## Main declarations

- 3-dimensional models: `modelA3_5Par`, `modelA3_5Matrix`, `modelA3_5Const`, `modelA3_5Form`,
  `modelA3_5Mul`, `isPseudoEuclideanNovikovSuper_modelA3_5`, `prodSubmodule_degenerate_modelA3_5`;
  `modelA3_6Par`, `modelA3_6Matrix`, `modelA3_6Const`, `modelA3_6Form`, `modelA3_6Mul`,
  `isPseudoEuclideanNovikovSuper_modelA3_6`, `prodSubmodule_degenerate_modelA3_6`.
- 3-dimensional classification: `prop_dim3_even_degenerate`.
- 4-dimensional models: `modelA4_7*`, `modelA4_8*`, `modelA4_9*`, `modelA4_10*`, `modelA4_11*`,
  `modelA4_12*`, `modelA4_13*`, and `isPseudoEuclideanNovikovSuper_modelA4_7` through
  `isPseudoEuclideanNovikovSuper_modelA4_13`.
- 4-dimensional classification: `theorem_dim4_even_degenerate`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 6.2:
  Proposition (lines 3844–3900) and Theorem (lines 3902–3965).

## Formalization Notes

- In the 4-dimensional Theorem (lines 3902–3965), the standing Section 6.2 hypothesis that
  `A • A` is degenerate is implicit in the theorem statement and used in its proof via
  Theorem `\ref{central}`. The two nilpotent `(0|2)` admissible branches omitted from Proposition
  `\ref{solutioneven}`(i) still produce superalgebras isomorphic to members of `A^4_{12}` and
  `A^4_{13}`, so the 7-family list in the theorem remains complete.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic and double-extension isomorphism helpers -/

section Helpers

variable {K : Type*} [Field K]

private lemma eq_zero_of_eq_neg_deg [CharZero K] {a : K} (h : a = -a) : a = 0 :=
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a)).resolve_left two_ne_zero

private lemma finrank_grading_split_deg {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] :
    Module.finrank K ↥(ℬ 0) + Module.finrank K ↥(ℬ 1) = Module.finrank K B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℬ 0) (ℬ 1)
  rw [Superalgebra.sup_eq_top ℬ, Superalgebra.inf_eq_bot ℬ, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

private lemma mem_grading_zero_of_finrank_one_zero {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    (hz : Module.finrank K ↥(ℬ 1) = 0) (x : B) : x ∈ ℬ 0 := by
  have hsub : Subsingleton ↥(ℬ 1) := Module.finrank_zero_iff.mp hz
  have h1 : proj ℬ 1 x = 0 :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨proj ℬ 1 x, proj_mem ℬ 1 x⟩ 0)
  rw [← proj_zero_add_proj_one ℬ x, h1, add_zero]
  exact proj_mem ℬ 0 x

private lemma eq_zero_of_mem_one_of_pure_zero {B : Type*} [AddCommGroup B] [Module K B]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ] (hpure : ∀ x : B, x ∈ ℬ 0) {x : B}
    (hx : x ∈ ℬ 1) : x = 0 :=
  (Submodule.mem_bot K).mp (Superalgebra.inf_eq_bot ℬ ▸ ⟨hpure x, hx⟩)

private lemma mul_ne_zero_of_iso_of_deg {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {𝒜 : ZMod 2 → Submodule K A} {ℬ : ZMod 2 → Submodule K B}
    {mulA : A →ₗ[K] A →ₗ[K] A} {mulB : B →ₗ[K] B →ₗ[K] B}
    {formA : LinearMap.BilinForm K A} {formB : LinearMap.BilinForm K B}
    (hdeg : prodSubmodule mulA ⊓ formA.orthogonal (prodSubmodule mulA) ≠ ⊥)
    (e : PseudoEuclideanIso 𝒜 ℬ mulA mulB formA formB) : mulB ≠ 0 := by
  intro h0; subst h0; apply hdeg
  have hmulA : mulA = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    e.toLinearEquiv.injective (by simpa using e.map_mul x y)
  have hbot : prodSubmodule mulA = ⊥ :=
    le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [hmulA])
  simp [hbot]

private noncomputable def isoDoubleExtOfTuple {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] {n : ℕ} (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (p_d p_e : ZMod 2) (form : LinearMap.BilinForm K B)
    (extMul : (K × B × K) →ₗ[K] (K × B × K) →ₗ[K] (K × B × K))
    (par : Fin n → ZMod 2) (c : Fin n → Fin n → Fin n → K) (M : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K × B × K) (hdim : Module.finrank K B + 2 = n)
    (hnd : ∀ x : Fin n → K, (∀ i, ∑ j, M i j * x j = 0) → x = 0)
    (hpar : ∀ k, v k ∈ doubleExtGrading ℬ p_d p_e (par k))
    (hmul : ∀ i j, extMul (v i) (v j) = ∑ k, c i j k • v k)
    (hform : ∀ i j, doubleExtForm form p_d p_e (v i) (v j) = M i j) :
    PseudoEuclideanIso (doubleExtGrading ℬ p_d p_e) (coordGrading par)
      extMul (coordMul c) (doubleExtForm form p_d p_e) (coordForm M) := by
  let _ := decompositionDoubleExtGrading ℬ p_d p_e
  have hfin : Module.finrank K (K × B × K) = n := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
  let bas := basisOfGramNondegenerate (doubleExtForm form p_d p_e) v M hfin hform hnd
  exact pseudoEuclideanIso_of_basis par c M bas
    (fun k ↦ by simpa [bas] using hpar k)
    (fun i j ↦ by simpa [bas] using hmul i j)
    (fun i j ↦ by simpa [bas] using hform i j)

private lemma exists_unit_vec_and_mul_zero_of_even_finrank_one [CharZero K] [IsAlgClosed K]
    {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {mul : B →ₗ[K] B →ₗ[K] B}
    (hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul) (hdim : Module.finrank K B = 1) :
    (∀ x : B, x ∈ ℬ 0) ∧ mul = 0 ∧
      ∃ e₁ : B, form e₁ e₁ = 1 ∧ ∀ x : B, x = form e₁ x • e₁ := by
  obtain ⟨hPE, _, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff ℬ).mp hPN
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hsplit := finrank_grading_split_deg ℬ; rw [hdim] at hsplit
  rcases hPE.even_finrank_odd_part with ⟨k, hk⟩
  have hpure : ∀ x : B, x ∈ ℬ 0 := mem_grading_zero_of_finrank_one_zero (by omega)
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank K B by omega)
  have hspan_u : ∀ x : B, ∃ c : K, c • u = x := (finrank_eq_one_iff_of_ne_zero' u hu).mp hdim
  have huu : form u u ≠ 0 := fun h0 ↦ hu <| hnd.1 u fun y ↦ by
    obtain ⟨c, rfl⟩ := hspan_u y; simp [h0]
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (form u u)).mp (IsAlgClosed.isSquare _)
  have hr_nz : r ≠ 0 := fun h0 ↦ huu (by rw [hr, h0, sq, mul_zero])
  let e₁ : B := r⁻¹ • u
  have he11 : form e₁ e₁ = 1 := by
    simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [hr, sq]; field_simp [hr_nz]
  have he1_ne : e₁ ≠ 0 := fun h0 ↦ zero_ne_one (α := K) (by simpa [h0] using he11.symm)
  have hdecomp : ∀ x : B, x = form e₁ x • e₁ := fun x ↦ by
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e₁ he1_ne).mp hdim x
    simp [he11]
  have hmul_ee : mul e₁ e₁ = 0 := by
    have hsk := (isLeftMulSkew_iff ℬ).mp hSkew 0 0 e₁ e₁ (hpure e₁) (hpure e₁) e₁
    have hsy := (isSuperSymmForm_iff.mp hS) 0 0 (mul e₁ e₁) e₁ (hpure _) (hpure e₁)
    rw [koszulSign_zero_left, one_smul] at hsk hsy
    have hf0 : form e₁ (mul e₁ e₁) = 0 := eq_zero_of_eq_neg_deg (hsy.trans hsk)
    rw [hdecomp (mul e₁ e₁), hf0, zero_smul]
  have hmul0 : mul = 0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    rw [hdecomp x, hdecomp y]; simp [hmul_ee]
  exact ⟨hpure, hmul0, e₁, he11, hdecomp⟩

end Helpers

/-! ### Part 1: 3-Dimensional Even Degenerate Models `A^3_5(λ)` and `A^3_6(λ)` -/

section ModelsDim3

variable {K : Type*} [Field K]

/-! #### Model `A^3_5(λ)` -/

/-- Parity assignment `fun _ ↦ 0` for the purely even 3-dimensional model `A^3_5(λ)`. -/
def modelA3_5Par : Fin 3 → ZMod 2 := fun _ ↦ 0
theorem modelA3_5Par_def (k : Fin 3) : modelA3_5Par k = 0 := by rfl
@[simp] theorem modelA3_5Par_apply (k : Fin 3) : modelA3_5Par k = 0 := by rfl

/-- Gram matrix `e₁^* ⊙ e₃^* + e₂^* ⊗ e₂^*` for `A^3_5(λ)`. -/
def modelA3_5Matrix : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
theorem modelA3_5Matrix_def (i j : Fin 3) : modelA3_5Matrix (K := K) i j =
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 := by rfl
@[simp] theorem modelA3_5Matrix_apply (i j : Fin 3) : modelA3_5Matrix (K := K) i j =
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 := by rfl

/-- Structure constants for `A^3_5(λ)`: `e₁ • e₂ = -λ e₃`, `e₁ • e₁ = λ e₂`. -/
def modelA3_5Const (lam : K) (i j k : Fin 3) : K :=
  if i = 0 ∧ j = 1 ∧ k = 2 then -lam else if i = 0 ∧ j = 0 ∧ k = 1 then lam else 0
theorem modelA3_5Const_def (lam : K) (i j k : Fin 3) : modelA3_5Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then -lam else if i = 0 ∧ j = 0 ∧ k = 1 then lam else 0 := by rfl
@[simp] theorem modelA3_5Const_apply (lam : K) (i j k : Fin 3) : modelA3_5Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then -lam else if i = 0 ∧ j = 0 ∧ k = 1 then lam else 0 := by rfl

/-- Even bilinear form `e₁^* ⊙ e₃^* + e₂^* ⊗ e₂^*` on `Fin 3 → K` for `A^3_5(λ)`. -/
def modelA3_5Form : LinearMap.BilinForm K (Fin 3 → K) := coordForm modelA3_5Matrix
theorem modelA3_5Form_def : modelA3_5Form (K := K) = coordForm modelA3_5Matrix := by rfl
@[simp] theorem modelA3_5Form_apply (x y : Fin 3 → K) :
    modelA3_5Form x y = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 := by
  simp [modelA3_5Form, coordForm_apply, Fin.sum_univ_three]

/-- Multiplication on `Fin 3 → K` for `A^3_5(λ)`. -/
def modelA3_5Mul (lam : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  coordMul (modelA3_5Const lam)
theorem modelA3_5Mul_def (lam : K) : modelA3_5Mul lam = coordMul (modelA3_5Const lam) := by rfl
@[simp] theorem modelA3_5Mul_apply (lam : K) (x y : Fin 3 → K) (k : Fin 3) :
    modelA3_5Mul lam x y k =
      if k = 1 then lam * (x 0 * y 0) else if k = 2 then -lam * (x 0 * y 1) else 0 := by
  simp only [modelA3_5Mul, coordMul_apply, Fin.sum_univ_three, modelA3_5Const_apply]
  fin_cases k <;> simp [mul_comm]

private lemma modelA3_5Matrix_nd :
    ∀ x : Fin 3 → K, (∀ i, ∑ j, (modelA3_5Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_three, modelA3_5Matrix_apply] at h0 h1 h2
    fin_cases k <;> [simpa using h2; simpa using h1; simpa using h0]

/-- `A^3_5(λ)` is an even pseudo-Euclidean Novikov superalgebra for every `λ : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA3_5 (lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA3_5Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3_5Par) 0
      modelA3_5Form (modelA3_5Mul lam) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA3_5Par 0 modelA3_5Matrix
      (fun _ _ hij ↦ absurd (by simp) hij)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA3_5Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA3_5Par (modelA3_5Const lam)
      (fun _ _ _ h ↦ absurd (by simp) h)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        simp only [modelA3_5Par_apply, koszulSign_zero_left, one_smul]
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj; rfl
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA3_5Par modelA3_5Matrix (modelA3_5Const lam)
      fun i j l ↦ by
        simp only [Fin.sum_univ_three, modelA3_5Const_apply, modelA3_5Matrix_apply,
          modelA3_5Par_apply, koszulSign_zero_left, one_smul]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-- For `λ ≠ 0`, `A • A` is degenerate in `A^3_5(λ)`. -/
theorem prodSubmodule_degenerate_modelA3_5 {lam : K} (hlam : lam ≠ 0) :
    prodSubmodule (modelA3_5Mul lam) ⊓
      (modelA3_5Form (K := K)).orthogonal (prodSubmodule (modelA3_5Mul lam)) ≠ ⊥ := by
  intro hbot
  have he_prod : Pi.single 2 (1 : K) ∈ prodSubmodule (modelA3_5Mul lam) := by
    have hm := Submodule.smul_mem (prodSubmodule (modelA3_5Mul lam)) (-lam)⁻¹
      (mul_mem_prodSubmodule (modelA3_5Mul lam) (Pi.single 0 1) (Pi.single 1 1))
    convert hm using 1; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hlam]
  have he_orth : Pi.single 2 (1 : K) ∈
      (modelA3_5Form (K := K)).orthogonal (prodSubmodule (modelA3_5Mul lam)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
    have hy0 : y 0 = 0 := LinearMap.mem_ker.mp
      ((prodSubmodule_le_iff (U := LinearMap.ker (LinearMap.proj 0))).mpr (fun _ _ ↦ by simp) hy)
    simp [hy0]
  have hmem : Pi.single 2 (1 : K) ∈ (⊥ : Submodule K (Fin 3 → K)) := hbot ▸ ⟨he_prod, he_orth⟩
  exact one_ne_zero (congrFun ((Submodule.mem_bot K).mp hmem) 2)

/-! #### Model `A^3_6(λ)` -/

/-- Parity assignment `![0, 1, 1]` for the 3-dimensional model `A^3_6(λ)`. -/
def modelA3_6Par : Fin 3 → ZMod 2 := ![0, 1, 1]
theorem modelA3_6Par_def : modelA3_6Par = ![0, 1, 1] := by rfl
@[simp] theorem modelA3_6Par_zero : modelA3_6Par 0 = 0 := by rfl
@[simp] theorem modelA3_6Par_one : modelA3_6Par 1 = 1 := by rfl
@[simp] theorem modelA3_6Par_two : modelA3_6Par 2 = 1 := by rfl

/-- Gram matrix `e₁^* ⊗ e₁^* + e₂^* ⊙ e₃^*` (`B 0 0 = 1, B 1 2 = -1, B 2 1 = 1`) for `A^3_6(λ)`. -/
def modelA3_6Matrix : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0
theorem modelA3_6Matrix_def (i j : Fin 3) : modelA3_6Matrix (K := K) i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0 :=
  by rfl
@[simp] theorem modelA3_6Matrix_apply (i j : Fin 3) : modelA3_6Matrix (K := K) i j =
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0 :=
  by rfl

/-- Structure constants for `A^3_6(λ)`: `e₁ • e₂ = λ e₃`. -/
def modelA3_6Const (lam : K) (i j k : Fin 3) : K :=
  if i = 0 ∧ j = 1 ∧ k = 2 then lam else 0
theorem modelA3_6Const_def (lam : K) (i j k : Fin 3) : modelA3_6Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then lam else 0 := by rfl
@[simp] theorem modelA3_6Const_apply (lam : K) (i j k : Fin 3) : modelA3_6Const lam i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then lam else 0 := by rfl

/-- Even bilinear form `e₁^* ⊗ e₁^* + e₂^* ⊙ e₃^*` on `Fin 3 → K` for `A^3_6(λ)`. -/
def modelA3_6Form : LinearMap.BilinForm K (Fin 3 → K) := coordForm modelA3_6Matrix
theorem modelA3_6Form_def : modelA3_6Form (K := K) = coordForm modelA3_6Matrix := by rfl
@[simp] theorem modelA3_6Form_apply (x y : Fin 3 → K) :
    modelA3_6Form x y = x 0 * y 0 - x 1 * y 2 + x 2 * y 1 := by
  simp [modelA3_6Form, coordForm_apply, Fin.sum_univ_three]; ring

/-- Multiplication on `Fin 3 → K` for `A^3_6(λ)`. -/
def modelA3_6Mul (lam : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  coordMul (modelA3_6Const lam)
theorem modelA3_6Mul_def (lam : K) : modelA3_6Mul lam = coordMul (modelA3_6Const lam) := by rfl
@[simp] theorem modelA3_6Mul_apply (lam : K) (x y : Fin 3 → K) (k : Fin 3) :
    modelA3_6Mul lam x y k = if k = 2 then lam * (x 0 * y 1) else 0 := by
  simp only [modelA3_6Mul, coordMul_apply, Fin.sum_univ_three, modelA3_6Const_apply]
  fin_cases k <;> simp; ring

private lemma modelA3_6Matrix_nd :
    ∀ x : Fin 3 → K, (∀ i, ∑ j, (modelA3_6Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_three, modelA3_6Matrix_apply] at h0 h1 h2
    fin_cases k <;> [simpa using h0; simpa using h2; simpa using neg_eq_zero.mp (by simpa using h1)]

/-- `A^3_6(λ)` is an even pseudo-Euclidean Novikov superalgebra for every `λ : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA3_6 (lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA3_6Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA3_6Par) 0
      modelA3_6Form (modelA3_6Mul lam) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA3_6Par 0 modelA3_6Matrix
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA3_6Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA3_6Par (modelA3_6Const lam)
      (fun i j k h ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        rw [Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp,
          Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp, smul_zero]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA3_6Par modelA3_6Matrix (modelA3_6Const lam)
      fun i j l ↦ by
        simp only [Fin.sum_univ_three, modelA3_6Const_apply, modelA3_6Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-- For `λ ≠ 0`, `A • A` is degenerate in `A^3_6(λ)`. -/
theorem prodSubmodule_degenerate_modelA3_6 {lam : K} (hlam : lam ≠ 0) :
    prodSubmodule (modelA3_6Mul lam) ⊓
      (modelA3_6Form (K := K)).orthogonal (prodSubmodule (modelA3_6Mul lam)) ≠ ⊥ := by
  intro hbot
  have he_prod : Pi.single 2 (1 : K) ∈ prodSubmodule (modelA3_6Mul lam) := by
    have hm := Submodule.smul_mem (prodSubmodule (modelA3_6Mul lam)) lam⁻¹
      (mul_mem_prodSubmodule (modelA3_6Mul lam) (Pi.single 0 1) (Pi.single 1 1))
    convert hm using 1; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hlam]
  have he_orth : Pi.single 2 (1 : K) ∈
      (modelA3_6Form (K := K)).orthogonal (prodSubmodule (modelA3_6Mul lam)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
    have hy0 : y 0 = 0 := LinearMap.mem_ker.mp
      ((prodSubmodule_le_iff (U := LinearMap.ker (LinearMap.proj 0))).mpr (fun _ _ ↦ by simp) hy)
    have hy1 : y 1 = 0 := LinearMap.mem_ker.mp
      ((prodSubmodule_le_iff (U := LinearMap.ker (LinearMap.proj 1))).mpr (fun _ _ ↦ by simp) hy)
    simp [hy0, hy1]
  have hmem : Pi.single 2 (1 : K) ∈ (⊥ : Submodule K (Fin 3 → K)) := hbot ▸ ⟨he_prod, he_orth⟩
  exact one_ne_zero (congrFun ((Submodule.mem_bot K).mp hmem) 2)

end ModelsDim3

/-! ### Proposition: 3-Dimensional Even Degenerate Classification -/

section PropDim3EvenDegenerate

variable {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable [AddCommGroup A] [Module K A] [FiniteDimensional K A]

private noncomputable def isoA3_5OfUnit {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (e₁ : B) (lam : K) (hdim : Module.finrank K B = 1)
    (he₁ : e₁ ∈ ℬ 0) (he11 : form e₁ e₁ = 1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA3_5Par)
      (evenDoubleExtMul form 0 0 0 (lam • e₁)) (modelA3_5Mul lam)
      (doubleExtForm form 0 0) modelA3_5Form := by
  let v : Fin 3 → K × B × K := ![doubleExtD, doubleExtInlB e₁, doubleExtE]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 0 0 (lam • e₁))
    modelA3_5Par (modelA3_5Const lam) modelA3_5Matrix v (by omega) modelA3_5Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, he₁])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, doubleExtE_def, he11])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, he11])

private noncomputable def isoA3_6OfUnit {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (e₁ : B) (lam : K) (hdim : Module.finrank K B = 1)
    (he₁ : e₁ ∈ ℬ 0) (he11 : form e₁ e₁ = 1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 1 1) (coordGrading modelA3_6Par)
      (oddDoubleExtEvenMul ℬ form 0 0 0 0 (lam • e₁)) (modelA3_6Mul lam)
      (doubleExtForm form 1 1) modelA3_6Form := by
  let v : Fin 3 → K × B × K := ![doubleExtInlB e₁, doubleExtD, doubleExtE]
  exact isoDoubleExtOfTuple ℬ 1 1 form (oddDoubleExtEvenMul ℬ form 0 0 0 0 (lam • e₁))
    modelA3_6Par (modelA3_6Const lam) modelA3_6Matrix v (by omega) modelA3_6Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, he₁])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, doubleExtE_def, he11])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, he11])

/-- Classification of 3-dimensional even pseudo-Euclidean Novikov superalgebras whose square
`A • A` is degenerate: every such superalgebra is pseudo-Euclidean isomorphic to `A^3_5(λ)` or
`A^3_6(λ)` for some `λ ≠ 0`. -/
theorem prop_dim3_even_degenerate {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 3)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    (∃ lam : K, lam ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3_5Par)
          mul (modelA3_5Mul lam) B modelA3_5Form)) ∨
      (∃ lam : K, lam ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA3_6Par)
          mul (modelA3_6Mul lam) B modelA3_6Form)) := by
  obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ := theorem_central hPN hdeg
  let _ := decompositionSubGrading 𝒜 hgr
  have hdimB : Module.finrank K 𝔅 = 1 := by omega
  obtain ⟨hpure, hmulB, e₁, he11, hdecomp⟩ :=
    exists_unit_vec_and_mul_zero_of_even_finrank_one hPN_B hdimB
  subst hmulB
  rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨hiso⟩⟩ | ⟨D, ξ, b₀, c₀, hAdm, ⟨hiso⟩⟩
  · have hD0 : D = 0 := LinearMap.ext fun x ↦ by
      rw [hdecomp x, map_smul, hdecomp (D e₁)]
      have hsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 0 e₁ (hpure e₁) e₁
      rw [koszulSign_zero_left, one_smul, hdecomp (D e₁)] at hsk
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he11, mul_one] at hsk
      rw [eq_zero_of_eq_neg_deg hsk, zero_smul, smul_zero]; rfl
    have hξ0 : ξ = 0 := LinearMap.ext fun x ↦ by
      rw [hdecomp x, map_smul, hdecomp (ξ e₁)]
      have hsq : ξ (ξ e₁) = 0 := LinearMap.congr_fun hAdm.ξ_sq e₁
      rw [hdecomp (ξ e₁), map_smul, hdecomp (ξ e₁), smul_smul] at hsq
      have h1 := congrArg (B.restrict 𝔅 e₁) hsq
      simp only [map_smul, smul_eq_mul, he11, mul_one, map_zero] at h1
      rw [mul_self_eq_zero.mp h1, zero_smul, smul_zero]; rfl
    set lam : K := (B.restrict 𝔅) e₁ b₀
    have hb₀ : b₀ = lam • e₁ := hdecomp b₀
    subst hD0; subst hξ0; rw [hb₀] at hiso
    have hlam : lam ≠ 0 := fun h0 ↦
      mul_ne_zero_of_iso_of_deg hdeg hiso <| by
        ext x y <;> simp [h0]
    exact Or.inl ⟨lam, hlam,
      ⟨hiso.trans (isoA3_5OfUnit (subGrading 𝒜 𝔅) (B.restrict 𝔅) e₁ lam hdimB (hpure e₁) he11)⟩⟩
  · have hD0 : D = 0 := LinearMap.ext fun x ↦
      eq_zero_of_mem_one_of_pure_zero hpure
        (by simpa using (isSuperSkewEnd_iff.mp hAdm.skew_D).1.map_mem (hpure x))
    have hξ0 : ξ = 0 := LinearMap.ext fun x ↦
      eq_zero_of_mem_one_of_pure_zero hpure (by simpa using hAdm.hom_ξ.map_mem (hpure x))
    have hb₀ : b₀ = 0 := by
      have hbb := hAdm.form_b₀_b₀
      rw [hdecomp b₀] at hbb
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he11, mul_one] at hbb
      rw [hdecomp b₀, mul_self_eq_zero.mp hbb, zero_smul]
    set lam : K := (B.restrict 𝔅) e₁ c₀
    have hc₀ : c₀ = lam • e₁ := hdecomp c₀
    subst hD0; subst hξ0; subst hb₀; rw [hc₀] at hiso
    have hlam : lam ≠ 0 := fun h0 ↦
      mul_ne_zero_of_iso_of_deg hdeg hiso <| by
        ext x y <;> simp [h0]
    exact Or.inr ⟨lam, hlam,
      ⟨hiso.trans (isoA3_6OfUnit (subGrading 𝒜 𝔅) (B.restrict 𝔅) e₁ lam hdimB (hpure e₁) he11)⟩⟩

end PropDim3EvenDegenerate

/-! ### Part 2: 4-Dimensional Even Degenerate Models `A^4_7` through `A^4_{13}` -/

section ModelsDim4

variable {K : Type*} [Field K]

/-! #### Model `A^4_7(a, α, β, ε)` -/

/-- Parity assignment `fun _ ↦ 0` for the purely even 4-dimensional model `A^4_7(a, α, β, ε)`. -/
def modelA4_7Par : Fin 4 → ZMod 2 := fun _ ↦ 0
theorem modelA4_7Par_def (k : Fin 4) : modelA4_7Par k = 0 := by rfl
@[simp] theorem modelA4_7Par_apply (k : Fin 4) : modelA4_7Par k = 0 := by rfl

/-- Gram matrix `e^* ⊙ d^* + e₁^* ⊗ e₁^* + ε e₂^* ⊗ e₂^*` on basis `(e, e₁, e₂, d)` for
`A^4_7(a, α, β, ε)`. -/
def modelA4_7Matrix (eps : K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
  else if i = 2 ∧ j = 2 then eps else 0
theorem modelA4_7Matrix_def (eps : K) (i j : Fin 4) : modelA4_7Matrix eps i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if i = 2 ∧ j = 2 then eps else 0 := by rfl
@[simp] theorem modelA4_7Matrix_apply (eps : K) (i j : Fin 4) : modelA4_7Matrix eps i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if i = 2 ∧ j = 2 then eps else 0 := by rfl

/-- Structure constants for `A^4_7(a, α, β, ε)` on basis `(e, e₁, e₂, d)`:
`d • e₁ = -a ε e₂ - α e`, `d • e₂ = a e₁ - β ε e`, `d • d = α e₁ + β e₂`. -/
def modelA4_7Const (a α β eps : K) (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 1 ∧ k = 2 then -(a * eps)
  else if i = 3 ∧ j = 1 ∧ k = 0 then -α
  else if i = 3 ∧ j = 2 ∧ k = 1 then a
  else if i = 3 ∧ j = 2 ∧ k = 0 then -(β * eps)
  else if i = 3 ∧ j = 3 ∧ k = 1 then α
  else if i = 3 ∧ j = 3 ∧ k = 2 then β
  else 0
theorem modelA4_7Const_def (a α β eps : K) (i j k : Fin 4) : modelA4_7Const a α β eps i j k =
    if i = 3 ∧ j = 1 ∧ k = 2 then -(a * eps)
    else if i = 3 ∧ j = 1 ∧ k = 0 then -α
    else if i = 3 ∧ j = 2 ∧ k = 1 then a
    else if i = 3 ∧ j = 2 ∧ k = 0 then -(β * eps)
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else if i = 3 ∧ j = 3 ∧ k = 2 then β
    else 0 := by rfl
@[simp] theorem modelA4_7Const_apply (a α β eps : K) (i j k : Fin 4) :
    modelA4_7Const a α β eps i j k =
      if i = 3 ∧ j = 1 ∧ k = 2 then -(a * eps)
      else if i = 3 ∧ j = 1 ∧ k = 0 then -α
      else if i = 3 ∧ j = 2 ∧ k = 1 then a
      else if i = 3 ∧ j = 2 ∧ k = 0 then -(β * eps)
      else if i = 3 ∧ j = 3 ∧ k = 1 then α
      else if i = 3 ∧ j = 3 ∧ k = 2 then β
      else 0 := by rfl

/-- Even bilinear form on `Fin 4 → K` for `A^4_7(a, α, β, ε)`. -/
def modelA4_7Form (eps : K) : LinearMap.BilinForm K (Fin 4 → K) := coordForm (modelA4_7Matrix eps)
theorem modelA4_7Form_def (eps : K) : modelA4_7Form eps = coordForm (modelA4_7Matrix eps) := by rfl
@[simp] theorem modelA4_7Form_apply (eps : K) (x y : Fin 4 → K) :
    modelA4_7Form eps x y = x 0 * y 3 + x 1 * y 1 + eps * (x 2 * y 2) + x 3 * y 0 := by
  simp [modelA4_7Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_7(a, α, β, ε)`. -/
def modelA4_7Mul (a α β eps : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_7Const a α β eps)
theorem modelA4_7Mul_def (a α β eps : K) :
    modelA4_7Mul a α β eps = coordMul (modelA4_7Const a α β eps) := by rfl
@[simp] theorem modelA4_7Mul_apply (a α β eps : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_7Mul a α β eps x y k =
      if k = 0 then -α * (x 3 * y 1) - β * eps * (x 3 * y 2)
      else if k = 1 then a * (x 3 * y 2) + α * (x 3 * y 3)
      else if k = 2 then -(a * eps) * (x 3 * y 1) + β * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_7Mul, coordMul_apply, Fin.sum_univ_four, modelA4_7Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA4_7Matrix_nd {eps : K} (heps : eps ≠ 0) :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, modelA4_7Matrix eps i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_7Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h3; simpa using h1;
      exact (mul_eq_zero.mp (by simpa using h2)).resolve_left heps; simpa using h0]

/-- `A^4_7(a, α, β, ε)` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_7 {a α β eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_7Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_7Par) 0
      (modelA4_7Form eps) (modelA4_7Mul a α β eps) := by
  intro _
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_7Par 0 (modelA4_7Matrix eps)
      (fun _ _ hij ↦ absurd (by simp) hij)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (modelA4_7Matrix_nd heps_nz),
    isNovikovSuper_coordMul_of_const modelA4_7Par (modelA4_7Const a α β eps)
      (fun _ _ _ h ↦ absurd (by simp) h)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        simp only [modelA4_7Par_apply, koszulSign_zero_left, one_smul]
        by_cases hi : i = 3 <;> by_cases hj : j = 3
        · subst hi; subst hj; rfl
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_7Par (modelA4_7Matrix eps)
      (modelA4_7Const a α β eps) fun i j l ↦ by
        simp only [modelA4_7Par_apply, koszulSign_zero_left, one_smul]
        by_cases hi : i = 3
        · subst hi; simp only [Fin.sum_univ_four, modelA4_7Const_apply, modelA4_7Matrix_apply]
          rcases heps with rfl | rfl <;> fin_cases j <;> fin_cases l <;> simp
        · simp [hi]⟩

/-! #### Model `A^4_8(a, α, ε, ρ)` -/

/-- Parity assignment `fun _ ↦ 0` for the purely even 4-dimensional model `A^4_8(a, α, ε, ρ)`. -/
def modelA4_8Par : Fin 4 → ZMod 2 := fun _ ↦ 0
theorem modelA4_8Par_def (k : Fin 4) : modelA4_8Par k = 0 := by rfl
@[simp] theorem modelA4_8Par_apply (k : Fin 4) : modelA4_8Par k = 0 := by rfl

/-- Gram matrix `e^* ⊙ d^* + ε e₁^* ⊗ e₁^* + ρ e₂^* ⊗ e₂^*` on basis `(e, e₁, e₂, d)` for
`A^4_8(a, α, ε, ρ)`. -/
def modelA4_8Matrix (eps rho : K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1
  else if i = 1 ∧ j = 1 then eps
  else if i = 2 ∧ j = 2 then rho else 0
theorem modelA4_8Matrix_def (eps rho : K) (i j : Fin 4) : modelA4_8Matrix eps rho i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then eps
    else if i = 2 ∧ j = 2 then rho else 0 := by rfl
@[simp] theorem modelA4_8Matrix_apply (eps rho : K) (i j : Fin 4) : modelA4_8Matrix eps rho i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then eps
    else if i = 2 ∧ j = 2 then rho else 0 := by rfl

/-- Structure constants for `A^4_8(a, α, ε, ρ)` on basis `(e, e₁, e₂, d)`:
`e₂ • e₁ = -a ε e`, `e₂ • d = a e₁`, `d • e₁ = -α ε e`, `d • d = α e₁`. -/
def modelA4_8Const (a α eps : K) (i j k : Fin 4) : K :=
  if i = 2 ∧ j = 1 ∧ k = 0 then -(a * eps)
  else if i = 2 ∧ j = 3 ∧ k = 1 then a
  else if i = 3 ∧ j = 1 ∧ k = 0 then -(α * eps)
  else if i = 3 ∧ j = 3 ∧ k = 1 then α
  else 0
theorem modelA4_8Const_def (a α eps : K) (i j k : Fin 4) : modelA4_8Const a α eps i j k =
    if i = 2 ∧ j = 1 ∧ k = 0 then -(a * eps)
    else if i = 2 ∧ j = 3 ∧ k = 1 then a
    else if i = 3 ∧ j = 1 ∧ k = 0 then -(α * eps)
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl
@[simp] theorem modelA4_8Const_apply (a α eps : K) (i j k : Fin 4) :
    modelA4_8Const a α eps i j k =
      if i = 2 ∧ j = 1 ∧ k = 0 then -(a * eps)
      else if i = 2 ∧ j = 3 ∧ k = 1 then a
      else if i = 3 ∧ j = 1 ∧ k = 0 then -(α * eps)
      else if i = 3 ∧ j = 3 ∧ k = 1 then α
      else 0 := by rfl

/-- Even bilinear form on `Fin 4 → K` for `A^4_8(a, α, ε, ρ)`. -/
def modelA4_8Form (eps rho : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (modelA4_8Matrix eps rho)
theorem modelA4_8Form_def (eps rho : K) :
    modelA4_8Form eps rho = coordForm (modelA4_8Matrix eps rho) := by rfl
@[simp] theorem modelA4_8Form_apply (eps rho : K) (x y : Fin 4 → K) :
    modelA4_8Form eps rho x y = x 0 * y 3 + eps * (x 1 * y 1) + rho * (x 2 * y 2) + x 3 * y 0 := by
  simp [modelA4_8Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_8(a, α, ε, ρ)`. -/
def modelA4_8Mul (a α eps : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_8Const a α eps)
theorem modelA4_8Mul_def (a α eps : K) :
    modelA4_8Mul a α eps = coordMul (modelA4_8Const a α eps) := by rfl
@[simp] theorem modelA4_8Mul_apply (a α eps : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_8Mul a α eps x y k =
      if k = 0 then -(a * eps) * (x 2 * y 1) - α * eps * (x 3 * y 1)
      else if k = 1 then a * (x 2 * y 3) + α * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_8Mul, coordMul_apply, Fin.sum_univ_four, modelA4_8Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA4_8Matrix_nd {eps rho : K} (heps : eps ≠ 0) (hrho : rho ≠ 0) :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, modelA4_8Matrix eps rho i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_8Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h3;
      exact (mul_eq_zero.mp (by simpa using h1)).resolve_left heps;
      exact (mul_eq_zero.mp (by simpa using h2)).resolve_left hrho; simpa using h0]

/-- `A^4_8(a, α, ε, ρ)` is an even pseudo-Euclidean Novikov superalgebra for `ε, ρ = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_8 {a α eps rho : K} (heps : eps = 1 ∨ eps = -1)
    (hrho : rho = 1 ∨ rho = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_8Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_8Par) 0
      (modelA4_8Form eps rho) (modelA4_8Mul a α eps) := by
  intro _
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  have hrho_nz : rho ≠ 0 := by rcases hrho with rfl | rfl <;> simp
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_8Par 0 (modelA4_8Matrix eps rho)
      (fun _ _ hij ↦ absurd (by simp) hij)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (modelA4_8Matrix_nd heps_nz hrho_nz),
    isNovikovSuper_coordMul_of_const modelA4_8Par (modelA4_8Const a α eps)
      (fun _ _ _ h ↦ absurd (by simp) h)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        simp only [Fin.sum_univ_four, modelA4_8Const_apply, modelA4_8Par_apply,
          koszulSign_zero_left, one_smul]
        fin_cases i <;> fin_cases j <;> simp <;> split_ifs <;> ring),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_8Par (modelA4_8Matrix eps rho)
      (modelA4_8Const a α eps) fun i j l ↦ by
        simp only [modelA4_8Par_apply, koszulSign_zero_left, one_smul, Fin.sum_univ_four,
          modelA4_8Const_apply, modelA4_8Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [mul_comm]⟩

/-! #### Model `A^4_9(a, α)` -/

/-- Parity assignment `fun _ ↦ 0` for the purely even 4-dimensional model `A^4_9(a, α)`. -/
def modelA4_9Par : Fin 4 → ZMod 2 := fun _ ↦ 0
theorem modelA4_9Par_def (k : Fin 4) : modelA4_9Par k = 0 := by rfl
@[simp] theorem modelA4_9Par_apply (k : Fin 4) : modelA4_9Par k = 0 := by rfl

/-- Gram matrix `e^* ⊙ d^* + e₁^* ⊙ e₂^*` on basis `(e, e₁, e₂, d)` for `A^4_9(a, α)`. -/
def modelA4_9Matrix : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
theorem modelA4_9Matrix_def (i j : Fin 4) : modelA4_9Matrix (K := K) i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  by rfl
@[simp] theorem modelA4_9Matrix_apply (i j : Fin 4) : modelA4_9Matrix (K := K) i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  by rfl

/-- Structure constants for `A^4_9(a, α)` on basis `(e, e₁, e₂, d)`:
`e₂ • e₂ = -a e`, `e₂ • d = a e₁`, `d • e₂ = -α e`, `d • d = α e₁`. -/
def modelA4_9Const (a α : K) (i j k : Fin 4) : K :=
  if i = 2 ∧ j = 2 ∧ k = 0 then -a
  else if i = 2 ∧ j = 3 ∧ k = 1 then a
  else if i = 3 ∧ j = 2 ∧ k = 0 then -α
  else if i = 3 ∧ j = 3 ∧ k = 1 then α
  else 0
theorem modelA4_9Const_def (a α : K) (i j k : Fin 4) : modelA4_9Const a α i j k =
    if i = 2 ∧ j = 2 ∧ k = 0 then -a
    else if i = 2 ∧ j = 3 ∧ k = 1 then a
    else if i = 3 ∧ j = 2 ∧ k = 0 then -α
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl
@[simp] theorem modelA4_9Const_apply (a α : K) (i j k : Fin 4) : modelA4_9Const a α i j k =
    if i = 2 ∧ j = 2 ∧ k = 0 then -a
    else if i = 2 ∧ j = 3 ∧ k = 1 then a
    else if i = 3 ∧ j = 2 ∧ k = 0 then -α
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl

/-- Even bilinear form `e^* ⊙ d^* + e₁^* ⊙ e₂^*` on `Fin 4 → K` for `A^4_9(a, α)`. -/
def modelA4_9Form : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4_9Matrix
theorem modelA4_9Form_def : modelA4_9Form (K := K) = coordForm modelA4_9Matrix := by rfl
@[simp] theorem modelA4_9Form_apply (x y : Fin 4 → K) :
    modelA4_9Form x y = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  simp [modelA4_9Form, coordForm_apply, Fin.sum_univ_four]

/-- Multiplication on `Fin 4 → K` for `A^4_9(a, α)`. -/
def modelA4_9Mul (a α : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_9Const a α)
theorem modelA4_9Mul_def (a α : K) : modelA4_9Mul a α = coordMul (modelA4_9Const a α) := by rfl
@[simp] theorem modelA4_9Mul_apply (a α : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_9Mul a α x y k =
      if k = 0 then -a * (x 2 * y 2) - α * (x 3 * y 2)
      else if k = 1 then a * (x 2 * y 3) + α * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_9Mul, coordMul_apply, Fin.sum_univ_four, modelA4_9Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA4_9Matrix_nd :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, (modelA4_9Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_9Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h3; simpa using h2; simpa using h1; simpa using h0]

/-- `A^4_9(a, α)` is an even pseudo-Euclidean Novikov superalgebra for all `a, α : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_9 (a α : K) :
    let _ := decompositionCoordGrading (K := K) modelA4_9Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_9Par) 0
      modelA4_9Form (modelA4_9Mul a α) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_9Par 0 modelA4_9Matrix
      (fun _ _ hij ↦ absurd (by simp) hij)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4_9Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA4_9Par (modelA4_9Const a α)
      (fun _ _ _ h ↦ absurd (by simp) h)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        rw [Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp,
          Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp, smul_zero]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_9Par modelA4_9Matrix (modelA4_9Const a α)
      fun i j l ↦ by
        simp only [modelA4_9Par_apply, koszulSign_zero_left, one_smul, Fin.sum_univ_four,
          modelA4_9Const_apply, modelA4_9Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-! #### Model `A^4_{10}(a)` -/

/-- Parity assignment `![0, 0, 1, 1]` for `A^4_{10}(a)` on basis `(e, d | e₁, e₂)`. -/
def modelA4_10Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4_10Par_def : modelA4_10Par = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4_10Par_zero : modelA4_10Par 0 = 0 := by rfl
@[simp] theorem modelA4_10Par_one : modelA4_10Par 1 = 0 := by rfl
@[simp] theorem modelA4_10Par_two : modelA4_10Par 2 = 1 := by rfl
@[simp] theorem modelA4_10Par_three : modelA4_10Par 3 = 1 := by rfl

/-- Gram matrix `e^* ⊙ d^* - e₁^* ⊙ e₂^*` (`B 0 1 = B 1 0 = 1, B 2 3 = 1, B 3 2 = -1`) for
`A^4_{10}(a)`. -/
def modelA4_10Matrix : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
  else if i = 3 ∧ j = 2 then -1 else 0
theorem modelA4_10Matrix_def (i j : Fin 4) : modelA4_10Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl
@[simp] theorem modelA4_10Matrix_apply (i j : Fin 4) : modelA4_10Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl

/-- Structure constants for `A^4_{10}(a)` on basis `(e, d | e₁, e₂)`:
`d • e₁ = a e₁`, `d • e₂ = -a e₂`. -/
def modelA4_10Const (a : K) (i j k : Fin 4) : K :=
  if i = 1 ∧ j = 2 ∧ k = 2 then a else if i = 1 ∧ j = 3 ∧ k = 3 then -a else 0
theorem modelA4_10Const_def (a : K) (i j k : Fin 4) : modelA4_10Const a i j k =
    if i = 1 ∧ j = 2 ∧ k = 2 then a else if i = 1 ∧ j = 3 ∧ k = 3 then -a else 0 := by rfl
@[simp] theorem modelA4_10Const_apply (a : K) (i j k : Fin 4) : modelA4_10Const a i j k =
    if i = 1 ∧ j = 2 ∧ k = 2 then a else if i = 1 ∧ j = 3 ∧ k = 3 then -a else 0 := by rfl

/-- Even bilinear form `e^* ⊙ d^* - e₁^* ⊙ e₂^*` on `Fin 4 → K` for `A^4_{10}(a)`. -/
def modelA4_10Form : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4_10Matrix
theorem modelA4_10Form_def : modelA4_10Form (K := K) = coordForm modelA4_10Matrix := by rfl
@[simp] theorem modelA4_10Form_apply (x y : Fin 4 → K) :
    modelA4_10Form x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 := by
  simp [modelA4_10Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_{10}(a)`. -/
def modelA4_10Mul (a : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_10Const a)
theorem modelA4_10Mul_def (a : K) : modelA4_10Mul a = coordMul (modelA4_10Const a) := by rfl
@[simp] theorem modelA4_10Mul_apply (a : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_10Mul a x y k =
      if k = 2 then a * (x 1 * y 2) else if k = 3 then -a * (x 1 * y 3) else 0 := by
  simp only [modelA4_10Mul, coordMul_apply, Fin.sum_univ_four, modelA4_10Const_apply]
  fin_cases k <;> simp <;> ring

private lemma modelA4_10Matrix_nd :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, (modelA4_10Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_10Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h1; simpa using h0;
      simpa using neg_eq_zero.mp (by simpa using h3); simpa using h2]

/-- `A^4_{10}(a)` is an even pseudo-Euclidean Novikov superalgebra for every `a : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_10 (a : K) :
    let _ := decompositionCoordGrading (K := K) modelA4_10Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_10Par) 0
      modelA4_10Form (modelA4_10Mul a) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_10Par 0 modelA4_10Matrix
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4_10Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA4_10Par (modelA4_10Const a)
      (fun i j k h ↦ by
        by_cases hi : i = 1
        · subst hi; fin_cases j <;> fin_cases k <;> simp at h ⊢
        · simp [hi])
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        by_cases hi : i = 1 <;> by_cases hj : j = 1
        · subst hi; subst hj; simp
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_10Par modelA4_10Matrix (modelA4_10Const a)
      fun i j l ↦ by
        by_cases hi : i = 1
        · subst hi
          simp only [Fin.sum_univ_four, modelA4_10Const_apply, modelA4_10Matrix_apply,
            modelA4_10Par_one, koszulSign_zero_left, one_smul]
          fin_cases j <;> fin_cases l <;> simp
        · simp [hi]⟩

/-! #### Model `A^4_{11}(a)` -/

/-- Parity assignment `![0, 0, 1, 1]` for `A^4_{11}(a)` on basis `(e, d | e₁, e₂)`. -/
def modelA4_11Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4_11Par_def : modelA4_11Par = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4_11Par_zero : modelA4_11Par 0 = 0 := by rfl
@[simp] theorem modelA4_11Par_one : modelA4_11Par 1 = 0 := by rfl
@[simp] theorem modelA4_11Par_two : modelA4_11Par 2 = 1 := by rfl
@[simp] theorem modelA4_11Par_three : modelA4_11Par 3 = 1 := by rfl

/-- Gram matrix `e^* ⊙ d^* - e₁^* ⊙ e₂^*` on basis `(e, d | e₁, e₂)` for `A^4_{11}(a)`. -/
def modelA4_11Matrix : Matrix (Fin 4) (Fin 4) K := modelA4_10Matrix
theorem modelA4_11Matrix_def (i j : Fin 4) : modelA4_11Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl
@[simp] theorem modelA4_11Matrix_apply (i j : Fin 4) : modelA4_11Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl

/-- Structure constants for `A^4_{11}(a)` on basis `(e, d | e₁, e₂)`:
`e₂ • e₂ = -a e`, `e₂ • d = a e₁`. -/
def modelA4_11Const (a : K) (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 3 ∧ k = 0 then -a else if i = 3 ∧ j = 1 ∧ k = 2 then a else 0
theorem modelA4_11Const_def (a : K) (i j k : Fin 4) : modelA4_11Const a i j k =
    if i = 3 ∧ j = 3 ∧ k = 0 then -a else if i = 3 ∧ j = 1 ∧ k = 2 then a else 0 := by rfl
@[simp] theorem modelA4_11Const_apply (a : K) (i j k : Fin 4) : modelA4_11Const a i j k =
    if i = 3 ∧ j = 3 ∧ k = 0 then -a else if i = 3 ∧ j = 1 ∧ k = 2 then a else 0 := by rfl

/-- Even bilinear form `e^* ⊙ d^* - e₁^* ⊙ e₂^*` on `Fin 4 → K` for `A^4_{11}(a)`. -/
def modelA4_11Form : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4_11Matrix
theorem modelA4_11Form_def : modelA4_11Form (K := K) = coordForm modelA4_11Matrix := by rfl
@[simp] theorem modelA4_11Form_apply (x y : Fin 4 → K) :
    modelA4_11Form x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 := by
  simp [modelA4_11Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_{11}(a)`. -/
def modelA4_11Mul (a : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_11Const a)
theorem modelA4_11Mul_def (a : K) : modelA4_11Mul a = coordMul (modelA4_11Const a) := by rfl
@[simp] theorem modelA4_11Mul_apply (a : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_11Mul a x y k =
      if k = 0 then -a * (x 3 * y 3) else if k = 2 then a * (x 3 * y 1) else 0 := by
  simp only [modelA4_11Mul, coordMul_apply, Fin.sum_univ_four, modelA4_11Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{11}(a)` is an even pseudo-Euclidean Novikov superalgebra for every `a : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_11 (a : K) :
    let _ := decompositionCoordGrading (K := K) modelA4_11Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_11Par) 0
      modelA4_11Form (modelA4_11Mul a) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_11Par 0 modelA4_11Matrix
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4_10Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA4_11Par (modelA4_11Const a)
      (fun i j k h ↦ by
        by_cases hi : i = 3
        · subst hi; fin_cases j <;> fin_cases k <;>
            simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢
        · simp [hi])
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        rw [Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp,
          Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp, smul_zero]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_11Par modelA4_11Matrix (modelA4_11Const a)
      fun i j l ↦ by
        by_cases hi : i = 3
        · subst hi
          simp only [Fin.sum_univ_four, modelA4_11Const_apply, modelA4_11Matrix_apply]
          fin_cases j <;> fin_cases l <;> simp
        · simp [hi]⟩

/-! #### Model `A^4_{12}(α, β, ε)` -/

/-- Parity assignment `![0, 0, 1, 1]` for `A^4_{12}(α, β, ε)` on basis `(e₁, e₂ | e, d)`. -/
def modelA4_12Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4_12Par_def : modelA4_12Par = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4_12Par_zero : modelA4_12Par 0 = 0 := by rfl
@[simp] theorem modelA4_12Par_one : modelA4_12Par 1 = 0 := by rfl
@[simp] theorem modelA4_12Par_two : modelA4_12Par 2 = 1 := by rfl
@[simp] theorem modelA4_12Par_three : modelA4_12Par 3 = 1 := by rfl

/-- Gram matrix `e₁^* ⊗ e₁^* + ε e₂^* ⊗ e₂^* - e^* ⊙ d^*` on basis `(e₁, e₂ | e, d)` for
`A^4_{12}(α, β, ε)`. -/
def modelA4_12Matrix (eps : K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
  else if i = 1 ∧ j = 1 then eps
  else if i = 3 ∧ j = 2 then -1 else 0
theorem modelA4_12Matrix_def (eps : K) (i j : Fin 4) : modelA4_12Matrix eps i j =
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 1 ∧ j = 1 then eps
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl
@[simp] theorem modelA4_12Matrix_apply (eps : K) (i j : Fin 4) : modelA4_12Matrix eps i j =
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 1 ∧ j = 1 then eps
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl

/-- Structure constants for `A^4_{12}(α, β, ε)` on basis `(e₁, e₂ | e, d)`:
`e₁ • d = α e`, `e₂ • d = ε β e`. -/
def modelA4_12Const (α β eps : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 3 ∧ k = 2 then α else if i = 1 ∧ j = 3 ∧ k = 2 then eps * β else 0
theorem modelA4_12Const_def (α β eps : K) (i j k : Fin 4) : modelA4_12Const α β eps i j k =
    if i = 0 ∧ j = 3 ∧ k = 2 then α else if i = 1 ∧ j = 3 ∧ k = 2 then eps * β else 0 := by rfl
@[simp] theorem modelA4_12Const_apply (α β eps : K) (i j k : Fin 4) :
    modelA4_12Const α β eps i j k =
      if i = 0 ∧ j = 3 ∧ k = 2 then α else if i = 1 ∧ j = 3 ∧ k = 2 then eps * β else 0 := by rfl

/-- Even bilinear form on `Fin 4 → K` for `A^4_{12}(α, β, ε)`. -/
def modelA4_12Form (eps : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (modelA4_12Matrix eps)
theorem modelA4_12Form_def (eps : K) :
    modelA4_12Form eps = coordForm (modelA4_12Matrix eps) := by rfl
@[simp] theorem modelA4_12Form_apply (eps : K) (x y : Fin 4 → K) :
    modelA4_12Form eps x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 3 - x 3 * y 2 := by
  simp [modelA4_12Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_{12}(α, β, ε)`. -/
def modelA4_12Mul (α β eps : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_12Const α β eps)
theorem modelA4_12Mul_def (α β eps : K) :
    modelA4_12Mul α β eps = coordMul (modelA4_12Const α β eps) := by rfl
@[simp] theorem modelA4_12Mul_apply (α β eps : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_12Mul α β eps x y k =
      if k = 2 then α * (x 0 * y 3) + eps * β * (x 1 * y 3) else 0 := by
  simp only [modelA4_12Mul, coordMul_apply, Fin.sum_univ_four, modelA4_12Const_apply]
  fin_cases k <;> simp; ring

private lemma modelA4_12Matrix_nd {eps : K} (heps : eps ≠ 0) :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, modelA4_12Matrix eps i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4_12Matrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h0;
      exact (mul_eq_zero.mp (by simpa using h1)).resolve_left heps;
      simpa using neg_eq_zero.mp (by simpa using h3); simpa using h2]

/-- `A^4_{12}(α, β, ε)` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_12 {α β eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_12Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_12Par) 0
      (modelA4_12Form eps) (modelA4_12Mul α β eps) := by
  intro _
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_12Par 0 (modelA4_12Matrix eps)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (modelA4_12Matrix_nd heps_nz),
    isNovikovSuper_coordMul_of_const modelA4_12Par (modelA4_12Const α β eps)
      (fun i j k h ↦ by
        by_cases hj : j = 3
        · subst hj; fin_cases i <;> fin_cases k <;>
            simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢
        · simp [hj])
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        rw [Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp,
          Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp, smul_zero]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_12Par (modelA4_12Matrix eps)
      (modelA4_12Const α β eps) fun i j l ↦ by
        simp only [Fin.sum_univ_four, modelA4_12Const_apply, modelA4_12Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-! #### Model `A^4_{13}(λ, α)` -/

/-- Parity assignment `![0, 0, 1, 1]` for `A^4_{13}(λ, α)` on basis `(e₁, e₂ | e, d)`. -/
def modelA4_13Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4_13Par_def : modelA4_13Par = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4_13Par_zero : modelA4_13Par 0 = 0 := by rfl
@[simp] theorem modelA4_13Par_one : modelA4_13Par 1 = 0 := by rfl
@[simp] theorem modelA4_13Par_two : modelA4_13Par 2 = 1 := by rfl
@[simp] theorem modelA4_13Par_three : modelA4_13Par 3 = 1 := by rfl

/-- Gram matrix `e₁^* ⊙ e₂^* - e^* ⊙ d^*` on basis `(e₁, e₂ | e, d)` for `A^4_{13}(λ, α)`. -/
def modelA4_13Matrix : Matrix (Fin 4) (Fin 4) K := modelA4_10Matrix
theorem modelA4_13Matrix_def (i j : Fin 4) : modelA4_13Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl
@[simp] theorem modelA4_13Matrix_apply (i j : Fin 4) : modelA4_13Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 3 ∧ j = 2 then -1 else 0 := by rfl

/-- Structure constants for `A^4_{13}(λ, α)` on basis `(e₁, e₂ | e, d)`:
`e₂ • d = α e`, `d • d = λ e₁`, `d • e₂ = -λ e`. -/
def modelA4_13Const (lam α : K) (i j k : Fin 4) : K :=
  if i = 1 ∧ j = 3 ∧ k = 2 then α
  else if i = 3 ∧ j = 3 ∧ k = 0 then lam
  else if i = 3 ∧ j = 1 ∧ k = 2 then -lam
  else 0
theorem modelA4_13Const_def (lam α : K) (i j k : Fin 4) : modelA4_13Const lam α i j k =
    if i = 1 ∧ j = 3 ∧ k = 2 then α
    else if i = 3 ∧ j = 3 ∧ k = 0 then lam
    else if i = 3 ∧ j = 1 ∧ k = 2 then -lam
    else 0 := by rfl
@[simp] theorem modelA4_13Const_apply (lam α : K) (i j k : Fin 4) : modelA4_13Const lam α i j k =
    if i = 1 ∧ j = 3 ∧ k = 2 then α
    else if i = 3 ∧ j = 3 ∧ k = 0 then lam
    else if i = 3 ∧ j = 1 ∧ k = 2 then -lam
    else 0 := by rfl

/-- Even bilinear form `e₁^* ⊙ e₂^* - e^* ⊙ d^*` on `Fin 4 → K` for `A^4_{13}(λ, α)`. -/
def modelA4_13Form : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4_13Matrix
theorem modelA4_13Form_def : modelA4_13Form (K := K) = coordForm modelA4_13Matrix := by rfl
@[simp] theorem modelA4_13Form_apply (x y : Fin 4 → K) :
    modelA4_13Form x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 := by
  simp [modelA4_13Form, coordForm_apply, Fin.sum_univ_four]; ring

/-- Multiplication on `Fin 4 → K` for `A^4_{13}(λ, α)`. -/
def modelA4_13Mul (lam α : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_13Const lam α)
theorem modelA4_13Mul_def (lam α : K) :
    modelA4_13Mul lam α = coordMul (modelA4_13Const lam α) := by rfl
@[simp] theorem modelA4_13Mul_apply (lam α : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_13Mul lam α x y k =
      if k = 0 then lam * (x 3 * y 3)
      else if k = 2 then α * (x 1 * y 3) - lam * (x 3 * y 1)
      else 0 := by
  simp only [modelA4_13Mul, coordMul_apply, Fin.sum_univ_four, modelA4_13Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{13}(λ, α)` is an even pseudo-Euclidean Novikov superalgebra for all `λ, α : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_13 (lam α : K) :
    let _ := decompositionCoordGrading (K := K) modelA4_13Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_13Par) 0
      modelA4_13Form (modelA4_13Mul lam α) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_13Par 0 modelA4_13Matrix
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [show (1 : ZMod 2) + 1 = 0 by decide])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4_10Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA4_13Par (modelA4_13Const lam α)
      (fun i j k h ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢)
      (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp)
      (fun i j k m ↦ by
        rw [Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp,
          Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp, smul_zero]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_13Par modelA4_13Matrix
      (modelA4_13Const lam α) fun i j l ↦ by
        simp only [Fin.sum_univ_four, modelA4_13Const_apply, modelA4_13Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

end ModelsDim4

/-! ### Theorem: 4-Dimensional Even Degenerate Classification -/

section TheoremDim4EvenDegenerate

variable {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable [AddCommGroup A] [Module K A] [FiniteDimensional K A]

private noncomputable def isoA4_7 {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] (form : LinearMap.BilinForm K B)
    (D : B →ₗ[K] B) {a α β eps : K} (hdim : Module.finrank K B = 2) (e : Module.Basis (Fin 2) K B)
    (heps : eps = 1 ∨ eps = -1) (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 0)
    (hD0 : D (e 0) = -(eps * a) • e 1) (hD1 : D (e 1) = a • e 0)
    (hf00 : form (e 0) (e 0) = 1) (hf11 : form (e 1) (e 1) = eps)
    (hf01 : form (e 0) (e 1) = 0) (hf10 : form (e 1) (e 0) = 0) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_7Par)
      (evenDoubleExtMul form 0 D 0 (α • e 0 + β • e 1)) (modelA4_7Mul a α β eps)
      (doubleExtForm form 0 0) (modelA4_7Form eps) := by
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtD]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 D 0 (α • e 0 + β • e 1))
    modelA4_7Par (modelA4_7Const a α β eps) (modelA4_7Matrix eps) v
    (by omega) (modelA4_7Matrix_nd heps_nz)
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, Fin.sum_univ_four, hD0, hD1, hf00, hf11, hf01, hf10, mul_comm])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_8OfDiag {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (ξ : B →ₗ[K] B) {a α eps rho : K}
    (hdim : Module.finrank K B = 2) (e : Module.Basis (Fin 2) K B)
    (heps : eps = 1 ∨ eps = -1) (hrho : rho = 1 ∨ rho = -1)
    (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 0) (hξ0 : ξ (e 0) = 0) (hξ1 : ξ (e 1) = a • e 0)
    (hf00 : form (e 0) (e 0) = eps) (hf11 : form (e 1) (e 1) = rho)
    (hf01 : form (e 0) (e 1) = 0) (hf10 : form (e 1) (e 0) = 0) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_8Par)
      (evenDoubleExtMul form 0 0 ξ (α • e 0)) (modelA4_8Mul a α eps)
      (doubleExtForm form 0 0) (modelA4_8Form eps rho) := by
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  have hrho_nz : rho ≠ 0 := by rcases hrho with rfl | rfl <;> simp
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtD]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 0 ξ (α • e 0))
    modelA4_8Par (modelA4_8Const a α eps) (modelA4_8Matrix eps rho) v
    (by omega) (modelA4_8Matrix_nd heps_nz hrho_nz)
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, hξ0, hξ1, hf00, hf01])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_9 {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] (form : LinearMap.BilinForm K B)
    (ξ : B →ₗ[K] B) {a α : K} (hdim : Module.finrank K B = 2) (e : Module.Basis (Fin 2) K B)
    (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 0) (hξ0 : ξ (e 0) = 0) (hξ1 : ξ (e 1) = a • e 0)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = 1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_9Par)
      (evenDoubleExtMul form 0 0 ξ (α • e 0)) (modelA4_9Mul a α)
      (doubleExtForm form 0 0) modelA4_9Form := by
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtD]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 0 ξ (α • e 0))
    modelA4_9Par (modelA4_9Const a α) modelA4_9Matrix v (by omega) modelA4_9Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, hξ0, hξ1, hf00, hf01])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_10 {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] (form : LinearMap.BilinForm K B)
    (D : B →ₗ[K] B) {a : K} (hdim : Module.finrank K B = 2) (e : Module.Basis (Fin 2) K B)
    (h0 : e 0 ∈ ℬ 1) (h1 : e 1 ∈ ℬ 1) (hD0 : D (e 0) = a • e 0) (hD1 : D (e 1) = (-a) • e 1)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = -1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_10Par)
      (evenDoubleExtMul form 0 D 0 0) (modelA4_10Mul a)
      (doubleExtForm form 0 0) modelA4_10Form := by
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtD, doubleExtInlB (e 0), doubleExtInlB (e 1)]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 D 0 0)
    modelA4_10Par (modelA4_10Const a) modelA4_10Matrix v (by omega) modelA4_10Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hD0, hD1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_12OfNilp {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (D : B →ₗ[K] B) {b im : K} (hdim : Module.finrank K B = 2)
    (e : Module.Basis (Fin 2) K B) (him : im * im = -1)
    (h0 : e 0 ∈ ℬ 1) (h1 : e 1 ∈ ℬ 1) (hD0 : D (e 0) = 0) (hD1 : D (e 1) = b • e 0)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = -1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_12Par)
      (evenDoubleExtMul form 0 D 0 0) (modelA4_12Mul b (-(im * b)) 1)
      (doubleExtForm form 0 0) (modelA4_12Form 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let u₁ : K × B × K := (2⁻¹ : K) • doubleExtE + doubleExtD
  let u₂ : K × B × K := im • ((2⁻¹ : K) • doubleExtE - doubleExtD)
  let v : Fin 4 → K × B × K := ![u₁, u₂, doubleExtInlB (e 0), doubleExtInlB (e 1)]
  have hu₁ : u₁ ∈ doubleExtGrading ℬ 0 0 0 :=
    add_mem (Submodule.smul_mem _ _ (doubleExtE_mem _ 0 0)) (doubleExtD_mem _ 0 0)
  have hu₂ : u₂ ∈ doubleExtGrading ℬ 0 0 0 :=
    Submodule.smul_mem _ _
      (sub_mem (Submodule.smul_mem _ _ (doubleExtE_mem _ 0 0)) (doubleExtD_mem _ 0 0))
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 D 0 0)
    modelA4_12Par (modelA4_12Const b (-(im * b)) 1) (modelA4_12Matrix 1) v
    (by omega) (modelA4_12Matrix_nd one_ne_zero)
    (fun k ↦ by fin_cases k <;> simp [v, hu₁, hu₂, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, u₁, u₂, hD0, hD1, smul_smul, mul_comm])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [v, u₁, u₂, hf00, hf11, hf01, hf10]
      · field_simp [h2]; ring
      · field_simp [h2]; linear_combination -2 * him)

private noncomputable def isoA4_11 {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] (form : LinearMap.BilinForm K B)
    (D ξ : B →ₗ[K] B) {a : K} (hdim : Module.finrank K B = 2) (e : Module.Basis (Fin 2) K B)
    (h0 : e 0 ∈ ℬ 1) (h1 : e 1 ∈ ℬ 1) (hξ0 : ξ (e 0) = 0) (hξ1 : ξ (e 1) = a • e 0)
    (hD0 : D (e 0) = 0) (hD1 : D (e 1) = 0)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = -1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_11Par)
      (evenDoubleExtMul form 0 D ξ 0) (modelA4_11Mul a)
      (doubleExtForm form 0 0) modelA4_11Form := by
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtD, doubleExtInlB (e 0), doubleExtInlB (e 1)]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 D ξ 0)
    modelA4_11Par (modelA4_11Const a) modelA4_11Matrix v (by omega) modelA4_10Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, hξ0, hξ1, hD0, hD1, hf00, hf01])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_13OfEven {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) (D ξ : B →ₗ[K] B) {a b : K} (hdim : Module.finrank K B = 2)
    (e : Module.Basis (Fin 2) K B) (h0 : e 0 ∈ ℬ 1) (h1 : e 1 ∈ ℬ 1)
    (hξ0 : ξ (e 0) = 0) (hξ1 : ξ (e 1) = a • e 0) (hD0 : D (e 0) = 0) (hD1 : D (e 1) = b • e 0)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = -1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 0 0) (coordGrading modelA4_13Par)
      (evenDoubleExtMul form 0 D ξ 0) (modelA4_13Mul (-a) b)
      (doubleExtForm form 0 0) modelA4_13Form := by
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtD, doubleExtInlB (e 0), doubleExtInlB (e 1)]
  exact isoDoubleExtOfTuple ℬ 0 0 form (evenDoubleExtMul form 0 D ξ 0)
    modelA4_13Par (modelA4_13Const (-a) b) modelA4_13Matrix v (by omega) modelA4_10Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, hξ0, hξ1, hD0, hD1, hf00, hf01])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_12OfOdd {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) {α β eps : K} (hdim : Module.finrank K B = 2)
    (e : Module.Basis (Fin 2) K B) (heps : eps = 1 ∨ eps = -1) (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 0)
    (hf00 : form (e 0) (e 0) = 1) (hf11 : form (e 1) (e 1) = eps)
    (hf01 : form (e 0) (e 1) = 0) (hf10 : form (e 1) (e 0) = 0) :
    PseudoEuclideanIso (doubleExtGrading ℬ 1 1) (coordGrading modelA4_12Par)
      (oddDoubleExtEvenMul ℬ form 0 0 0 0 (α • e 0 + β • e 1)) (modelA4_12Mul α β eps)
      (doubleExtForm form 1 1) (modelA4_12Form eps) := by
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  let v : Fin 4 → K × B × K := ![doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtE, doubleExtD]
  exact isoDoubleExtOfTuple ℬ 1 1 form (oddDoubleExtEvenMul ℬ form 0 0 0 0 (α • e 0 + β • e 1))
    modelA4_12Par (modelA4_12Const α β eps) (modelA4_12Matrix eps) v
    (by omega) (modelA4_12Matrix_nd heps_nz)
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [v, doubleExtE_def, hf00, hf11, hf01, hf10, mul_comm])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

private noncomputable def isoA4_13OfOdd {B : Type*} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    (form : LinearMap.BilinForm K B) {lam α : K} (hdim : Module.finrank K B = 2)
    (e : Module.Basis (Fin 2) K B) (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 0)
    (hf00 : form (e 0) (e 0) = 0) (hf11 : form (e 1) (e 1) = 0)
    (hf01 : form (e 0) (e 1) = 1) (hf10 : form (e 1) (e 0) = 1) :
    PseudoEuclideanIso (doubleExtGrading ℬ 1 1) (coordGrading modelA4_13Par)
      (oddDoubleExtEvenMul ℬ form 0 0 0 (lam • e 0) (α • e 0)) (modelA4_13Mul lam α)
      (doubleExtForm form 1 1) modelA4_13Form := by
  let v : Fin 4 → K × B × K := ![doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtE, doubleExtD]
  exact isoDoubleExtOfTuple ℬ 1 1 form (oddDoubleExtEvenMul ℬ form 0 0 0 (lam • e 0) (α • e 0))
    modelA4_13Par (modelA4_13Const lam α) modelA4_13Matrix v (by omega) modelA4_10Matrix_nd
    (fun k ↦ by fin_cases k <;> simp [v, h0, h1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, doubleExtE_def, hf00, hf01])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10])

/-- Classification of 4-dimensional even pseudo-Euclidean Novikov superalgebras whose square
`A • A` is degenerate: every such superalgebra is pseudo-Euclidean isomorphic to one of the seven
families `A^4_7(a, α, β, ε)` (`ε = ±1`), `A^4_8(a, α, ε, ρ)` (`a ≠ 0`, `ε, ρ = ±1`),
`A^4_9(a, α)` (`a ≠ 0`), `A^4_{10}(a)`, `A^4_{11}(a)` (`a ≠ 0`), `A^4_{12}(α, β, ε)` (`ε = ±1`),
or `A^4_{13}(λ, α)` (`λ ≠ 0`). -/
theorem theorem_dim4_even_degenerate {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 4)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    (∃ a α β eps : K, (eps = 1 ∨ eps = -1) ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_7Par)
          mul (modelA4_7Mul a α β eps) B (modelA4_7Form eps))) ∨
      (∃ a α eps rho : K, a ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧ (rho = 1 ∨ rho = -1) ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_8Par)
          mul (modelA4_8Mul a α eps) B (modelA4_8Form eps rho))) ∨
      (∃ a α : K, a ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_9Par)
          mul (modelA4_9Mul a α) B modelA4_9Form)) ∨
      (∃ a : K,
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_10Par)
          mul (modelA4_10Mul a) B modelA4_10Form)) ∨
      (∃ a : K, a ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_11Par)
          mul (modelA4_11Mul a) B modelA4_11Form)) ∨
      (∃ α β eps : K, (eps = 1 ∨ eps = -1) ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_12Par)
          mul (modelA4_12Mul α β eps) B (modelA4_12Form eps))) ∨
      (∃ lam α : K, lam ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_13Par)
          mul (modelA4_13Mul lam α) B modelA4_13Form)) := by
  obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hcases⟩ := theorem_central hPN hdeg
  let _ := decompositionSubGrading 𝒜 hgr
  have hdimB : Module.finrank K 𝔅 = 2 := by omega
  have hmulB : mulB = 0 := mul_eq_zero_of_even_finrank_two hPN_B hdimB
  have hPE_B := ((isPseudoEuclideanNovikovSuper_iff _).mp hPN_B).1
  subst hmulB
  rcases hcases with ⟨D, ξ, b₀, hAdm, ⟨hiso⟩⟩ | ⟨D, ξ, b₀, c₀, hAdm, ⟨hiso⟩⟩
  · rcases (prop_solutioneven_even hPE_B hdimB).mp hAdm with
      ⟨e, ⟨h0, h1, hcase⟩ | ⟨h0, h1, hf00, hf11, hf01, hf10, rfl, hcase⟩⟩
    · rcases hcase with
        ⟨a, α, β, eps, heps, rfl, hD0, hD1, rfl, hf00, hf11, hf01, hf10⟩ |
        ⟨a, α, ha, hξ0, hξ1, rfl, rfl, hfm⟩
      · exact Or.inl ⟨a, α, β, eps, heps,
          ⟨hiso.trans (isoA4_7 (subGrading 𝒜 𝔅) (B.restrict 𝔅) D hdimB e heps
            h0 h1 hD0 hD1 hf00 hf11 hf01 hf10)⟩⟩
      · rcases hfm with
          ⟨hf00, hf11, hf01, hf10⟩ | ⟨hf00, hf11, hf01, hf10⟩ |
          ⟨hf00, hf11, hf01, hf10⟩ | ⟨hf00, hf11, hf01, hf10⟩
        · exact Or.inr <| Or.inl ⟨a, α, 1, 1, ha, Or.inl rfl, Or.inl rfl,
            ⟨hiso.trans (isoA4_8OfDiag (subGrading 𝒜 𝔅) (B.restrict 𝔅) ξ hdimB e
              (Or.inl rfl) (Or.inl rfl) h0 h1 hξ0 hξ1 hf00 hf11 hf01 hf10)⟩⟩
        · exact Or.inr <| Or.inl ⟨a, α, -1, 1, ha, Or.inr rfl, Or.inl rfl,
            ⟨hiso.trans (isoA4_8OfDiag (subGrading 𝒜 𝔅) (B.restrict 𝔅) ξ hdimB e
              (Or.inr rfl) (Or.inl rfl) h0 h1 hξ0 hξ1 hf00 hf11 hf01 hf10)⟩⟩
        · exact Or.inr <| Or.inl ⟨a, α, 1, -1, ha, Or.inl rfl, Or.inr rfl,
            ⟨hiso.trans (isoA4_8OfDiag (subGrading 𝒜 𝔅) (B.restrict 𝔅) ξ hdimB e
              (Or.inl rfl) (Or.inr rfl) h0 h1 hξ0 hξ1 hf00 hf11 hf01 hf10)⟩⟩
        · exact Or.inr <| Or.inr <| Or.inl ⟨a, α, ha,
            ⟨hiso.trans (isoA4_9 (subGrading 𝒜 𝔅) (B.restrict 𝔅) ξ hdimB e
              h0 h1 hξ0 hξ1 hf00 hf11 hf01 hf10)⟩⟩
    · rcases hcase with ⟨rfl, ⟨a, hD0, hD1⟩ | ⟨b, _, hD0, hD1⟩⟩ | ⟨a, b, ha, hξ0, hξ1, hD0, hD1⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a,
          ⟨hiso.trans (isoA4_10 (subGrading 𝒜 𝔅) (B.restrict 𝔅) D hdimB e
            h0 h1 hD0 hD1 hf00 hf11 hf01 hf10)⟩⟩
      · obtain ⟨im, him⟩ := (isSquare_iff_exists_sq (-1 : K)).mp (IsAlgClosed.isSquare _)
        have him2 : im * im = -1 := by simpa [sq] using him.symm
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨b, -(im * b), 1, Or.inl rfl,
            ⟨hiso.trans (isoA4_12OfNilp (subGrading 𝒜 𝔅) (B.restrict 𝔅) D hdimB e him2
              h0 h1 hD0 hD1 hf00 hf11 hf01 hf10)⟩⟩
      · by_cases hb : b = 0
        · subst hb
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a, ha,
            ⟨hiso.trans (isoA4_11 (subGrading 𝒜 𝔅) (B.restrict 𝔅) D ξ hdimB e
              h0 h1 hξ0 hξ1 hD0 (by simpa using hD1) hf00 hf11 hf01 hf10)⟩⟩
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨-a, b, neg_ne_zero.mpr ha,
              ⟨hiso.trans (isoA4_13OfEven (subGrading 𝒜 𝔅) (B.restrict 𝔅) D ξ hdimB e
                h0 h1 hξ0 hξ1 hD0 hD1 hf00 hf11 hf01 hf10)⟩⟩
  · rcases (prop_solutioneven_odd hPE_B hdimB).mp hAdm with
      ⟨e, rfl, rfl, ⟨h0, h1, hcase⟩ | ⟨_, _, rfl, rfl, _, _, _, _⟩⟩
    · rcases hcase with
        ⟨α, β, eps, heps, rfl, rfl, hf00, hf11, hf01, hf10⟩ |
        ⟨lam, α, hlam, rfl, rfl, hf00, hf11, hf01, hf10⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨α, β, eps, heps,
            ⟨hiso.trans (isoA4_12OfOdd (subGrading 𝒜 𝔅) (B.restrict 𝔅) hdimB e heps
              h0 h1 hf00 hf11 hf01 hf10)⟩⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨lam, α, hlam,
            ⟨hiso.trans (isoA4_13OfOdd (subGrading 𝒜 𝔅) (B.restrict 𝔅) hdimB e
              h0 h1 hf00 hf11 hf01 hf10)⟩⟩
    · exfalso
      exact mul_ne_zero_of_iso_of_deg hdeg hiso (by ext x y <;> simp)

end TheoremDim4EvenDegenerate

end Papers.arxiv_2605_20775
