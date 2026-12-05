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
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Section 6.2 (Part 3): Odd 4-Dimensional Classification

Coordinate models `A^4_{14}`–`A^4_{19}` on `Fin 4 → K` with odd `(2|2)` bilinear form and the
classification of 4-dimensional odd pseudo-Euclidean Novikov superalgebras (Section 6.2, Theorem
at lines 3967–4023) from Saïd Benayadi, Sofiane Bouarroudj, and Hamza El Ouali, *Pseudo-Euclidean
Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`).

## Main declarations

- Shared `(2|2)` odd superspace form: `modelA4OddDegPar`, `modelA4OddDegMatrix`,
  `modelA4OddDegForm`, `isPseudoEuclideanSuperspace_modelA4OddDegForm`.
- Coordinate models and validity:
  - `modelA4_14Const`, `modelA4_14Mul`, `isPseudoEuclideanNovikovSuper_modelA4_14`
  - `modelA4_15Const`, `modelA4_15Mul`, `isPseudoEuclideanNovikovSuper_modelA4_15`
  - `modelA4_16Const`, `modelA4_16Mul`, `isPseudoEuclideanNovikovSuper_modelA4_16`
  - `modelA4_17Const`, `modelA4_17Mul`, `isPseudoEuclideanNovikovSuper_modelA4_17`
  - `modelA4_18Const`, `modelA4_18Mul`, `isPseudoEuclideanNovikovSuper_modelA4_18`
  - `modelA4_19Const`, `modelA4_19Mul`, `isPseudoEuclideanNovikovSuper_modelA4_19`
- Classification theorems: `theorem_dim4_odd_degenerate`, `theorem_dim4_odd`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 6.2:
  Theorem (lines 3967–4023).

## Formalization Notes

None (the repaired nilpotent `D` families in Proposition `\ref{solutioneven1}`(ii) and the central
scalar `μ` in repaired Theorem `\ref{central1}` / `\ref{double-ex4}` reduce via graded isometric
changes of basis to the same six families `A^4_{14}`–`A^4_{19}`).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Shared `(2|2)` odd superspace form and coordinate models `A^4_{14}`–`A^4_{19}` -/

section OddDegModels

variable {K : Type*} [Field K]

/-- Parity assignment `![0, 0, 1, 1]` for the 4-dimensional odd models `A^4_{14}`–`A^4_{19}`. -/
def modelA4OddDegPar : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4OddDegPar_def : modelA4OddDegPar = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4OddDegPar_zero : modelA4OddDegPar 0 = 0 := by rfl
@[simp] theorem modelA4OddDegPar_one : modelA4OddDegPar 1 = 0 := by rfl
@[simp] theorem modelA4OddDegPar_two : modelA4OddDegPar 2 = 1 := by rfl
@[simp] theorem modelA4OddDegPar_three : modelA4OddDegPar 3 = 1 := by rfl

/-- Odd Gram matrix `B 0 3 = B 3 0 = B 1 2 = B 2 1 = 1` shared by `A^4_{14}`–`A^4_{19}`. -/
def modelA4OddDegMatrix : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
theorem modelA4OddDegMatrix_def (i j : Fin 4) : modelA4OddDegMatrix (K := K) i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  rfl
@[simp] theorem modelA4OddDegMatrix_apply (i j : Fin 4) : modelA4OddDegMatrix (K := K) i j =
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  rfl

private lemma modelA4OddDegMatrix_nd :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, (modelA4OddDegMatrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, modelA4OddDegMatrix_apply] at h0 h1 h2 h3
    fin_cases k <;> [simpa using h3; simpa using h2; simpa using h1; simpa using h0]

/-- Shared odd bilinear form `⟨0, 3⟩ = ⟨3, 0⟩ = ⟨1, 2⟩ = ⟨2, 1⟩ = 1` on `Fin 4 → K`. -/
def modelA4OddDegForm : LinearMap.BilinForm K (Fin 4 → K) := coordForm modelA4OddDegMatrix
theorem modelA4OddDegForm_def :
    modelA4OddDegForm (K := K) = coordForm modelA4OddDegMatrix := by rfl
@[simp] theorem modelA4OddDegForm_apply (x y : Fin 4 → K) :
    modelA4OddDegForm x y = x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  simp [modelA4OddDegForm, coordForm_apply, Fin.sum_univ_four]

/-- `modelA4OddDegForm` is an odd pseudo-Euclidean superspace form on `(Fin 4 → K, ![0, 0, 1, 1])`.
-/
theorem isPseudoEuclideanSuperspace_modelA4OddDegForm :
    IsPseudoEuclideanSuperspace (coordGrading (K := K) modelA4OddDegPar) 1 modelA4OddDegForm :=
  isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4OddDegPar 1 modelA4OddDegMatrix
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA4OddDegMatrix_nd

private lemma isPseudoEuclideanNovikovSuper_oddDeg_of_const (c : Fin 4 → Fin 4 → Fin 4 → K)
    (hpar : ∀ i j k, modelA4OddDegPar k ≠ modelA4OddDegPar i + modelA4OddDegPar j → c i j k = 0)
    (hprod0 : ∀ i j k m, ∑ r, c i j r * c r k m = 0)
    (hcomm : ∀ i j k m, ∑ r, c j k r * c i r m =
      koszulSign (modelA4OddDegPar i) (modelA4OddDegPar j) • ∑ r, c i k r * c j r m)
    (hskew : ∀ i j l, ∑ k, c i j k * modelA4OddDegMatrix k l =
      -(koszulSign (modelA4OddDegPar i) (modelA4OddDegPar j) •
        ∑ k, modelA4OddDegMatrix j k * c i l k)) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (coordMul c) := by
  intro _
  exact (isPseudoEuclideanNovikovSuper_iff _).mpr
    ⟨isPseudoEuclideanSuperspace_modelA4OddDegForm,
     isNovikovSuper_coordMul_of_const modelA4OddDegPar c hpar hprod0 hcomm,
     isLeftMulSkew_coordForm_coordMul_of_const modelA4OddDegPar modelA4OddDegMatrix c hskew⟩

private lemma isPseudoEuclideanNovikovSuper_oddDeg_of_nil2 (c : Fin 4 → Fin 4 → Fin 4 → K)
    (hpar : ∀ i j k, modelA4OddDegPar k ≠ modelA4OddDegPar i + modelA4OddDegPar j → c i j k = 0)
    (hl : ∀ r, (∀ i j, c i j r = 0) ∨ (∀ k m, c r k m = 0))
    (hr : ∀ r, (∀ j k, c j k r = 0) ∨ (∀ i m, c i r m = 0))
    (hskew : ∀ i j l, ∑ k, c i j k * modelA4OddDegMatrix k l =
      -(koszulSign (modelA4OddDegPar i) (modelA4OddDegPar j) •
        ∑ k, modelA4OddDegMatrix j k * c i l k)) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (coordMul c) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_const c hpar
    (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by
      rcases hl r with h | h <;> simp [h])
    (fun i j k m ↦ by
      have hz : ∀ a b c' d', ∑ r, c a b r * c c' r d' = 0 := fun a b c' d' ↦
        Finset.sum_eq_zero fun r _ ↦ by rcases hr r with h | h <;> simp [h]
      rw [hz, hz, smul_zero])
    hskew

private lemma isPseudoEuclideanNovikovSuper_oddDeg_of_oddSq (c : Fin 4 → Fin 4 → Fin 4 → K)
    (hodd : ∀ i j k, (i.val < 2 ∨ j.val < 2 ∨ 2 ≤ k.val) → c i j k = 0)
    (hskew : ∀ i j l, ∑ k, c i j k * modelA4OddDegMatrix k l =
      -(koszulSign (modelA4OddDegPar i) (modelA4OddDegPar j) •
        ∑ k, modelA4OddDegMatrix j k * c i l k)) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (coordMul c) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_nil2 c
    (fun i j k h ↦ by
      by_cases hi : i.val < 2
      · exact hodd i j k (Or.inl hi)
      · by_cases hj : j.val < 2
        · exact hodd i j k (Or.inr (Or.inl hj))
        · by_cases hk : 2 ≤ k.val
          · exact hodd i j k (Or.inr (Or.inr hk))
          · exfalso; fin_cases i <;> fin_cases j <;> fin_cases k <;>
              simp [show (1 : ZMod 2) + 1 = 0 by decide] at hi hj hk h)
    (fun r ↦ by
      by_cases hr : r.val < 2
      · exact Or.inr fun k m ↦ hodd r k m (Or.inl hr)
      · exact Or.inl fun i j ↦ hodd i j r (Or.inr (Or.inr (Nat.not_lt.mp hr))))
    (fun r ↦ by
      by_cases hr : r.val < 2
      · exact Or.inr fun i m ↦ hodd i r m (Or.inr (Or.inl hr))
      · exact Or.inl fun j k ↦ hodd j k r (Or.inr (Or.inr (Nat.not_lt.mp hr))))
    hskew

/-! #### Model `A^4_{14}(a, α)` -/

/-- Structure constants for `A^4_{14}(a, α)` in basis `(d, e₁ | f₁, e)`:
`d • e₁ = a e₁`, `d • f₁ = -a f₁ - α e`, `d • d = α e₁`. -/
def modelA4_14Const (a α : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 0 ∧ k = 1 then α
  else if i = 0 ∧ j = 1 ∧ k = 1 then a
  else if i = 0 ∧ j = 2 ∧ k = 2 then -a
  else if i = 0 ∧ j = 2 ∧ k = 3 then -α
  else 0
theorem modelA4_14Const_def (a α : K) (i j k : Fin 4) : modelA4_14Const a α i j k =
    if i = 0 ∧ j = 0 ∧ k = 1 then α
    else if i = 0 ∧ j = 1 ∧ k = 1 then a
    else if i = 0 ∧ j = 2 ∧ k = 2 then -a
    else if i = 0 ∧ j = 2 ∧ k = 3 then -α
    else 0 := by rfl
@[simp] theorem modelA4_14Const_apply (a α : K) (i j k : Fin 4) : modelA4_14Const a α i j k =
    if i = 0 ∧ j = 0 ∧ k = 1 then α
    else if i = 0 ∧ j = 1 ∧ k = 1 then a
    else if i = 0 ∧ j = 2 ∧ k = 2 then -a
    else if i = 0 ∧ j = 2 ∧ k = 3 then -α
    else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{14}(a, α)`. -/
def modelA4_14Mul (a α : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_14Const a α)
theorem modelA4_14Mul_def (a α : K) : modelA4_14Mul a α = coordMul (modelA4_14Const a α) := by rfl
@[simp] theorem modelA4_14Mul_apply (a α : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_14Mul a α x y k =
      if k = 1 then α * (x 0 * y 0) + a * (x 0 * y 1)
      else if k = 2 then -a * (x 0 * y 2)
      else if k = 3 then -α * (x 0 * y 2)
      else 0 := by
  simp only [modelA4_14Mul, coordMul_apply, Fin.sum_univ_four, modelA4_14Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{14}(a, α)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_14 (a α : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_14Mul a α) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_const (modelA4_14Const a α)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
    (fun i j k m ↦ Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr])
    (fun i j k m ↦ by
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi hj; simp
        · simp [hj]
      · simp [hi])
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_14Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

/-! #### Model `A^4_{15}(α, β)` -/

/-- Structure constants for `A^4_{15}(α, β)` in basis `(e, e₁ | f₁, d)`:
`d • f₁ = α e`, `f₁ • d = β e`, `d • d = α e₁`. -/
def modelA4_15Const (α β : K) (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 2 ∧ k = 0 then α
  else if i = 2 ∧ j = 3 ∧ k = 0 then β
  else if i = 3 ∧ j = 3 ∧ k = 1 then α
  else 0
theorem modelA4_15Const_def (α β : K) (i j k : Fin 4) : modelA4_15Const α β i j k =
    if i = 3 ∧ j = 2 ∧ k = 0 then α
    else if i = 2 ∧ j = 3 ∧ k = 0 then β
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl
@[simp] theorem modelA4_15Const_apply (α β : K) (i j k : Fin 4) : modelA4_15Const α β i j k =
    if i = 3 ∧ j = 2 ∧ k = 0 then α
    else if i = 2 ∧ j = 3 ∧ k = 0 then β
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{15}(α, β)`. -/
def modelA4_15Mul (α β : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_15Const α β)
theorem modelA4_15Mul_def (α β : K) : modelA4_15Mul α β = coordMul (modelA4_15Const α β) := by rfl
@[simp] theorem modelA4_15Mul_apply (α β : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_15Mul α β x y k =
      if k = 0 then α * (x 3 * y 2) + β * (x 2 * y 3)
      else if k = 1 then α * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_15Mul, coordMul_apply, Fin.sum_univ_four, modelA4_15Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{15}(α, β)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_15 (α β : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_15Mul α β) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_oddSq (modelA4_15Const α β)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_15Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

/-! #### Model `A^4_{16}(a)` -/

/-- Structure constants for `A^4_{16}(a)` in basis `(e, e₁ | f₁, d)`:
`e₁ • d = a f₁`, `e₁ • e₁ = -a e`. -/
def modelA4_16Const (a : K) (i j k : Fin 4) : K :=
  if i = 1 ∧ j = 3 ∧ k = 2 then a
  else if i = 1 ∧ j = 1 ∧ k = 0 then -a
  else 0
theorem modelA4_16Const_def (a : K) (i j k : Fin 4) : modelA4_16Const a i j k =
    if i = 1 ∧ j = 3 ∧ k = 2 then a
    else if i = 1 ∧ j = 1 ∧ k = 0 then -a
    else 0 := by rfl
@[simp] theorem modelA4_16Const_apply (a : K) (i j k : Fin 4) : modelA4_16Const a i j k =
    if i = 1 ∧ j = 3 ∧ k = 2 then a
    else if i = 1 ∧ j = 1 ∧ k = 0 then -a
    else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{16}(a)`. -/
def modelA4_16Mul (a : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_16Const a)
theorem modelA4_16Mul_def (a : K) : modelA4_16Mul a = coordMul (modelA4_16Const a) := by rfl
@[simp] theorem modelA4_16Mul_apply (a : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_16Mul a x y k =
      if k = 0 then -a * (x 1 * y 1)
      else if k = 2 then a * (x 1 * y 3)
      else 0 := by
  simp only [modelA4_16Mul, coordMul_apply, Fin.sum_univ_four, modelA4_16Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{16}(a)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_16 (a : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_16Mul a) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_nil2 (modelA4_16Const a)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
    (fun r ↦ by fin_cases r <;> [exact Or.inr (fun _ _ ↦ by simp);
      exact Or.inl (fun _ _ ↦ by simp); exact Or.inr (fun _ _ ↦ by simp);
      exact Or.inl (fun _ _ ↦ by simp)])
    (fun r ↦ by fin_cases r <;> [exact Or.inr (fun _ _ ↦ by simp);
      exact Or.inl (fun _ _ ↦ by simp); exact Or.inr (fun _ _ ↦ by simp);
      exact Or.inl (fun _ _ ↦ by simp)])
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_16Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

/-! #### Model `A^4_{17}(a, α, β)` -/

/-- Structure constants for `A^4_{17}(a, α, β)` in basis `(e, e₁ | f₁, d)`:
`d • f₁ = α e`, `f₁ • d = a e₁ + β e`, `f₁ • f₁ = a e`, `d • d = α e₁`. -/
def modelA4_17Const (a α β : K) (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 2 ∧ k = 0 then α
  else if i = 2 ∧ j = 3 ∧ k = 1 then a
  else if i = 2 ∧ j = 3 ∧ k = 0 then β
  else if i = 2 ∧ j = 2 ∧ k = 0 then a
  else if i = 3 ∧ j = 3 ∧ k = 1 then α
  else 0
theorem modelA4_17Const_def (a α β : K) (i j k : Fin 4) : modelA4_17Const a α β i j k =
    if i = 3 ∧ j = 2 ∧ k = 0 then α
    else if i = 2 ∧ j = 3 ∧ k = 1 then a
    else if i = 2 ∧ j = 3 ∧ k = 0 then β
    else if i = 2 ∧ j = 2 ∧ k = 0 then a
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl
@[simp] theorem modelA4_17Const_apply (a α β : K) (i j k : Fin 4) : modelA4_17Const a α β i j k =
    if i = 3 ∧ j = 2 ∧ k = 0 then α
    else if i = 2 ∧ j = 3 ∧ k = 1 then a
    else if i = 2 ∧ j = 3 ∧ k = 0 then β
    else if i = 2 ∧ j = 2 ∧ k = 0 then a
    else if i = 3 ∧ j = 3 ∧ k = 1 then α
    else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{17}(a, α, β)`. -/
def modelA4_17Mul (a α β : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_17Const a α β)
theorem modelA4_17Mul_def (a α β : K) :
    modelA4_17Mul a α β = coordMul (modelA4_17Const a α β) := by rfl
@[simp] theorem modelA4_17Mul_apply (a α β : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_17Mul a α β x y k =
      if k = 0 then α * (x 3 * y 2) + β * (x 2 * y 3) + a * (x 2 * y 2)
      else if k = 1 then a * (x 2 * y 3) + α * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_17Mul, coordMul_apply, Fin.sum_univ_four, modelA4_17Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{17}(a, α, β)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_17 (a α β : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_17Mul a α β) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_oddSq (modelA4_17Const a α β)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_17Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

/-! #### Model `A^4_{18}(α, β)` -/

/-- Structure constants for `A^4_{18}(α, β)` in basis `(d, e₁ | f₁, e)`:
`d • f₁ = -β e`, `f₁ • f₁ = α e₁`, `d • d = β e₁`. -/
def modelA4_18Const (α β : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 2 ∧ k = 3 then -β
  else if i = 2 ∧ j = 2 ∧ k = 1 then α
  else if i = 0 ∧ j = 0 ∧ k = 1 then β
  else 0
theorem modelA4_18Const_def (α β : K) (i j k : Fin 4) : modelA4_18Const α β i j k =
    if i = 0 ∧ j = 2 ∧ k = 3 then -β
    else if i = 2 ∧ j = 2 ∧ k = 1 then α
    else if i = 0 ∧ j = 0 ∧ k = 1 then β
    else 0 := by rfl
@[simp] theorem modelA4_18Const_apply (α β : K) (i j k : Fin 4) : modelA4_18Const α β i j k =
    if i = 0 ∧ j = 2 ∧ k = 3 then -β
    else if i = 2 ∧ j = 2 ∧ k = 1 then α
    else if i = 0 ∧ j = 0 ∧ k = 1 then β
    else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{18}(α, β)`. -/
def modelA4_18Mul (α β : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_18Const α β)
theorem modelA4_18Mul_def (α β : K) : modelA4_18Mul α β = coordMul (modelA4_18Const α β) := by rfl
@[simp] theorem modelA4_18Mul_apply (α β : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_18Mul α β x y k =
      if k = 1 then α * (x 2 * y 2) + β * (x 0 * y 0)
      else if k = 3 then -β * (x 0 * y 2)
      else 0 := by
  simp only [modelA4_18Mul, coordMul_apply, Fin.sum_univ_four, modelA4_18Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{18}(α, β)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_18 (α β : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_18Mul α β) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_nil2 (modelA4_18Const α β)
    (fun i j k h ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢)
    (fun r ↦ by fin_cases r <;> [exact Or.inl (fun _ _ ↦ by simp);
      exact Or.inr (fun _ _ ↦ by simp); exact Or.inl (fun _ _ ↦ by simp);
      exact Or.inr (fun _ _ ↦ by simp)])
    (fun r ↦ by fin_cases r <;> [exact Or.inl (fun _ _ ↦ by simp);
      exact Or.inr (fun _ _ ↦ by simp); exact Or.inl (fun _ _ ↦ by simp);
      exact Or.inr (fun _ _ ↦ by simp)])
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_18Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

/-! #### Model `A^4_{19}(α, a, b, β, λ)` -/

/-- Structure constants for `A^4_{19}(α, a, b, β, λ)` in basis `(e, e₁ | f₁, d)`:
`d • f₁ = b e₁ + β e`, `f₁ • d = a e₁ + λ e`, `f₁ • f₁ = α e₁ + a e`, `d • d = β e₁`. -/
def modelA4_19Const (α a b β lam : K) (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 2 ∧ k = 1 then b
  else if i = 3 ∧ j = 2 ∧ k = 0 then β
  else if i = 2 ∧ j = 3 ∧ k = 1 then a
  else if i = 2 ∧ j = 3 ∧ k = 0 then lam
  else if i = 2 ∧ j = 2 ∧ k = 1 then α
  else if i = 2 ∧ j = 2 ∧ k = 0 then a
  else if i = 3 ∧ j = 3 ∧ k = 1 then β
  else 0
theorem modelA4_19Const_def (α a b β lam : K) (i j k : Fin 4) :
    modelA4_19Const α a b β lam i j k =
      if i = 3 ∧ j = 2 ∧ k = 1 then b
      else if i = 3 ∧ j = 2 ∧ k = 0 then β
      else if i = 2 ∧ j = 3 ∧ k = 1 then a
      else if i = 2 ∧ j = 3 ∧ k = 0 then lam
      else if i = 2 ∧ j = 2 ∧ k = 1 then α
      else if i = 2 ∧ j = 2 ∧ k = 0 then a
      else if i = 3 ∧ j = 3 ∧ k = 1 then β
      else 0 := by rfl
@[simp] theorem modelA4_19Const_apply (α a b β lam : K) (i j k : Fin 4) :
    modelA4_19Const α a b β lam i j k =
      if i = 3 ∧ j = 2 ∧ k = 1 then b
      else if i = 3 ∧ j = 2 ∧ k = 0 then β
      else if i = 2 ∧ j = 3 ∧ k = 1 then a
      else if i = 2 ∧ j = 3 ∧ k = 0 then lam
      else if i = 2 ∧ j = 2 ∧ k = 1 then α
      else if i = 2 ∧ j = 2 ∧ k = 0 then a
      else if i = 3 ∧ j = 3 ∧ k = 1 then β
      else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_{19}(α, a, b, β, λ)`. -/
def modelA4_19Mul (α a b β lam : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_19Const α a b β lam)
theorem modelA4_19Mul_def (α a b β lam : K) :
    modelA4_19Mul α a b β lam = coordMul (modelA4_19Const α a b β lam) := by rfl
@[simp] theorem modelA4_19Mul_apply (α a b β lam : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_19Mul α a b β lam x y k =
      if k = 0 then β * (x 3 * y 2) + lam * (x 2 * y 3) + a * (x 2 * y 2)
      else if k = 1 then b * (x 3 * y 2) + a * (x 2 * y 3) + α * (x 2 * y 2) + β * (x 3 * y 3)
      else 0 := by
  simp only [modelA4_19Mul, coordMul_apply, Fin.sum_univ_four, modelA4_19Const_apply]
  fin_cases k <;> simp <;> ring

/-- `A^4_{19}(α, a, b, β, λ)` is an odd pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_19 (α a b β lam : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddDegPar) 1
      modelA4OddDegForm (modelA4_19Mul α a b β lam) :=
  isPseudoEuclideanNovikovSuper_oddDeg_of_oddSq (modelA4_19Const α a b β lam)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢)
    (fun i j l ↦ by
      simp only [Fin.sum_univ_four, modelA4_19Const_apply, modelA4OddDegMatrix_apply]
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp)

end OddDegModels

/-! ### Private 6-parameter reduction and double-extension transport helpers -/

section ReductionHelpers

variable {K : Type*} [Field K]

private def sixParamConst (α a lam b β μ : K) (i j k : Fin 4) : K :=
  if i = 2 ∧ j = 2 ∧ k = 1 then α
  else if i = 2 ∧ j = 2 ∧ k = 0 then a
  else if i = 2 ∧ j = 3 ∧ k = 1 then a
  else if i = 2 ∧ j = 3 ∧ k = 0 then lam
  else if i = 3 ∧ j = 2 ∧ k = 1 then b
  else if i = 3 ∧ j = 2 ∧ k = 0 then β
  else if i = 3 ∧ j = 3 ∧ k = 1 then β
  else if i = 3 ∧ j = 3 ∧ k = 0 then μ
  else 0

private def sixParamMul (α a lam b β μ : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (sixParamConst α a lam b β μ)

private lemma sixParamMul_apply (α a lam b β μ : K) (x y : Fin 4 → K) (k : Fin 4) :
    sixParamMul α a lam b β μ x y k =
      if k = 0 then a * (x 2 * y 2) + lam * (x 2 * y 3) + β * (x 3 * y 2) + μ * (x 3 * y 3)
      else if k = 1 then α * (x 2 * y 2) + a * (x 2 * y 3) + b * (x 3 * y 2) + β * (x 3 * y 3)
      else 0 := by
  simp only [sixParamMul, coordMul_apply, Fin.sum_univ_four, sixParamConst]
  fin_cases k <;> simp <;> ring

private def sixParamTri (α a lam b β μ : K) (p q r s m n : K) : K :=
  (a * (p * r) + lam * (p * s) + β * (q * r) + μ * (q * s)) * n +
    (α * (p * r) + a * (p * s) + b * (q * r) + β * (q * s)) * m

private def binaryCubic (c₃ c₂ c₁ c₀ x y : K) : K :=
  c₃ * x ^ 3 + c₂ * x ^ 2 * y + c₁ * x * y ^ 2 + c₀ * y ^ 3

private lemma sixParamTri_diag (α a lam b β μ x y : K) :
    sixParamTri α a lam b β μ x y x y x y =
      binaryCubic α (2 * a + b) (lam + 2 * β) μ x y := by
  simp only [sixParamTri, binaryCubic]; ring

private lemma sixParamTri_symm_snd (α a lam b β μ p q r s m n : K) :
    sixParamTri α a lam b β μ p q r s m n = sixParamTri α a lam b β μ p q m n r s := by
  simp only [sixParamTri]; ring

private lemma binaryCubic_exists_root_and_nonroot [CharZero K] [IsAlgClosed K]
    {c₃ c₂ c₁ c₀ : K} (hne : ¬ (c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0)) :
    ∃ x₁ y₁ x₀ y₀ : K,
      x₁ * y₀ - y₁ * x₀ = 1 ∧
      binaryCubic c₃ c₂ c₁ c₀ x₀ y₀ = 0 ∧
      binaryCubic c₃ c₂ c₁ c₀ x₁ y₁ ≠ 0 := by
  obtain ⟨x₀, y₀, hxy0, hC0⟩ :
      ∃ x₀ y₀ : K, (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧ binaryCubic c₃ c₂ c₁ c₀ x₀ y₀ = 0 := by
    by_cases hc0 : c₀ = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [binaryCubic, hc0]⟩
    · let P : Polynomial K := Polynomial.C c₀ * Polynomial.X ^ 3 +
          Polynomial.C c₁ * Polynomial.X ^ 2 + Polynomial.C c₂ * Polynomial.X + Polynomial.C c₃
      have hcoeff3 : P.coeff 3 = c₀ := by
        simp [P, Polynomial.coeff_X_pow]
      have hdeg : P.degree ≠ 0 := fun h0 ↦ hc0 <| by
        rw [← hcoeff3]
        exact Polynomial.coeff_eq_zero_of_degree_lt (by rw [h0]; decide)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hdeg
      refine ⟨1, t, Or.inl one_ne_zero, ?_⟩
      simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at ht
      simp only [binaryCubic]; linear_combination ht
  obtain ⟨u, v, huv⟩ : ∃ u v : K, u * y₀ - v * x₀ = 1 := by
    by_cases hy0 : y₀ = 0
    · have hx0 : x₀ ≠ 0 := hxy0.resolve_right (not_not.mpr hy0)
      exact ⟨0, -x₀⁻¹, by simp [hy0, inv_mul_cancel₀ hx0]⟩
    · exact ⟨y₀⁻¹, 0, by simp [inv_mul_cancel₀ hy0]⟩
  obtain ⟨s, hs⟩ : ∃ s : K, binaryCubic c₃ c₂ c₁ c₀ (u + s * x₀) (v + s * y₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x y : K, binaryCubic c₃ c₂ c₁ c₀ x y = 0 := fun x y ↦ by
      set d := x * y₀ - y * x₀
      set e := u * y - v * x
      have hx : d * u + e * x₀ = x := by
        have : d * u + e * x₀ = x * (u * y₀ - v * x₀) := by simp only [d, e]; ring
        rw [this, huv, mul_one]
      have hy : d * v + e * y₀ = y := by
        have : d * v + e * y₀ = y * (u * y₀ - v * x₀) := by simp only [d, e]; ring
        rw [this, huv, mul_one]
      by_cases hd : d = 0
      · have hx' : x = e * x₀ := by rw [← hx, hd, zero_mul, zero_add]
        have hy' : y = e * y₀ := by rw [← hy, hd, zero_mul, zero_add]
        rw [hx', hy']
        have hhom : binaryCubic c₃ c₂ c₁ c₀ (e * x₀) (e * y₀) =
            e ^ 3 * binaryCubic c₃ c₂ c₁ c₀ x₀ y₀ := by simp only [binaryCubic]; ring
        rw [hhom, hC0, mul_zero]
      · set s := e / d
        have hx' : x = d * (u + s * x₀) := by
          rw [← hx]; simp only [s]; field_simp [hd]
        have hy' : y = d * (v + s * y₀) := by
          rw [← hy]; simp only [s]; field_simp [hd]
        rw [hx', hy']
        have hhom : binaryCubic c₃ c₂ c₁ c₀ (d * (u + s * x₀)) (d * (v + s * y₀)) =
            d ^ 3 * binaryCubic c₃ c₂ c₁ c₀ (u + s * x₀) (v + s * y₀) := by
          simp only [binaryCubic]; ring
        rw [hhom, hall s, mul_zero]
    have h10 : c₃ = 0 := by simpa [binaryCubic] using hzero 1 0
    have h01 : c₀ = 0 := by simpa [binaryCubic] using hzero 0 1
    have h11 : c₂ + c₁ = 0 := by simpa [binaryCubic, h10, h01] using hzero 1 1
    have h1m1 : -c₂ + c₁ = 0 := by
      have h := hzero 1 (-1)
      simp only [binaryCubic, h10, h01] at h; linear_combination h
    have hc1 : c₁ = 0 := (mul_eq_zero.mp (show (2 : K) * c₁ = 0 by
      linear_combination h11 + h1m1)).resolve_left two_ne_zero
    have hc2 : c₂ = 0 := by linear_combination h11 - hc1
    exact hne ⟨h10, hc2, hc1, h01⟩
  refine ⟨u + s * x₀, v + s * y₀, x₀, y₀, ?_, hC0, hs⟩
  linear_combination huv

private noncomputable def sixParamBasisChange (α a lam b β μ x₁ y₁ x₀ y₀ : K)
    (hdet : x₁ * y₀ - y₁ * x₀ = 1) :
    PseudoEuclideanIso (coordGrading (K := K) modelA4OddDegPar)
      (coordGrading (K := K) modelA4OddDegPar) (sixParamMul α a lam b β μ)
      (sixParamMul (sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₁ y₁)
        (sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₀ y₀)
        (sixParamTri α a lam b β μ x₁ y₁ x₀ y₀ x₀ y₀)
        (sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₁ y₁)
        (sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₀ y₀)
        (sixParamTri α a lam b β μ x₀ y₀ x₀ y₀ x₀ y₀))
      modelA4OddDegForm modelA4OddDegForm := by
  let _ := decompositionCoordGrading (K := K) modelA4OddDegPar
  let v : Fin 4 → (Fin 4 → K) :=
    ![![x₁, -y₁, 0, 0], ![-x₀, y₀, 0, 0], ![0, 0, x₁, y₁], ![0, 0, x₀, y₀]]
  have hgram : ∀ i j, modelA4OddDegForm (v i) (v j) = modelA4OddDegMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp only [v, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      rw [modelA4OddDegForm_apply, modelA4OddDegMatrix_apply] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, zero_ne_one,
        one_ne_zero, and_self, and_false, and_true, or_self, or_false, or_true, ↓reduceIte] <;>
      first | linear_combination hdet | linear_combination -hdet | ring
  have hdim4 : Module.finrank K (Fin 4 → K) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let bas := basisOfGramNondegenerate modelA4OddDegForm v modelA4OddDegMatrix hdim4 hgram
    modelA4OddDegMatrix_nd
  have hpar : ∀ k, bas k ∈ coordGrading modelA4OddDegPar (modelA4OddDegPar k) := fun k ↦ by
    rw [basisOfGramNondegenerate_apply, mem_coordGrading_iff]; intro j hj
    fin_cases k <;> fin_cases j <;> simp [v] at hj ⊢
  have hdecomp : ∀ (p q r s : K),
      sixParamMul α a lam b β μ ![0, 0, p, q] ![0, 0, r, s] =
        sixParamTri α a lam b β μ p q r s x₀ y₀ • v 0 +
          sixParamTri α a lam b β μ p q r s x₁ y₁ • v 1 := fun p q r s ↦ by
    ext k
    fin_cases k
    · simp only [sixParamMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, sixParamTri]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (a * (p * r) + lam * (p * s) + β * (q * r) + μ * (q * s)) * (-hdet)
    · simp only [sixParamMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, sixParamTri]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination (α * (p * r) + a * (p * s) + b * (q * r) + β * (q * s)) * (-hdet)
    · simp [sixParamMul_apply, v]
    · simp [sixParamMul_apply, v]
  have hmul : ∀ i j, sixParamMul α a lam b β μ (bas i) (bas j) =
      ∑ k, sixParamConst (sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₁ y₁)
        (sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₀ y₀)
        (sixParamTri α a lam b β μ x₁ y₁ x₀ y₀ x₀ y₀)
        (sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₁ y₁)
        (sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₀ y₀)
        (sixParamTri α a lam b β μ x₀ y₀ x₀ y₀ x₀ y₀) i j k • bas k := fun i j ↦ by
    simp only [bas, basisOfGramNondegenerate_apply, Fin.sum_univ_four, sixParamConst]
    fin_cases i <;> fin_cases j <;>
      first
      | (ext k; fin_cases k <;> simp [v, sixParamMul_apply]; done)
      | simpa [v] using hdecomp x₁ y₁ x₁ y₁
      | simpa [v, sixParamTri_symm_snd α a lam b β μ x₁ y₁ x₀ y₀ x₁ y₁] using hdecomp x₁ y₁ x₀ y₀
      | simpa [v] using hdecomp x₀ y₀ x₁ y₁
      | simpa [v, sixParamTri_symm_snd α a lam b β μ x₀ y₀ x₀ y₀ x₁ y₁] using hdecomp x₀ y₀ x₀ y₀
  exact pseudoEuclideanIso_of_basis modelA4OddDegPar _ modelA4OddDegMatrix bas hpar hmul
    fun i j ↦ by simp [bas, hgram]

private lemma sixParam_iso_A4_15_or_A4_19 [CharZero K] [IsAlgClosed K] (α a lam b β μ : K) :
    (∃ α' β' : K, Nonempty (PseudoEuclideanIso (coordGrading (K := K) modelA4OddDegPar)
      (coordGrading (K := K) modelA4OddDegPar) (sixParamMul α a lam b β μ)
      (modelA4_15Mul α' β') modelA4OddDegForm modelA4OddDegForm)) ∨
    (∃ α' a' b' β' lam' : K, α' ≠ 0 ∧
      Nonempty (PseudoEuclideanIso (coordGrading (K := K) modelA4OddDegPar)
        (coordGrading (K := K) modelA4OddDegPar) (sixParamMul α a lam b β μ)
        (modelA4_19Mul α' a' b' β' lam') modelA4OddDegForm modelA4OddDegForm)) := by
  by_cases hC : α = 0 ∧ 2 * a + b = 0 ∧ lam + 2 * β = 0 ∧ μ = 0
  · rcases hC with ⟨rfl, hb, hlam, rfl⟩
    have hb' : b = -2 * a := by linear_combination hb
    have hlam' : lam = -2 * β := by linear_combination hlam
    subst hb' hlam'
    by_cases ha : a = 0
    · subst ha
      refine Or.inl ⟨β, -2 * β, ⟨?_⟩⟩
      have hEq : sixParamMul (0 : K) 0 (-2 * β) (-2 * 0) β 0 = modelA4_15Mul β (-2 * β) := by
        ext x y k; fin_cases k <;> simp [sixParamMul_apply]; ring
      rw [hEq]; exact PseudoEuclideanIso.refl _ _ _
    · refine Or.inl ⟨-1, 2, ⟨?_⟩⟩
      have hdet : (-β) * (0 : K) - (-a) * a⁻¹ = 1 := by simp [mul_inv_cancel₀ ha]
      have hIso := sixParamBasisChange 0 a (-2 * β) (-2 * a) β 0 (-β) (-a) a⁻¹ 0 hdet
      have h01 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 (-β) (-a) (-β) (-a) (-β) (-a) = 0 := by
        simp only [sixParamTri]; ring
      have h02 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 (-β) (-a) (-β) (-a) a⁻¹ 0 = 0 := by
        simp only [sixParamTri]; ring
      have h03 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 (-β) (-a) a⁻¹ 0 a⁻¹ 0 = 2 := by
        simp only [sixParamTri]; field_simp [ha]; ring
      have h04 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 a⁻¹ 0 (-β) (-a) (-β) (-a) = 0 := by
        simp only [sixParamTri]; ring
      have h05 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 a⁻¹ 0 (-β) (-a) a⁻¹ 0 = -1 := by
        simp only [sixParamTri]; field_simp [ha]; ring
      have h06 : sixParamTri 0 a (-2 * β) (-2 * a) β 0 a⁻¹ 0 a⁻¹ 0 a⁻¹ 0 = 0 := by
        simp only [sixParamTri]; ring
      rw [h01, h02, h03, h04, h05, h06] at hIso
      have hEq : sixParamMul (0 : K) 0 2 0 (-1) 0 = modelA4_15Mul (-1) 2 := by
        ext x y k; fin_cases k <;> simp [sixParamMul_apply]; ring
      rwa [hEq] at hIso
  · obtain ⟨x₁, y₁, x₀, y₀, hdet, hC0, hC1⟩ := binaryCubic_exists_root_and_nonroot hC
    have hIso := sixParamBasisChange α a lam b β μ x₁ y₁ x₀ y₀ hdet
    have hμ0 : sixParamTri α a lam b β μ x₀ y₀ x₀ y₀ x₀ y₀ = 0 := by
      rw [sixParamTri_diag]; exact hC0
    have hα' : sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₁ y₁ ≠ 0 := by
      rw [sixParamTri_diag]; exact hC1
    rw [hμ0] at hIso
    set α' := sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₁ y₁
    set a' := sixParamTri α a lam b β μ x₁ y₁ x₁ y₁ x₀ y₀
    set lam' := sixParamTri α a lam b β μ x₁ y₁ x₀ y₀ x₀ y₀
    set b' := sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₁ y₁
    set β' := sixParamTri α a lam b β μ x₀ y₀ x₁ y₁ x₀ y₀
    have hEq : sixParamMul α' a' lam' b' β' 0 = modelA4_19Mul α' a' b' β' lam' := by
      ext x y k; fin_cases k <;> simp [sixParamMul_apply] <;> ring
    rw [hEq] at hIso
    exact Or.inr ⟨α', a', b', β', lam', hα', ⟨hIso⟩⟩

end ReductionHelpers

section DoubleExtTransport

variable {K B₁ B₂ : Type*} [Field K] [AddCommGroup B₁] [Module K B₁]
  [AddCommGroup B₂] [Module K B₂]

private lemma iso_parityInvolution {ℬ₁ : ZMod 2 → Submodule K B₁} [DirectSum.Decomposition ℬ₁]
    {ℬ₂ : ZMod 2 → Submodule K B₂} [DirectSum.Decomposition ℬ₂]
    {mul₁ : B₁ →ₗ[K] B₁ →ₗ[K] B₁} {mul₂ : B₂ →ₗ[K] B₂ →ₗ[K] B₂}
    {form₁ : LinearMap.BilinForm K B₁} {form₂ : LinearMap.BilinForm K B₂}
    (φ : PseudoEuclideanIso ℬ₁ ℬ₂ mul₁ mul₂ form₁ form₂) (u : B₁) :
    φ.toLinearEquiv (parityInvolution ℬ₁ u) = parityInvolution ℬ₂ (φ.toLinearEquiv u) := by
  rw [← proj_zero_add_proj_one ℬ₁ u]
  simp only [map_add, parityInvolution_of_mem_zero ℬ₁ (proj_mem ℬ₁ 0 u),
    parityInvolution_of_mem_one ℬ₁ (proj_mem ℬ₁ 1 u),
    parityInvolution_of_mem_zero ℬ₂ (φ.map_mem_grading (proj_mem ℬ₁ 0 u)),
    parityInvolution_of_mem_one ℬ₂ (φ.map_mem_grading (proj_mem ℬ₁ 1 u)), map_neg]

private lemma isEvenAdmissible_of_iso {ℬ₁ : ZMod 2 → Submodule K B₁} {ℬ₂ : ZMod 2 → Submodule K B₂}
    {mul₁ : B₁ →ₗ[K] B₁ →ₗ[K] B₁} {mul₂ : B₂ →ₗ[K] B₂ →ₗ[K] B₂}
    {form₁ : LinearMap.BilinForm K B₁} {form₂ : LinearMap.BilinForm K B₂}
    (φ : PseudoEuclideanIso ℬ₁ ℬ₂ mul₁ mul₂ form₁ form₂) {D ξ : B₁ →ₗ[K] B₁} {b₀ : B₁}
    (hAdm : IsEvenAdmissible ℬ₁ form₁ mul₁ D ξ b₀) :
    IsEvenAdmissible ℬ₂ form₂ mul₂
      ((φ.toLinearEquiv.toLinearMap.comp D).comp φ.toLinearEquiv.symm.toLinearMap)
      ((φ.toLinearEquiv.toLinearMap.comp ξ).comp φ.toLinearEquiv.symm.toLinearMap)
      (φ.toLinearEquiv b₀) := by
  let D' := (φ.toLinearEquiv.toLinearMap.comp D).comp φ.toLinearEquiv.symm.toLinearMap
  let ξ' := (φ.toLinearEquiv.toLinearMap.comp ξ).comp φ.toLinearEquiv.symm.toLinearMap
  have hmul_symm : ∀ u v : B₂,
      mul₂ u v = φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v)) :=
    fun u v ↦ by rw [φ.map_mul, φ.toLinearEquiv.apply_symm_apply, φ.toLinearEquiv.apply_symm_apply]
  have hform_symm : ∀ u v : B₂,
      form₂ u v = form₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v) := fun u v ↦ by
    have h := φ.map_form (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v)
    rwa [φ.toLinearEquiv.apply_symm_apply, φ.toLinearEquiv.apply_symm_apply] at h
  refine
    { skew_D := isSuperSkewEnd_iff.mpr
        ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦
            φ.map_mem_grading ((isSuperSkewEnd_iff.mp hAdm.skew_D).1.map_mem
              (φ.symm_map_mem_grading hu)),
         fun i u hu v ↦ by
          change form₂ (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u))) v =
            -(koszulSign 0 i • form₂ u (φ.toLinearEquiv (D (φ.toLinearEquiv.symm v))))
          rw [hform_symm, hform_symm, φ.toLinearEquiv.symm_apply_apply,
            φ.toLinearEquiv.symm_apply_apply]
          exact (isSuperSkewEnd_iff.mp hAdm.skew_D).2 i _ (φ.symm_map_mem_grading hu) _⟩
      hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦
        φ.map_mem_grading (hAdm.hom_ξ.map_mem (φ.symm_map_mem_grading hu))
      b₀_mem := φ.map_mem_grading hAdm.b₀_mem
      ξ_mul := fun u v ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm (mul₂ u v))) = 0
        rw [hmul_symm, φ.toLinearEquiv.symm_apply_apply, hAdm.ξ_mul, map_zero]
      mul_ξ_left := fun u v ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u)))) (φ.toLinearEquiv.symm v)) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.mul_ξ_left, map_zero]
      mul_D_left := fun u v ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u)))) (φ.toLinearEquiv.symm v)) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.mul_D_left, map_zero]
      mul_ξ_comm := fun i j u v hu hv ↦ by
        rw [hmul_symm, hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm v))))) =
          koszulSign i j • φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm v) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u)))))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply,
          hAdm.mul_ξ_comm (φ.symm_map_mem_grading hu) (φ.symm_map_mem_grading hv)]
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
      D_mul := fun u v ↦ by
        rw [hmul_symm, hmul_symm]
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v))))) =
          φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (D (φ.toLinearEquiv.symm v)))))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply, hAdm.D_mul]
      D_comp_ξ := fun u ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))))) =
          φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u)
            (φ.toLinearEquiv.symm (φ.toLinearEquiv b₀)))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply, hAdm.D_comp_ξ]
      ξ_sq := LinearMap.ext fun u ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply,
          show ξ (ξ (φ.toLinearEquiv.symm u)) = 0 from LinearMap.congr_fun hAdm.ξ_sq _, map_zero]
      ξ_comp_D := LinearMap.ext fun u ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u))))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply,
          show ξ (D (φ.toLinearEquiv.symm u)) = 0 from LinearMap.congr_fun hAdm.ξ_comp_D _,
          map_zero]
      leftMul_b₀ := fun v ↦ by
        rw [hmul_symm, φ.toLinearEquiv.symm_apply_apply, hAdm.leftMul_b₀, map_zero]
      ξ_b₀ := by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm (φ.toLinearEquiv b₀))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.ξ_b₀, map_zero] }

private def evenDoubleExt_iso_of_base_iso {ℬ₁ : ZMod 2 → Submodule K B₁}
    {ℬ₂ : ZMod 2 → Submodule K B₂} {mul₁ : B₁ →ₗ[K] B₁ →ₗ[K] B₁} {mul₂ : B₂ →ₗ[K] B₂ →ₗ[K] B₂}
    {form₁ : LinearMap.BilinForm K B₁} {form₂ : LinearMap.BilinForm K B₂}
    (φ : PseudoEuclideanIso ℬ₁ ℬ₂ mul₁ mul₂ form₁ form₂) (D ξ : B₁ →ₗ[K] B₁) (b₀ : B₁) :
    PseudoEuclideanIso (doubleExtGrading ℬ₁ 0 1) (doubleExtGrading ℬ₂ 0 1)
      (evenDoubleExtMul form₁ mul₁ D ξ b₀)
      (evenDoubleExtMul form₂ mul₂
        ((φ.toLinearEquiv.toLinearMap.comp D).comp φ.toLinearEquiv.symm.toLinearMap)
        ((φ.toLinearEquiv.toLinearMap.comp ξ).comp φ.toLinearEquiv.symm.toLinearMap)
        (φ.toLinearEquiv b₀))
      (doubleExtForm form₁ 0 1) (doubleExtForm form₂ 0 1) where
  toLinearEquiv :=
    (LinearEquiv.refl K K).prodCongr (φ.toLinearEquiv.prodCongr (LinearEquiv.refl K K))
  map_mem_grading _ _ hx :=
    mem_doubleExtGrading_iff.mpr
      ⟨(mem_doubleExtGrading_iff.mp hx).1,
       φ.map_mem_grading (mem_doubleExtGrading_iff.mp hx).2.1,
       (mem_doubleExtGrading_iff.mp hx).2.2⟩
  symm_map_mem_grading _ _ hy :=
    mem_doubleExtGrading_iff.mpr
      ⟨(mem_doubleExtGrading_iff.mp hy).1,
       φ.symm_map_mem_grading (mem_doubleExtGrading_iff.mp hy).2.1,
       (mem_doubleExtGrading_iff.mp hy).2.2⟩
  map_mul x y := Prod.ext (by simp) (Prod.ext (by simp [φ.map_mul]) (by simp [φ.map_form]))
  map_form x y := by simp [φ.map_form]

private lemma isOddAdmissibleOdd_of_iso {ℬ₁ : ZMod 2 → Submodule K B₁}
    {ℬ₂ : ZMod 2 → Submodule K B₂} {mul₁ : B₁ →ₗ[K] B₁ →ₗ[K] B₁} {mul₂ : B₂ →ₗ[K] B₂ →ₗ[K] B₂}
    {form₁ : LinearMap.BilinForm K B₁} {form₂ : LinearMap.BilinForm K B₂}
    (φ : PseudoEuclideanIso ℬ₁ ℬ₂ mul₁ mul₂ form₁ form₂) {D ξ : B₁ →ₗ[K] B₁} {b₀ c₀ : B₁}
    (hAdm : IsOddAdmissibleOdd ℬ₁ form₁ mul₁ D ξ b₀ c₀) :
    IsOddAdmissibleOdd ℬ₂ form₂ mul₂
      ((φ.toLinearEquiv.toLinearMap.comp D).comp φ.toLinearEquiv.symm.toLinearMap)
      ((φ.toLinearEquiv.toLinearMap.comp ξ).comp φ.toLinearEquiv.symm.toLinearMap)
      (φ.toLinearEquiv b₀) (φ.toLinearEquiv c₀) := by
  have hmul_symm : ∀ u v : B₂,
      mul₂ u v = φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v)) :=
    fun u v ↦ by rw [φ.map_mul, φ.toLinearEquiv.apply_symm_apply, φ.toLinearEquiv.apply_symm_apply]
  have hform_symm : ∀ u v : B₂,
      form₂ u v = form₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v) := fun u v ↦ by
    have h := φ.map_form (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v)
    rwa [φ.toLinearEquiv.apply_symm_apply, φ.toLinearEquiv.apply_symm_apply] at h
  refine
    { skew_D := isSuperSkewEnd_iff.mpr
        ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦
            φ.map_mem_grading ((isSuperSkewEnd_iff.mp hAdm.skew_D).1.map_mem
              (φ.symm_map_mem_grading hu)),
         fun i u hu v ↦ by
          change form₂ (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u))) v =
            -(koszulSign 1 i • form₂ u (φ.toLinearEquiv (D (φ.toLinearEquiv.symm v))))
          rw [hform_symm, hform_symm, φ.toLinearEquiv.symm_apply_apply,
            φ.toLinearEquiv.symm_apply_apply]
          exact (isSuperSkewEnd_iff.mp hAdm.skew_D).2 i _ (φ.symm_map_mem_grading hu) _⟩
      hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦
        φ.map_mem_grading (hAdm.hom_ξ.map_mem (φ.symm_map_mem_grading hu))
      b₀_mem := φ.map_mem_grading hAdm.b₀_mem
      c₀_mem := φ.map_mem_grading hAdm.c₀_mem
      ξ_mul := fun u v ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm (mul₂ u v))) = 0
        rw [hmul_symm, φ.toLinearEquiv.symm_apply_apply, hAdm.ξ_mul, map_zero]
      mul_ξ_left := fun u v ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u)))) (φ.toLinearEquiv.symm v)) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.mul_ξ_left, map_zero]
      mul_D_left := fun u v ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u)))) (φ.toLinearEquiv.symm v)) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.mul_D_left, map_zero]
      mul_ξ_comm := fun i j u v hu hv ↦ by
        rw [hmul_symm, hmul_symm]
        change φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm v))))) =
          koszulSign i j • φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm v) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u)))))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply,
          hAdm.mul_ξ_comm (φ.symm_map_mem_grading hu) (φ.symm_map_mem_grading hv)]
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
      D_mul := fun i u hu v ↦ by
        rw [hmul_symm, hmul_symm]
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm v))))) =
          koszulSign i 1 • φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u) (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (D (φ.toLinearEquiv.symm v)))))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply,
          hAdm.D_mul (φ.symm_map_mem_grading hu)]
        rcases Int.units_eq_one_or (koszulSign i 1) with h | h <;> simp [h]
      D_comp_ξ := fun i u hu ↦ by
        rw [hmul_symm]
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm
            (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))))) =
          koszulSign i 1 • φ.toLinearEquiv (mul₁ (φ.toLinearEquiv.symm u)
            (φ.toLinearEquiv.symm (φ.toLinearEquiv b₀)))
        rw [φ.toLinearEquiv.symm_apply_apply, φ.toLinearEquiv.symm_apply_apply,
          hAdm.D_comp_ξ (φ.symm_map_mem_grading hu)]
        rcases Int.units_eq_one_or (koszulSign i 1) with h | h <;> simp [h]
      ξ_sq := LinearMap.ext fun u ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply,
          show ξ (ξ (φ.toLinearEquiv.symm u)) = 0 from LinearMap.congr_fun hAdm.ξ_sq _, map_zero]
      form_ξ_ξ := fun u v ↦ by
        change form₂ (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u)))
          (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm v))) = 0
        rw [φ.map_form, hAdm.form_ξ_ξ]
      ξ_comp_D := LinearMap.ext fun u ↦ by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u))))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply,
          show ξ (D (φ.toLinearEquiv.symm u)) = 0 from LinearMap.congr_fun hAdm.ξ_comp_D _,
          map_zero]
      D_sq := LinearMap.ext fun u ↦ by
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm
          (φ.toLinearEquiv (D (φ.toLinearEquiv.symm u))))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply,
          show D (D (φ.toLinearEquiv.symm u)) = 0 from LinearMap.congr_fun hAdm.D_sq _, map_zero]
      leftMul_b₀ := fun v ↦ by
        rw [hmul_symm, φ.toLinearEquiv.symm_apply_apply, hAdm.leftMul_b₀, map_zero]
      rightMul_c₀ := fun v ↦ by
        rw [hmul_symm, φ.toLinearEquiv.symm_apply_apply, hAdm.rightMul_c₀, map_zero]
      ξ_b₀ := by
        change φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm (φ.toLinearEquiv b₀))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.ξ_b₀, map_zero]
      form_ξ_b₀ := fun u ↦ by
        change form₂ (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))) (φ.toLinearEquiv b₀) = 0
        rw [φ.map_form, hAdm.form_ξ_b₀]
      D_b₀ := by
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm (φ.toLinearEquiv b₀))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.D_b₀, map_zero]
      form_ξ_c₀ := fun u ↦ by
        change form₂ (φ.toLinearEquiv (ξ (φ.toLinearEquiv.symm u))) (φ.toLinearEquiv c₀) = 0
        rw [φ.map_form, hAdm.form_ξ_c₀]
      D_c₀ := by
        change φ.toLinearEquiv (D (φ.toLinearEquiv.symm (φ.toLinearEquiv c₀))) = 0
        rw [φ.toLinearEquiv.symm_apply_apply, hAdm.D_c₀, map_zero] }

private def oddDoubleExtOdd_iso_of_base_iso {ℬ₁ : ZMod 2 → Submodule K B₁}
    [DirectSum.Decomposition ℬ₁] {ℬ₂ : ZMod 2 → Submodule K B₂} [DirectSum.Decomposition ℬ₂]
    {mul₁ : B₁ →ₗ[K] B₁ →ₗ[K] B₁} {mul₂ : B₂ →ₗ[K] B₂ →ₗ[K] B₂}
    {form₁ : LinearMap.BilinForm K B₁} {form₂ : LinearMap.BilinForm K B₂}
    (φ : PseudoEuclideanIso ℬ₁ ℬ₂ mul₁ mul₂ form₁ form₂) (D ξ : B₁ →ₗ[K] B₁) (b₀ c₀ : B₁)
    (μ : K) :
    PseudoEuclideanIso (doubleExtGrading ℬ₁ 1 0) (doubleExtGrading ℬ₂ 1 0)
      (oddDoubleExtOddMul ℬ₁ form₁ mul₁ D ξ b₀ c₀ μ)
      (oddDoubleExtOddMul ℬ₂ form₂ mul₂
        ((φ.toLinearEquiv.toLinearMap.comp D).comp φ.toLinearEquiv.symm.toLinearMap)
        ((φ.toLinearEquiv.toLinearMap.comp ξ).comp φ.toLinearEquiv.symm.toLinearMap)
        (φ.toLinearEquiv b₀) (φ.toLinearEquiv c₀) μ)
      (doubleExtForm form₁ 1 0) (doubleExtForm form₂ 1 0) where
  toLinearEquiv :=
    (LinearEquiv.refl K K).prodCongr (φ.toLinearEquiv.prodCongr (LinearEquiv.refl K K))
  map_mem_grading _ _ hx :=
    mem_doubleExtGrading_iff.mpr
      ⟨(mem_doubleExtGrading_iff.mp hx).1,
       φ.map_mem_grading (mem_doubleExtGrading_iff.mp hx).2.1,
       (mem_doubleExtGrading_iff.mp hx).2.2⟩
  symm_map_mem_grading _ _ hy :=
    mem_doubleExtGrading_iff.mpr
      ⟨(mem_doubleExtGrading_iff.mp hy).1,
       φ.symm_map_mem_grading (mem_doubleExtGrading_iff.mp hy).2.1,
       (mem_doubleExtGrading_iff.mp hy).2.2⟩
  map_mul x y := Prod.ext (by simp) (Prod.ext
    (by simp [φ.map_mul])
    (by simp [← iso_parityInvolution φ, φ.map_form]))
  map_form x y := by simp [φ.map_form]

end DoubleExtTransport

/-! ### Double-extension branch reductions to `A^4_{14}`–`A^4_{19}` -/

section BranchReductions

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]

private lemma finrank_doubleExt_four (hdim : Module.finrank K B = 2) :
    Module.finrank K (K × B × K) = 4 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim]

private lemma iso_evenDoubleExt_triv_to_A4_14 {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 1 form) (hdim : Module.finrank K B = 2)
    (hAdm : IsEvenAdmissible ℬ form 0 D ξ b₀) :
    ∃ a α : K, Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 0 1)
      (coordGrading (K := K) modelA4OddDegPar) (evenDoubleExtMul form 0 D ξ b₀)
      (modelA4_14Mul a α) (doubleExtForm form 0 1) modelA4OddDegForm) := by
  let _ := decompositionDoubleExtGrading ℬ 0 1
  obtain ⟨e, a, α, he0, he1, hf00, hf11, hf01, hf10, rfl, hDe0, hDe1, rfl⟩ :=
    (prop_solutioneven1_even hPE hdim).mp hAdm
  let v : Fin 4 → K × B × K := ![doubleExtD, doubleExtInlB (e 0), doubleExtInlB (e 1), doubleExtE]
  have hgram : ∀ i j, doubleExtForm form 0 1 (v i) (v j) = modelA4OddDegMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10]
  let bas := basisOfGramNondegenerate (doubleExtForm form 0 1) v modelA4OddDegMatrix
    (finrank_doubleExt_four hdim) hgram modelA4OddDegMatrix_nd
  refine ⟨a, α, ⟨pseudoEuclideanIso_of_basis modelA4OddDegPar (modelA4_14Const a α)
    modelA4OddDegMatrix bas
    (fun k ↦ by fin_cases k <;> simp [bas, v, he0, he1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext <;>
        simp [bas, v, Fin.sum_univ_four, hDe0, hDe1, hf00, hf01])
    (fun i j ↦ by simp [bas, hgram])⟩⟩

private noncomputable def oddDoubleExtOdd_iso_sixParam {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {mulB : B →ₗ[K] B →ₗ[K] B}
    {D ξ : B →ₗ[K] B} (hdim : Module.finrank K B = 2) {e₀ e₁ : B}
    (he0 : e₀ ∈ ℬ 0) (he1 : e₁ ∈ ℬ 1)
    (hf00 : form e₀ e₀ = 0) (hf11 : form e₁ e₁ = 0) (hf01 : form e₀ e₁ = 1) (hf10 : form e₁ e₀ = 1)
    (α a lam b β μ : K)
    (hm00 : mulB e₀ e₀ = 0) (hm01 : mulB e₀ e₁ = 0) (hm10 : mulB e₁ e₀ = 0)
    (hm11 : mulB e₁ e₁ = α • e₀)
    (hξ0 : ξ e₀ = 0) (hξ1 : ξ e₁ = a • e₀) (hD0 : D e₀ = 0) (hD1 : D e₁ = b • e₀) :
    PseudoEuclideanIso (doubleExtGrading ℬ 1 0) (coordGrading (K := K) modelA4OddDegPar)
      (oddDoubleExtOddMul ℬ form mulB D ξ (β • e₀) (lam • e₀) μ)
      (sixParamMul α a lam b β μ) (doubleExtForm form 1 0) modelA4OddDegForm := by
  let _ := decompositionDoubleExtGrading ℬ 1 0
  have hpi0 : parityInvolution ℬ e₀ = e₀ := parityInvolution_of_mem_zero ℬ he0
  have hpi1 : parityInvolution ℬ e₁ = -e₁ := parityInvolution_of_mem_one ℬ he1
  let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtInlB e₀, doubleExtInlB e₁, doubleExtD]
  have hgram : ∀ i j, doubleExtForm form 1 0 (v i) (v j) = modelA4OddDegMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10]
  let bas := basisOfGramNondegenerate (doubleExtForm form 1 0) v modelA4OddDegMatrix
    (finrank_doubleExt_four hdim) hgram modelA4OddDegMatrix_nd
  exact pseudoEuclideanIso_of_basis modelA4OddDegPar (sixParamConst α a lam b β μ)
    modelA4OddDegMatrix bas
    (fun k ↦ by fin_cases k <;> simp [bas, v, he0, he1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext <;>
        simp [bas, v, Fin.sum_univ_four, sixParamConst, hm00, hm01, hm10, hm11,
          hξ0, hξ1, hD0, hD1, hpi0, hpi1, hf00, hf01])
    (fun i j ↦ by simp [bas, hgram])

private lemma oddDoubleExtOdd_triv_iib_to_model {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {ξ : B →ₗ[K] B}
    (hdim : Module.finrank K B = 2) {e₀ e₁ : B} (he0 : e₀ ∈ ℬ 0) (he1 : e₁ ∈ ℬ 1)
    (hf00 : form e₀ e₀ = 0) (hf11 : form e₁ e₁ = 0) (hf01 : form e₀ e₁ = 1) (hf10 : form e₁ e₀ = 1)
    {a : K} (ha : a ≠ 0) (hξ0 : ξ e₀ = a • e₁) (hξ1 : ξ e₁ = 0) (μ : K) :
    (∃ a' : K, a' ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 0 ξ 0 0 μ)
        (modelA4_16Mul a') (doubleExtForm form 1 0) modelA4OddDegForm)) ∨
    (∃ α β : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 0 ξ 0 0 μ)
        (modelA4_18Mul α β) (doubleExtForm form 1 0) modelA4OddDegForm)) := by
  let _ := decompositionDoubleExtGrading ℬ 1 0
  have hpi0 : parityInvolution ℬ e₀ = e₀ := parityInvolution_of_mem_zero ℬ he0
  have hpi1 : parityInvolution ℬ e₁ = -e₁ := parityInvolution_of_mem_one ℬ he1
  by_cases hμ : μ = 0
  · subst hμ
    let v : Fin 4 → K × B × K := ![doubleExtE, doubleExtInlB e₀, doubleExtInlB e₁, doubleExtD]
    have hgram : ∀ i j, doubleExtForm form 1 0 (v i) (v j) = modelA4OddDegMatrix i j :=
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hf00, hf11, hf01, hf10]
    let bas := basisOfGramNondegenerate (doubleExtForm form 1 0) v modelA4OddDegMatrix
      (finrank_doubleExt_four hdim) hgram modelA4OddDegMatrix_nd
    refine Or.inl ⟨a, ha, ⟨pseudoEuclideanIso_of_basis modelA4OddDegPar
      (modelA4_16Const a) modelA4OddDegMatrix bas
      (fun k ↦ by fin_cases k <;> simp [bas, v, he0, he1])
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> ext <;>
          simp [bas, v, hξ0, hξ1, hpi0, hpi1, hf10, hf11])
      (fun i j ↦ by simp [bas, hgram])⟩⟩
  · let w : Fin 4 → K × B × K := ![doubleExtInlB e₀, doubleExtE, doubleExtD, doubleExtInlB e₁]
    have hgramW : ∀ i j, doubleExtForm form 1 0 (w i) (w j) = modelA4OddDegMatrix i j :=
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, hf00, hf11, hf01, hf10]
    let basW := basisOfGramNondegenerate (doubleExtForm form 1 0) w modelA4OddDegMatrix
      (finrank_doubleExt_four hdim) hgramW modelA4OddDegMatrix_nd
    refine Or.inr ⟨μ, -a, hμ, ⟨pseudoEuclideanIso_of_basis modelA4OddDegPar
      (modelA4_18Const μ (-a)) modelA4OddDegMatrix basW
      (fun k ↦ by fin_cases k <;> simp [basW, w, he0, he1])
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> ext <;>
          simp [basW, w, hξ0, hξ1, hpi0, hpi1, hf10, hf11])
      (fun i j ↦ by simp [basW, hgramW])⟩⟩

private lemma iso_oddDoubleExt_triv_to_model [CharZero K] [IsAlgClosed K]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B}
    {D ξ : B →ₗ[K] B} {b₀ c₀ : B} (μ : K)
    (hPE : IsPseudoEuclideanSuperspace ℬ 1 form) (hdim : Module.finrank K B = 2)
    (hAdm : IsOddAdmissibleOdd ℬ form 0 D ξ b₀ c₀) :
    (∃ α β : K, Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 D ξ b₀ c₀ μ)
        (modelA4_15Mul α β) (doubleExtForm form 1 0) modelA4OddDegForm)) ∨
    (∃ a : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 D ξ b₀ c₀ μ)
        (modelA4_16Mul a) (doubleExtForm form 1 0) modelA4OddDegForm)) ∨
    (∃ a α β : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 D ξ b₀ c₀ μ)
        (modelA4_17Mul a α β) (doubleExtForm form 1 0) modelA4OddDegForm)) ∨
    (∃ α β : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 D ξ b₀ c₀ μ)
        (modelA4_18Mul α β) (doubleExtForm form 1 0) modelA4OddDegForm)) ∨
    (∃ α a b β lam : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso (doubleExtGrading ℬ 1 0)
        (coordGrading (K := K) modelA4OddDegPar) (oddDoubleExtOddMul ℬ form 0 D ξ b₀ c₀ μ)
        (modelA4_19Mul α a b β lam) (doubleExtForm form 1 0) modelA4OddDegForm)) := by
  obtain ⟨e, he0, he1, hf00, hf11, hf01, hf10, hcases⟩ :=
    (prop_solutioneven1_odd hPE hdim).mp hAdm
  rcases hcases with
    ⟨b, α, β, rfl, hDe0, hDe1, rfl, rfl⟩ |
    ⟨a, ha, hξ0, hξ1, rfl, rfl, rfl⟩ |
    ⟨a, b, α, β, ha, hξ0, hξ1, hDe0, hDe1, rfl, rfl⟩
  · have hIso6 := oddDoubleExtOdd_iso_sixParam (mulB := 0) (D := D) (ξ := 0) hdim he0 he1
      hf00 hf11 hf01 hf10 0 0 β b α μ rfl rfl rfl (by simp) rfl (by simp) hDe0 hDe1
    rcases sixParam_iso_A4_15_or_A4_19 0 0 β b α μ with
      ⟨α', β', ⟨h15⟩⟩ | ⟨α', a', b', β', lam', hα', ⟨h19⟩⟩
    · exact Or.inl ⟨α', β', ⟨hIso6.trans h15⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨α', a', b', β', lam', hα', ⟨hIso6.trans h19⟩⟩)))
  · rcases oddDoubleExtOdd_triv_iib_to_model hdim he0 he1 hf00 hf11 hf01 hf10 ha hξ0 hξ1 μ with
      ⟨a', ha', h16⟩ | ⟨α, β, hα, h18⟩
    · exact Or.inr (Or.inl ⟨a', ha', h16⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, hα, h18⟩)))
  · have hIso6 := oddDoubleExtOdd_iso_sixParam (mulB := 0) (D := D) (ξ := ξ) hdim he0 he1
      hf00 hf11 hf01 hf10 0 a β b α μ rfl rfl rfl (by simp) hξ0 hξ1 hDe0 hDe1
    by_cases h17 : b = 0 ∧ μ = 0
    · rcases h17 with ⟨rfl, rfl⟩
      have hEq : sixParamMul (0 : K) a β 0 α 0 = modelA4_17Mul a α β := by
        ext x y k; fin_cases k <;> simp [sixParamMul_apply]; ring
      rw [hEq] at hIso6
      exact Or.inr (Or.inr (Or.inl ⟨a, α, β, ha, ⟨hIso6⟩⟩))
    · rcases sixParam_iso_A4_15_or_A4_19 0 a β b α μ with
        ⟨α', β', ⟨h15⟩⟩ | ⟨α', a', b', β', lam', hα', ⟨h19⟩⟩
      · exact Or.inl ⟨α', β', ⟨hIso6.trans h15⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨α', a', b', β', lam', hα', ⟨hIso6.trans h19⟩⟩)))

private lemma iso_evenDoubleExt_A22_to_A4_18 {α : K} (hα : α ≠ 0)
    {D ξ : (Fin 2 → K) →ₗ[K] (Fin 2 → K)} {b₀ : Fin 2 → K}
    (hAdm : IsEvenAdmissible (coordGrading modelA2_2Par) modelA2_2Form (modelA2_2Mul α) D ξ b₀) :
    ∃ β : K, Nonempty (PseudoEuclideanIso (doubleExtGrading (coordGrading modelA2_2Par) 0 1)
      (coordGrading (K := K) modelA4OddDegPar)
      (evenDoubleExtMul modelA2_2Form (modelA2_2Mul α) D ξ b₀) (modelA4_18Mul α β)
      (doubleExtForm modelA2_2Form 0 1) modelA4OddDegForm) := by
  let _ := decompositionCoordGrading (K := K) modelA2_2Par
  let _ := decompositionDoubleExtGrading (coordGrading (K := K) modelA2_2Par) 0 1
  obtain ⟨rfl, rfl, β, rfl⟩ := (prop_A22_even hα).mp hAdm
  have he0 : Pi.single 0 (1 : K) ∈ coordGrading modelA2_2Par 0 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_zero 1
  have hf1 : Pi.single 1 (1 : K) ∈ coordGrading modelA2_2Par 1 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1
  let v : Fin 4 → K × (Fin 2 → K) × K :=
    ![doubleExtD, doubleExtInlB (Pi.single 0 1), doubleExtInlB (Pi.single 1 1), doubleExtE]
  have hgram : ∀ i j, doubleExtForm modelA2_2Form 0 1 (v i) (v j) = modelA4OddDegMatrix i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v]
  have hdim2 : Module.finrank K (Fin 2 → K) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let bas := basisOfGramNondegenerate (doubleExtForm modelA2_2Form 0 1) v modelA4OddDegMatrix
    (finrank_doubleExt_four hdim2) hgram modelA4OddDegMatrix_nd
  refine ⟨β, ⟨pseudoEuclideanIso_of_basis modelA4OddDegPar (modelA4_18Const α β)
    modelA4OddDegMatrix bas
    (fun k ↦ by fin_cases k <;> simp [bas, v, he0, hf1])
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        refine Prod.ext (by simp [bas, v])
          (Prod.ext (by ext k; fin_cases k <;> simp [bas, v]) (by simp [bas, v])))
    (fun i j ↦ by simp [bas, hgram])⟩⟩

private lemma iso_oddDoubleExt_A22_to_model [CharZero K] [IsAlgClosed K] {α : K} (hα : α ≠ 0)
    {D ξ : (Fin 2 → K) →ₗ[K] (Fin 2 → K)} {b₀ c₀ : Fin 2 → K} (μ : K)
    (hAdm : IsOddAdmissibleOdd (coordGrading modelA2_2Par) modelA2_2Form
      (modelA2_2Mul α) D ξ b₀ c₀) :
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    (∃ α' β' : K, Nonempty (PseudoEuclideanIso (doubleExtGrading (coordGrading modelA2_2Par) 1 0)
      (coordGrading (K := K) modelA4OddDegPar)
      (oddDoubleExtOddMul (coordGrading modelA2_2Par) modelA2_2Form (modelA2_2Mul α) D ξ b₀ c₀ μ)
      (modelA4_15Mul α' β') (doubleExtForm modelA2_2Form 1 0) modelA4OddDegForm)) ∨
    (∃ α' a' b' β' lam' : K, α' ≠ 0 ∧
      Nonempty (PseudoEuclideanIso (doubleExtGrading (coordGrading modelA2_2Par) 1 0)
        (coordGrading (K := K) modelA4OddDegPar)
        (oddDoubleExtOddMul (coordGrading modelA2_2Par) modelA2_2Form (modelA2_2Mul α) D ξ b₀ c₀ μ)
        (modelA4_19Mul α' a' b' β' lam') (doubleExtForm modelA2_2Form 1 0)
        modelA4OddDegForm)) := by
  intro _
  obtain ⟨a, b, β, lam, hξ0, hξ1, hD0, hD1, rfl, rfl⟩ := (prop_A22_odd hα).mp hAdm
  have hdim2 : Module.finrank K (Fin 2 → K) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hIso6 := oddDoubleExtOdd_iso_sixParam
    (ℬ := coordGrading (K := K) modelA2_2Par) (form := modelA2_2Form) (mulB := modelA2_2Mul α)
    (D := D) (ξ := ξ) hdim2
    (pi_single_mem_coordGrading_of_eq modelA2_2Par_zero 1)
    (pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1)
    (by simp) (by simp) (by simp) (by simp) α a lam b β μ
    (by ext k; fin_cases k <;> simp) (by ext k; fin_cases k <;> simp)
    (by ext k; fin_cases k <;> simp) (by ext k; fin_cases k <;> simp)
    hξ0 hξ1 hD0 hD1
  rcases sixParam_iso_A4_15_or_A4_19 α a lam b β μ with
    ⟨α', β', ⟨h15⟩⟩ | ⟨α', a', b', β', lam', hα', ⟨h19⟩⟩
  · exact Or.inl ⟨α', β', ⟨hIso6.trans h15⟩⟩
  · exact Or.inr ⟨α', a', b', β', lam', hα', ⟨hIso6.trans h19⟩⟩

end BranchReductions

/-! ### Classification Theorem (Section 6.2, Odd 4-Dimensional Case) -/

section ClassificationOdd4

variable {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Classification of 4-dimensional odd pseudo-Euclidean Novikov superalgebras with degenerate
square `A • A`: every such superalgebra over an algebraically closed field of characteristic zero
is pseudo-Euclidean isomorphic to one of `A^4_{14}`, `A^4_{15}`, `A^4_{16}`, `A^4_{17}`,
`A^4_{18}`, or `A^4_{19}`. -/
theorem theorem_dim4_odd_degenerate {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hdim : Module.finrank K A = 4)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    (∃ a α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_14Mul a α) B modelA4OddDegForm)) ∨
    (∃ α β : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_15Mul α β) B modelA4OddDegForm)) ∨
    (∃ a : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_16Mul a) B modelA4OddDegForm)) ∨
    (∃ a α β : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_17Mul a α β) B modelA4OddDegForm)) ∨
    (∃ α β : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_18Mul α β) B modelA4OddDegForm)) ∨
    (∃ α a b β lam : K, α ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
          mul (modelA4_19Mul α a b β lam) B modelA4OddDegForm)) := by
  obtain ⟨𝔅, hgr, mulB, hfin, hPN_B, hbranch⟩ := theorem_central1 hPN hdeg
  let _ := decompositionSubGrading 𝒜 hgr
  have hdimB : Module.finrank K ↥𝔅 = 2 := by omega
  obtain ⟨hPE_B, hNov_B, _⟩ := (isPseudoEuclideanNovikovSuper_iff _).mp hPN_B
  obtain ⟨hH_B, hS_B, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE_B
  by_cases hdegB : prodSubmodule mulB ⊓ (B.restrict 𝔅).orthogonal (prodSubmodule mulB) = ⊥
  · have hndB : ((B.restrict 𝔅).restrict (prodSubmodule mulB)).Nondegenerate :=
      (restrict_nondegenerate_iff_disjoint_orthogonal hH_B hS_B
        (isGradedSubmodule_prodSubmodule _ hNov_B.isLieAdmissibleSuper.1)).mpr
        (disjoint_iff.mpr hdegB)
    have hmulB : mulB = 0 := theorem_de_24_dim2 hPN_B hdimB hndB
    subst hmulB
    rcases hbranch with ⟨D, ξ, b₀, hAdm, ⟨isoA⟩⟩ | ⟨D, ξ, b₀, c₀, μ, hAdm, ⟨isoA⟩⟩
    · obtain ⟨a, α, ⟨h14⟩⟩ := iso_evenDoubleExt_triv_to_A4_14 hPE_B hdimB hAdm
      exact Or.inl ⟨a, α, ⟨isoA.trans h14⟩⟩
    · rcases iso_oddDoubleExt_triv_to_model μ hPE_B hdimB hAdm with
        ⟨α, β, ⟨h15⟩⟩ | ⟨a, ha, ⟨h16⟩⟩ | ⟨a, α, β, ha, ⟨h17⟩⟩ |
        ⟨α, β, hα, ⟨h18⟩⟩ | ⟨α, a, b, β, lam, hα, ⟨h19⟩⟩
      · exact Or.inr (Or.inl ⟨α, β, ⟨isoA.trans h15⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨isoA.trans h16⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, α, β, ha, ⟨isoA.trans h17⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, hα, ⟨isoA.trans h18⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨α, a, b, β, lam, hα, ⟨isoA.trans h19⟩⟩))))
  · obtain ⟨α, hα, ⟨φ⟩⟩ := prop_dim2_odd_degenerate hPN_B hdimB hdegB
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    rcases hbranch with ⟨D, ξ, b₀, hAdm, ⟨isoA⟩⟩ | ⟨D, ξ, b₀, c₀, μ, hAdm, ⟨isoA⟩⟩
    · have hAdm' := isEvenAdmissible_of_iso φ hAdm
      have hLift := evenDoubleExt_iso_of_base_iso φ D ξ b₀
      obtain ⟨β, ⟨h18⟩⟩ := iso_evenDoubleExt_A22_to_A4_18 hα hAdm'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, hα, ⟨(isoA.trans hLift).trans h18⟩⟩))))
    · have hAdm' := isOddAdmissibleOdd_of_iso φ hAdm
      have hLift := oddDoubleExtOdd_iso_of_base_iso φ D ξ b₀ c₀ μ
      rcases iso_oddDoubleExt_A22_to_model hα μ hAdm' with
        ⟨α', β', ⟨h15⟩⟩ | ⟨α', a', b', β', lam', hα', ⟨h19⟩⟩
      · exact Or.inr (Or.inl ⟨α', β', ⟨(isoA.trans hLift).trans h15⟩⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨α', a', b', β', lam', hα', ⟨(isoA.trans hLift).trans h19⟩⟩))))

private noncomputable def iso_modelA4_6_to_modelA4_14 (lam : K) :
    PseudoEuclideanIso (coordGrading (K := K) modelA4_6Par)
      (coordGrading (K := K) modelA4OddDegPar) (modelA4_6Mul lam) (modelA4_14Mul lam 0)
      modelA4_6Form modelA4OddDegForm := by
  let _ := decompositionCoordGrading (K := K) modelA4_6Par
  let v : Fin 4 → (Fin 4 → K) :=
    ![Pi.single 1 1, Pi.single 0 1, Pi.single 2 1, Pi.single 3 1]
  have hgram : ∀ i j, modelA4_6Form (v i) (v j) = modelA4OddDegMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v]
  have hdim4 : Module.finrank K (Fin 4 → K) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let bas := basisOfGramNondegenerate modelA4_6Form v modelA4OddDegMatrix hdim4 hgram
    modelA4OddDegMatrix_nd
  exact pseudoEuclideanIso_of_basis modelA4OddDegPar (modelA4_14Const lam 0) modelA4OddDegMatrix bas
    (fun k ↦ by
      fin_cases k <;> rw [basisOfGramNondegenerate_apply]
      · exact pi_single_mem_coordGrading_of_eq modelA4_6Par_one 1
      · exact pi_single_mem_coordGrading_of_eq modelA4_6Par_zero 1
      · exact pi_single_mem_coordGrading_of_eq modelA4_6Par_two 1
      · exact pi_single_mem_coordGrading_of_eq modelA4_6Par_three 1)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (ext k; fin_cases k <;> simp [bas, v, Fin.sum_univ_four]))
    (fun i j ↦ by simp [bas, hgram])

omit [CharZero K] [IsAlgClosed K] in
private lemma iso_zero_odd_dim4_to_A4_14 {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} (hPE : IsPseudoEuclideanSuperspace 𝒜 1 B)
    (hdim : Module.finrank K A = 4) :
    Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
      0 (modelA4_14Mul 0 0) B modelA4OddDegForm) := by
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hsplit : Module.finrank K ↥(𝒜 0) + Module.finrank K ↥(𝒜 1) = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (𝒜 0) (𝒜 1)
    rw [Superalgebra.sup_eq_top 𝒜, Superalgebra.inf_eq_bot 𝒜, finrank_top, finrank_bot,
      add_zero, hdim] at h
    exact h.symm
  have hdim0 : Module.finrank K ↥(𝒜 0) = 2 := by
    have heq := hPE.finrank_even_eq_finrank_odd; omega
  have hdim1 : Module.finrank K ↥(𝒜 1) = 2 := by
    have heq := hPE.finrank_even_eq_finrank_odd; omega
  let e0 : Module.Basis (Fin 2) K ↥(𝒜 0) :=
    (Module.finBasisOfFinrankEq K ↥(𝒜 0) hdim0)
  let pair : ↥(𝒜 1) →ₗ[K] Module.Dual K ↥(𝒜 0) :=
    { toFun := fun y ↦
        { toFun := fun x ↦ B x.1 y.1
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have hpair_inj : Function.Injective pair := (injective_iff_map_eq_zero pair).mpr fun y hy ↦ by
    refine Subtype.ext (hnd.2 y.1 fun x ↦ ?_)
    rw [← proj_zero_add_proj_one 𝒜 x, map_add, LinearMap.add_apply,
      (isHomogeneousForm_iff.mp hH) 1 1 _ y.1 (proj_mem 𝒜 1 x) y.2 (by decide), add_zero]
    exact LinearMap.congr_fun hy ⟨proj 𝒜 0 x, proj_mem 𝒜 0 x⟩
  have hpair_surj : Function.Surjective pair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdim0, hdim1])).mp hpair_inj
  obtain ⟨f0, hf0⟩ := hpair_surj (e0.dualBasis 0)
  obtain ⟨f1, hf1⟩ := hpair_surj (e0.dualBasis 1)
  have h0f0 : B (e0 0).1 f0.1 = 1 := by
    simpa [pair] using LinearMap.congr_fun hf0 (e0 0)
  have h1f0 : B (e0 1).1 f0.1 = 0 := by
    simpa [pair] using LinearMap.congr_fun hf0 (e0 1)
  have h0f1 : B (e0 0).1 f1.1 = 0 := by
    simpa [pair] using LinearMap.congr_fun hf1 (e0 0)
  have h1f1 : B (e0 1).1 f1.1 = 1 := by
    simpa [pair] using LinearMap.congr_fun hf1 (e0 1)
  have hsym : ∀ (x : ↥(𝒜 0)) (y : ↥(𝒜 1)), B y.1 x.1 = B x.1 y.1 := fun x y ↦ by
    simpa using (isSuperSymmForm_iff.mp hS) 0 1 x.1 y.1 x.2 y.2
  have h00 : ∀ x y : ↥(𝒜 0), B x.1 y.1 = 0 := fun x y ↦
    (isHomogeneousForm_iff.mp hH) 0 0 x.1 y.1 x.2 y.2 (by decide)
  have h11 : ∀ x y : ↥(𝒜 1), B x.1 y.1 = 0 := fun x y ↦
    (isHomogeneousForm_iff.mp hH) 1 1 x.1 y.1 x.2 y.2 (by decide)
  let v : Fin 4 → A := ![(e0 0).1, (e0 1).1, f1.1, f0.1]
  have hgram : ∀ i j, B (v i) (v j) = modelA4OddDegMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [v, h00, h11, hsym, h0f0, h1f0, h0f1, h1f1]
  let bas := basisOfGramNondegenerate B v modelA4OddDegMatrix hdim hgram modelA4OddDegMatrix_nd
  exact ⟨pseudoEuclideanIso_of_basis modelA4OddDegPar (modelA4_14Const 0 0) modelA4OddDegMatrix bas
    (fun k ↦ by fin_cases k <;> simp [bas, v, (e0 0).2, (e0 1).2, f0.2, f1.2])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j ↦ by simp [bas, hgram])⟩

/-- Full classification of 4-dimensional odd pseudo-Euclidean Novikov superalgebras over an
algebraically closed field of characteristic zero (combining the degenerate case
`theorem_dim4_odd_degenerate` and the non-degenerate case `theorem_de_24_dim4`, since `A^4_6(λ)`
is isomorphic to `A^4_{14}(λ, 0)` and the trivial algebra to `A^4_{14}(0, 0)`). -/
theorem theorem_dim4_odd {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hdim : Module.finrank K A = 4) :
    (∃ a α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_14Mul a α) B modelA4OddDegForm)) ∨
    (∃ α β : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_15Mul α β) B modelA4OddDegForm)) ∨
    (∃ a : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_16Mul a) B modelA4OddDegForm)) ∨
    (∃ a α β : K, a ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_17Mul a α β) B modelA4OddDegForm)) ∨
    (∃ α β : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
        mul (modelA4_18Mul α β) B modelA4OddDegForm)) ∨
    (∃ α a b β lam : K, α ≠ 0 ∧
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) modelA4OddDegPar)
          mul (modelA4_19Mul α a b β lam) B modelA4OddDegForm)) := by
  by_cases hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) = ⊥
  · obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPN
    obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
    have hnd : (B.restrict (prodSubmodule mul)).Nondegenerate :=
      (restrict_nondegenerate_iff_disjoint_orthogonal hH hS
        (isGradedSubmodule_prodSubmodule 𝒜 hNov.isLieAdmissibleSuper.1)).mpr
        (disjoint_iff.mpr hdeg)
    rcases theorem_de_24_dim4 hPN hdim hnd with rfl | ⟨lam, _, ⟨h6⟩⟩
    · exact Or.inl ⟨0, 0, iso_zero_odd_dim4_to_A4_14 hPE hdim⟩
    · exact Or.inl ⟨lam, 0, ⟨h6.trans (iso_modelA4_6_to_modelA4_14 lam)⟩⟩
  · exact theorem_dim4_odd_degenerate hPN hdim hdeg

end ClassificationOdd4

end Papers.arxiv_2605_20775
