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

public import Papers.arxiv_2605_20775.ClassificationNonDegBase
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Section 6.1 (Part 2): Even 4-Dimensional Non-Degenerate Classification

Coordinate models `A^4_2`, `A^4_3`, `A^4_4`, `A^4_5` with all their bilinear forms and the
classification of 4-dimensional even pseudo-Euclidean Novikov superalgebras with non-degenerate
`A • A` (Section 6.1, Theorem at lines 3062–3452) from Saïd Benayadi, Sofiane Bouarroudj, and
Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties*
(`arXiv:2605.20775`).

## Main declarations

- Coordinate models and validity (`IsPseudoEuclideanNovikovSuper` and non-degeneracy of `A • A`):
  - `modelA4_2Par`, `modelA4_2Const`, `modelA4_2Mul`, `formA4_2_1`, `formA4_2_2`, `formA4_2_3`
  - `modelA4OddPar`, `modelA4_3Const`, `modelA4_3Mul`, `formA4_3_1`, `formA4_3_2`
  - `modelA4_4Const`, `modelA4_4Mul`, `formA4_4_1`, `formA4_4_2`
  - `modelA4_5Const`, `modelA4_5Mul`, `formA4_5_1`, `formA4_5_2`, `formA4_5_3`
- Classification theorem: `theorem_dim4_even_nondegenerate`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 6.1:
  Theorem (lines 3062–3452).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma eq_zero_of_eq_neg {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) : a = 0 :=
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a)).resolve_left two_ne_zero

private lemma mul_eq_zero_of_prodSubmodule_eq_bot {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {mul : A →ₗ[K] A →ₗ[K] A} (h : prodSubmodule mul = ⊥) : mul = 0 :=
  LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    (Submodule.mem_bot K).mp (h ▸ mul_mem_prodSubmodule _ u v)

private lemma prodSubmodule_ne_top_of_mul_ne_zero {K A : Type*} [Field K] [CharZero K]
    [AddCommGroup A] [Module K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (h : mul ≠ 0) : prodSubmodule mul ≠ ⊤ :=
  fun htop ↦ h (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
    hPEN.derived_and_prod_properties.1 u (htop.symm ▸ trivial) v)

private lemma finrank_subGrading_split {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) :
    Module.finrank K ↥(subGrading 𝒜 S 0) + Module.finrank K ↥(subGrading 𝒜 S 1) =
      Module.finrank K S := by
  let _ := decompositionSubGrading 𝒜 hgr
  have h := Submodule.finrank_sup_add_finrank_inf_eq (subGrading 𝒜 S 0) (subGrading 𝒜 S 1)
  rw [Superalgebra.sup_eq_top (subGrading 𝒜 S), Superalgebra.inf_eq_bot (subGrading 𝒜 S),
    finrank_top, finrank_bot, add_zero] at h; exact h.symm

private lemma subGrading_le_of_finrank_zero {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {S : Submodule K A} (hgr : IsGradedSubmodule 𝒜 S) (i j : ZMod 2) (hne : i ≠ j)
    (hz : Module.finrank K ↥(subGrading 𝒜 S j) = 0) : S ≤ 𝒜 i := fun x hx ↦ by
  let _ := decompositionSubGrading 𝒜 hgr
  have hsub : Subsingleton ↥(subGrading 𝒜 S j) := Module.finrank_zero_iff.mp hz
  have hj : proj 𝒜 j x = 0 := congrArg (fun w : subGrading 𝒜 S j ↦ (w.1 : A))
    (@Subsingleton.elim _ hsub
      ⟨⟨proj 𝒜 j x, hgr j x hx⟩, mem_subGrading_iff.mpr (proj_mem 𝒜 j x)⟩ 0)
  rw [← proj_zero_add_proj_one 𝒜 x]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    first | exact absurd rfl hne |
      (rw [hj, add_zero]; exact proj_mem 𝒜 0 x) | (rw [hj, zero_add]; exact proj_mem 𝒜 1 x)

private lemma span_pair_eq_of_finrank_two {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {S : Submodule K A} (hdim : Module.finrank K S = 2) {e₁ e₂ : A}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hli : LinearIndependent K ![e₁, e₂]) :
    S = Submodule.span K {e₁, e₂} := by
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.insert_subset he₁ (Set.singleton_subset_iff.mpr he₂))) ?_).symm
  have hr : Set.range ![e₁, e₂] = {e₁, e₂} := by ext x; simp [eq_comm, or_comm]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, hdim]

private lemma linearIndependent_coe_of_sub {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {S : Submodule K A} {e₁ e₂ : S} (hli : LinearIndependent K ![e₁, e₂]) :
    LinearIndependent K ![e₁.1, e₂.1] :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦
    (Fintype.linearIndependent_iff.mp hli) c (Subtype.ext (by simpa [Fin.sum_univ_two] using hc)) i

private lemma det_sub_one_ne_zero {K : Type*} [Field K] (α : K) :
    (1 : K) * (α ^ 2 - 1) - (-α) * (-α) ≠ 0 := by
  have h : (1 : K) * (α ^ 2 - 1) - (-α) * (-α) = -1 := by ring
  rw [h]; exact neg_ne_zero.mpr one_ne_zero

private lemma det_add_one_ne_zero {K : Type*} [Field K] (γ : K) :
    (1 : K) * (γ ^ 2 + 1) - (-γ) * (-γ) ≠ 0 := by
  have h : (1 : K) * (γ ^ 2 + 1) - (-γ) * (-γ) = 1 := by ring
  rw [h]; exact one_ne_zero

private lemma coordForm_right_zero_of_left_zero {K : Type*} [Field K] {n : ℕ}
    {par : Fin n → ZMod 2} {p : ZMod 2} {M : Matrix (Fin n) (Fin n) K}
    (hPE : IsPseudoEuclideanSuperspace (coordGrading par) p (coordForm M))
    {i : Fin n} {x : Fin n → K} (h : coordForm M (Pi.single i 1) x = 0) :
    coordForm M x (Pi.single i 1) = 0 := by
  let _ := decompositionCoordGrading (K := K) par
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  rw [← proj_zero_add_proj_one (coordGrading par) x, map_add, LinearMap.add_apply]
  have hc : ∀ a : ZMod 2, coordForm M (proj (coordGrading par) a x) (Pi.single i 1) = 0 := fun a ↦
    by rw [(isSuperSymmForm_iff.mp hS) (par i) a (Pi.single i 1) (proj (coordGrading par) a x)
          (pi_single_mem_coordGrading i 1) (proj_mem _ a x)]
       suffices h0 : coordForm M (Pi.single i 1) (proj (coordGrading par) a x) = 0 by
         rw [h0, smul_zero]
       by_cases ha : a = par i + p
       · subst ha; rw [← hH.apply_right_eq_proj (pi_single_mem_coordGrading i 1) x, h]
       · exact (isHomogeneousForm_iff.mp hH) (par i) a (Pi.single i 1)
           (proj (coordGrading par) a x) (pi_single_mem_coordGrading i 1) (proj_mem _ a x)
           fun heq ↦ ha (by
             rw [← heq, ← add_assoc, (by decide : ∀ z : ZMod 2, z + z = 0), zero_add])
  rw [hc 0, hc 1, add_zero]

private lemma pi_single_mem_prodSubmodule_of_mul {K : Type*} [Field K] {n : ℕ}
    {mul : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {i j k : Fin n} {a : K} (ha : a ≠ 0)
    (hm : mul (Pi.single i 1) (Pi.single j 1) = a • Pi.single k 1) :
    Pi.single k (1 : K) ∈ prodSubmodule mul := by
  have hsm := Submodule.smul_mem (prodSubmodule mul) a⁻¹
    (mul_mem_prodSubmodule mul (Pi.single i 1) (Pi.single j 1))
  rwa [hm, smul_smul, inv_mul_cancel₀ ha, one_smul] at hsm

private lemma prodSubmodule_nondegenerate_of_basis_two {K : Type*} [Field K] {n : ℕ}
    (par : Fin n → ZMod 2) (p : ZMod 2) (M : Matrix (Fin n) (Fin n) K)
    (mul : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hPE : IsPseudoEuclideanSuperspace (coordGrading (K := K) par) p (coordForm M))
    (hmul : IsHomogeneousBilinearMap (coordGrading (K := K) par) 0 mul)
    {i₁ i₂ : Fin n} (hi₁ : Pi.single i₁ (1 : K) ∈ prodSubmodule mul)
    (hi₂ : Pi.single i₂ (1 : K) ∈ prodSubmodule mul)
    (hsp : prodSubmodule mul ≤ Submodule.span K {Pi.single i₁ (1 : K), Pi.single i₂ (1 : K)})
    (hnd2 : ∀ x : Fin n → K, x ∈ Submodule.span K {Pi.single i₁ (1 : K), Pi.single i₂ (1 : K)} →
      coordForm M x (Pi.single i₁ 1) = 0 → coordForm M x (Pi.single i₂ 1) = 0 → x = 0) :
    ((coordForm M).restrict (prodSubmodule mul)).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) par
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  let _ := decompositionSubGrading (coordGrading (K := K) par)
    (isGradedSubmodule_prodSubmodule (coordGrading (K := K) par) hmul)
  have hHP : IsHomogeneousForm (subGrading (coordGrading par) (prodSubmodule mul)) p
      ((coordForm M).restrict (prodSubmodule mul)) :=
    isHomogeneousForm_iff.mpr fun _ _ _ _ hx hy hij ↦
      (isHomogeneousForm_iff.mp hH) _ _ _ _ hx hy hij
  have hSP : IsSuperSymmForm (subGrading (coordGrading par) (prodSubmodule mul))
      ((coordForm M).restrict (prodSubmodule mul)) :=
    isSuperSymmForm_iff.mpr fun _ _ _ _ hx hy ↦ (isSuperSymmForm_iff.mp hS) _ _ _ _ hx hy
  refine (nondegenerate_iff_separatingRight hHP hSP).mpr fun x hx ↦ Subtype.ext ?_
  exact hnd2 x.1 (hsp x.2)
    (coordForm_right_zero_of_left_zero hPE (by simpa using hx ⟨Pi.single i₁ 1, hi₁⟩))
    (coordForm_right_zero_of_left_zero hPE (by simpa using hx ⟨Pi.single i₂ 1, hi₂⟩))

private lemma linearIndependent_orthonormal_pair {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {B : LinearMap.BilinForm K A} {u v : A} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h11 : B u u = a) (h22 : B v v = b) (h12 : B u v = 0) (h21 : B v u = 0) :
    LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc1 := congrArg (B u) hc; have hc2 := congrArg (B v) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    smul_eq_mul, h11, h12, h21, h22, map_zero, mul_zero, add_zero, zero_add] at hc1 hc2
  fin_cases i
  · exact (mul_eq_zero.mp hc1).resolve_right ha
  · exact (mul_eq_zero.mp hc2).resolve_right hb

private lemma pseudoEuclideanIso_of_gram {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] {n : ℕ} {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {mul : A →ₗ[K] A →ₗ[K] A} {B : LinearMap.BilinForm K A} (par : Fin n → ZMod 2)
    (c : Fin n → Fin n → Fin n → K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → A)
    (hdim : Module.finrank K A = n) (hgram : ∀ i j, B (v i) (v j) = M i j)
    (hnd : ∀ x : Fin n → K, (∀ i, ∑ j, M i j * x j = 0) → x = 0) (hpar : ∀ k, v k ∈ 𝒜 (par k))
    (hmul : ∀ i j, mul (v i) (v j) = ∑ k, c i j k • v k) :
    Nonempty (PseudoEuclideanIso 𝒜 (coordGrading (K := K) par) mul (coordMul c) B (coordForm M)) :=
  let e := basisOfGramNondegenerate B v M hdim hgram hnd
  ⟨pseudoEuclideanIso_of_basis par c M e
    (fun k ↦ by rw [basisOfGramNondegenerate_apply]; exact hpar k)
    (fun i j ↦ by simp only [e, basisOfGramNondegenerate_apply]; exact hmul i j)
    (fun i j ↦ by
      rw [basisOfGramNondegenerate_apply, basisOfGramNondegenerate_apply]; exact hgram i j)⟩

/-! ### Explicit 4-dimensional even coordinate models `A^4_2`, `A^4_3`, `A^4_4`, `A^4_5` -/

section Models
variable {K : Type*} [Field K]

/-! #### Model `A^4_2(λ, ε)` with forms `1`, `2`, `3` -/

/-- Parity assignment `![0, 0, 0, 0]` for the 4-dimensional purely even model `A^4_2(λ, ε)`
with basis `(e₁, e₂, f₁, f₂)`. -/
def modelA4_2Par : Fin 4 → ZMod 2 := fun _ ↦ 0
theorem modelA4_2Par_def (k : Fin 4) : modelA4_2Par k = 0 := by rfl
@[simp] theorem modelA4_2Par_apply (k : Fin 4) : modelA4_2Par k = 0 := by rfl

/-- Structure constants for `A^4_2(λ, ε)`: `f₁ • e₁ = λ e₂`, `f₁ • e₂ = -ε λ e₁`. -/
def modelA4_2Const (lam eps : K) (i j k : Fin 4) : K :=
  if i = 2 ∧ j = 0 ∧ k = 1 then lam else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0
theorem modelA4_2Const_def (lam eps : K) (i j k : Fin 4) : modelA4_2Const lam eps i j k =
    if i = 2 ∧ j = 0 ∧ k = 1 then lam else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0 :=
  by rfl
@[simp] theorem modelA4_2Const_apply (lam eps : K) (i j k : Fin 4) :
    modelA4_2Const lam eps i j k = if i = 2 ∧ j = 0 ∧ k = 1 then lam
      else if i = 2 ∧ j = 1 ∧ k = 0 then -(eps * lam) else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_2(λ, ε)`. -/
def modelA4_2Mul (lam eps : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_2Const lam eps)
theorem modelA4_2Mul_def (lam eps : K) :
    modelA4_2Mul lam eps = coordMul (modelA4_2Const lam eps) := by rfl
@[simp] theorem modelA4_2Mul_apply (lam eps : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_2Mul lam eps x y k =
      if k = 0 then -(eps * lam) * (x 2 * y 1) else if k = 1 then lam * (x 2 * y 0) else 0 := by
  simp only [modelA4_2Mul, coordMul_apply, Fin.sum_univ_four, modelA4_2Const_apply]
  fin_cases k <;> simp <;> ring

/-- Block-diagonal Gram matrix `diag(1, ε)` on `{e₁, e₂}` and `[[a, b], [b, d]]` on `{f₁, f₂}`
for the purely even 4-dimensional models. -/
def evenBlockMatrix (eps a b d : K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then eps
  else if i = 2 ∧ j = 2 then a else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then b
  else if i = 3 ∧ j = 3 then d else 0

private lemma evenBlockMatrix_nd {eps a b d : K} (heps : eps ≠ 0) (hdet : a * d - b * b ≠ 0) :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, evenBlockMatrix eps a b d i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, evenBlockMatrix, Matrix.of_apply] at h0 h1 h2 h3
    have h2' : a * x 2 + b * x 3 = 0 := by simpa using h2
    have h3' : b * x 2 + d * x 3 = 0 := by simpa using h3
    fin_cases k
    · simpa using h0
    · exact (mul_eq_zero.mp (by simpa using h1)).resolve_left heps
    · exact (mul_eq_zero.mp (show (a * d - b * b) * x 2 = 0 by
        linear_combination d * h2' - b * h3')).resolve_left hdet
    · exact (mul_eq_zero.mp (show (a * d - b * b) * x 3 = 0 by
        linear_combination a * h3' - b * h2')).resolve_left hdet

private lemma isPseudoEuclideanNovikovSuper_modelA4_2_of_block {lam eps a b d : K}
    (heps : eps ≠ 0) (hdet : a * d - b * b ≠ 0) :
    let _ := decompositionCoordGrading (K := K) modelA4_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_2Par) 0
      (coordForm (evenBlockMatrix eps a b d)) (modelA4_2Mul lam eps) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4_2Par 0 (evenBlockMatrix eps a b d)
      (fun _ _ hij ↦ absurd (by simp) hij)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [evenBlockMatrix])
      (evenBlockMatrix_nd heps hdet),
    isNovikovSuper_coordMul_of_const modelA4_2Par (modelA4_2Const lam eps)
      (fun _ _ _ h ↦ absurd (by simp) h) (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four, modelA4_2Const_apply]; fin_cases i <;> fin_cases j <;> simp)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four, modelA4_2Const_apply, modelA4_2Par_apply,
          koszulSign_zero_left, one_smul]; fin_cases i <;> fin_cases j <;> simp),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4_2Par (evenBlockMatrix eps a b d)
      (modelA4_2Const lam eps) fun i j l ↦ by
        simp only [Fin.sum_univ_four, modelA4_2Const_apply, evenBlockMatrix, Matrix.of_apply,
          modelA4_2Par_apply, koszulSign_zero_left, one_smul]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [mul_comm]⟩

private lemma prodSubmodule_nondegenerate_modelA4_2_of_block {lam eps a b d : K}
    (hlam : lam ≠ 0) (heps : eps ≠ 0) (hdet : a * d - b * b ≠ 0) :
    ((coordForm (evenBlockMatrix eps a b d)).restrict
      (prodSubmodule (modelA4_2Mul lam eps))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA4_2Par
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp
    (isPseudoEuclideanNovikovSuper_modelA4_2_of_block (lam := lam) heps hdet)
  refine prodSubmodule_nondegenerate_of_basis_two modelA4_2Par 0 (evenBlockMatrix eps a b d)
    (modelA4_2Mul lam eps) hPN.1 hPN.2.1.isLieAdmissibleSuper.1 (i₁ := 0) (i₂ := 1)
    (pi_single_mem_prodSubmodule_of_mul (i := 2) (j := 1) (k := 0)
      (neg_ne_zero.mpr (mul_ne_zero heps hlam)) (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 2) (j := 0) (k := 1) hlam
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨-(eps * lam) * (u 2 * v 1), lam * (u 2 * v 0), by ext i; fin_cases i <;> simp⟩)
    fun x hx h0 h1 ↦ by
      obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp hx
      ext k; fin_cases k
      · simpa [Fin.sum_univ_four, evenBlockMatrix] using h0
      · exact (mul_eq_zero.mp (by
          simpa [Fin.sum_univ_four, evenBlockMatrix] using h1)).resolve_right heps
      · simpa using (congrFun hab 2).symm
      · simpa using (congrFun hab 3).symm

/-- First bilinear form on `A^4_2`: `e₁^*⊗e₁^* + ε e₂^*⊗e₂^* + f₁^*⊗f₁^* + f₂^*⊗f₂^*`. -/
def formA4_2_1 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (evenBlockMatrix eps 1 0 1)
theorem formA4_2_1_def (eps : K) :
    formA4_2_1 eps = coordForm (evenBlockMatrix eps 1 0 1) := by rfl
@[simp] theorem formA4_2_1_apply (eps : K) (x y : Fin 4 → K) :
    formA4_2_1 eps x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 2 + x 3 * y 3 := by
  simp [formA4_2_1, evenBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_2(λ, ε)` with form `1` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_2_1 {lam eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_2Par) 0
      (formA4_2_1 eps) (modelA4_2Mul lam eps) :=
  isPseudoEuclideanNovikovSuper_modelA4_2_of_block (by rcases heps with rfl | rfl <;> simp)
    (by norm_num)

/-- `A • A` is non-degenerate in `A^4_2(λ, ε)` with form `1` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_2_1 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_2_1 eps).restrict (prodSubmodule (modelA4_2Mul lam eps))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_2_of_block hlam (by rcases heps with rfl | rfl <;> simp)
    (by norm_num)

/-- Second bilinear form on `A^4_2`:
`e₁^*⊗e₁^* + ε e₂^*⊗e₂^* + f₁^*⊗f₁^* - α f₁^*⊙f₂^* + (α² - 1) f₂^*⊗f₂^*`. -/
def formA4_2_2 (eps α : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (evenBlockMatrix eps 1 (-α) (α ^ 2 - 1))
theorem formA4_2_2_def (eps α : K) :
    formA4_2_2 eps α = coordForm (evenBlockMatrix eps 1 (-α) (α ^ 2 - 1)) := by rfl
@[simp] theorem formA4_2_2_apply (eps α : K) (x y : Fin 4 → K) :
    formA4_2_2 eps α x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 2 -
      α * (x 2 * y 3 + x 3 * y 2) + (α ^ 2 - 1) * (x 3 * y 3) := by
  simp [formA4_2_2, evenBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_2(λ, ε)` with form `2` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_2_2 {lam eps : K} (α : K)
    (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_2Par) 0
      (formA4_2_2 eps α) (modelA4_2Mul lam eps) :=
  isPseudoEuclideanNovikovSuper_modelA4_2_of_block (by rcases heps with rfl | rfl <;> simp)
    (det_sub_one_ne_zero α)

/-- `A • A` is non-degenerate in `A^4_2(λ, ε)` with form `2` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_2_2 {lam eps : K} (α : K) (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_2_2 eps α).restrict (prodSubmodule (modelA4_2Mul lam eps))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_2_of_block hlam (by rcases heps with rfl | rfl <;> simp)
    (det_sub_one_ne_zero α)

/-- Third bilinear form on `A^4_2`: `e₁^*⊗e₁^* + ε e₂^*⊗e₂^* - f₁^*⊗f₁^* + f₂^*⊗f₂^*`. -/
def formA4_2_3 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (evenBlockMatrix eps (-1) 0 1)
theorem formA4_2_3_def (eps : K) :
    formA4_2_3 eps = coordForm (evenBlockMatrix eps (-1) 0 1) := by rfl
@[simp] theorem formA4_2_3_apply (eps : K) (x y : Fin 4 → K) :
    formA4_2_3 eps x y = x 0 * y 0 + eps * (x 1 * y 1) - x 2 * y 2 + x 3 * y 3 := by
  simp [formA4_2_3, evenBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_2(λ, ε)` with form `3` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_2_3 {lam eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4_2Par) 0
      (formA4_2_3 eps) (modelA4_2Mul lam eps) :=
  isPseudoEuclideanNovikovSuper_modelA4_2_of_block (by rcases heps with rfl | rfl <;> simp)
    (by norm_num)

/-- `A • A` is non-degenerate in `A^4_2(λ, ε)` with form `3` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_2_3 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_2_3 eps).restrict (prodSubmodule (modelA4_2Mul lam eps))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_2_of_block hlam (by rcases heps with rfl | rfl <;> simp)
    (by norm_num)

/-! #### Shared `(2|2)` infrastructure for `A^4_3`, `A^4_4`, `A^4_5` -/

/-- Parity assignment `![0, 0, 1, 1]` for the `(2|2)` models `A^4_3`, `A^4_4`, `A^4_5`
with homogeneous basis `(f₁, f₂ | e₁, e₂)`. -/
def modelA4OddPar : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem modelA4OddPar_def : modelA4OddPar = ![0, 0, 1, 1] := by rfl
@[simp] theorem modelA4OddPar_zero : modelA4OddPar 0 = 0 := by rfl
@[simp] theorem modelA4OddPar_one : modelA4OddPar 1 = 0 := by rfl
@[simp] theorem modelA4OddPar_two : modelA4OddPar 2 = 1 := by rfl
@[simp] theorem modelA4OddPar_three : modelA4OddPar 3 = 1 := by rfl

/-- Block-diagonal Gram matrix `[[a, b], [b, d]]` on even `{f₁, f₂}` and symplectic
`[[0, s], [-s, 0]]` on odd `{e₁, e₂}` for the `(2|2)` 4-dimensional models. -/
def oddBlockMatrix (a b d s : K) : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦
  if i = 0 ∧ j = 0 then a else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then b
  else if i = 1 ∧ j = 1 then d else if i = 2 ∧ j = 3 then s
  else if i = 3 ∧ j = 2 then -s else 0

private lemma oddBlockMatrix_nd {a b d s : K} (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0) :
    ∀ x : Fin 4 → K, (∀ i, ∑ j, oddBlockMatrix a b d s i j * x j = 0) → x = 0 := fun x hx ↦
  funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Fin.sum_univ_four, oddBlockMatrix, Matrix.of_apply] at h0 h1 h2 h3
    have h0' : a * x 0 + b * x 1 = 0 := by simpa using h0
    have h1' : b * x 0 + d * x 1 = 0 := by simpa using h1
    fin_cases k
    · exact (mul_eq_zero.mp (show (a * d - b * b) * x 0 = 0 by
        linear_combination d * h0' - b * h1')).resolve_left hdet
    · exact (mul_eq_zero.mp (show (a * d - b * b) * x 1 = 0 by
        linear_combination a * h1' - b * h0')).resolve_left hdet
    · exact (mul_eq_zero.mp (by simpa using h3)).resolve_left (neg_ne_zero.mpr hs)
    · exact (mul_eq_zero.mp (by simpa using h2)).resolve_left hs

private lemma isPseudoEuclideanSuperspace_oddBlock {a b d s : K} (hdet : a * d - b * b ≠ 0)
    (hs : s ≠ 0) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanSuperspace (coordGrading (K := K) modelA4OddPar) 0
      (coordForm (oddBlockMatrix a b d s)) := by
  intro _
  exact isPseudoEuclideanSuperspace_coordForm_of_matrix modelA4OddPar 0 (oddBlockMatrix a b d s)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [oddBlockMatrix, show (1 : ZMod 2) + 1 = 0 by decide])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [oddBlockMatrix])
    (oddBlockMatrix_nd hdet hs)

private lemma isPseudoEuclideanNovikovSuper_modelA4Odd_of_block {a b d s : K}
    (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0) (c : Fin 4 → Fin 4 → Fin 4 → K)
    (hi0 : ∀ i j k, i ≠ 0 → c i j k = 0)
    (hjk : ∀ j k, (j = 0 ∨ j = 1) ∨ (k = 0 ∨ k = 1) → c 0 j k = 0)
    (htr : c 0 2 2 + c 0 3 3 = 0) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (coordForm (oddBlockMatrix a b d s)) (coordMul c) := by
  intro _
  have hc0 : ∀ j, c 0 j 0 = 0 := fun j ↦ hjk j 0 (Or.inr (Or.inl rfl))
  have hc1 : ∀ j, c 0 j 1 = 0 := fun j ↦ hjk j 1 (Or.inr (Or.inr rfl))
  have h0k : ∀ k, c 0 0 k = 0 := fun k ↦ hjk 0 k (Or.inl (Or.inl rfl))
  have h1k : ∀ k, c 0 1 k = 0 := fun k ↦ hjk 1 k (Or.inl (Or.inr rfl))
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_oddBlock hdet hs,
    isNovikovSuper_coordMul_of_const modelA4OddPar c
      (fun i j k h ↦ by
        by_cases hi : i = 0
        · subst hi; fin_cases j <;> fin_cases k <;>
            first | (exfalso; revert h; decide) | exact hjk _ _ (by simp)
        · exact hi0 i j k hi)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four]; by_cases hi : i = 0
        · subst hi; simp [hc0 j, hi0 1 _ _ (by decide), hi0 2 _ _ (by decide),
            hi0 3 _ _ (by decide)]
        · simp [hi0 i j _ hi])
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_four]; by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj; simp
        · subst hi; simp [hi0 j _ _ hj, hc0, hc1]
        · subst hj; simp [hi0 i _ _ hi, hc0, hc1]
        · simp [hi0 i _ _ hi, hi0 j _ _ hj]),
    isLeftMulSkew_coordForm_coordMul_of_const modelA4OddPar (oddBlockMatrix a b d s) c
      fun i j l ↦ by
        by_cases hi : i = 0
        · subst hi; simp only [Fin.sum_univ_four, oddBlockMatrix, Matrix.of_apply,
            modelA4OddPar_zero, koszulSign_zero_left, one_smul]
          fin_cases j <;> fin_cases l <;>
            simp only [hc0, hc1, h0k, h1k, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
              and_false, and_true, and_self, or_self, or_false, false_or, ↓reduceIte,
              mul_zero, zero_mul, add_zero, zero_add] <;>
            first | linear_combination s * htr | linear_combination -s * htr | ring
        · simp [hi0 i _ _ hi]⟩

private lemma prodSubmodule_nondegenerate_modelA4Odd_of_block {a b d s : K}
    (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0)
    (mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K))
    (hmul : IsHomogeneousBilinearMap (coordGrading (K := K) modelA4OddPar) 0 mul)
    (h2 : Pi.single 2 (1 : K) ∈ prodSubmodule mul)
    (h3 : Pi.single 3 (1 : K) ∈ prodSubmodule mul)
    (hsp : prodSubmodule mul ≤ Submodule.span K {Pi.single 2 (1 : K), Pi.single 3 1}) :
    ((coordForm (oddBlockMatrix a b d s)).restrict (prodSubmodule mul)).Nondegenerate :=
  prodSubmodule_nondegenerate_of_basis_two modelA4OddPar 0 (oddBlockMatrix a b d s) mul
    (isPseudoEuclideanSuperspace_oddBlock hdet hs) hmul (i₁ := 2) (i₂ := 3) h2 h3 hsp
    fun x hx h2' h3' ↦ by
      obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp hx
      have hx0 : x 0 = 0 := by simpa using (congrFun hab 0).symm
      have hx1 : x 1 = 0 := by simpa using (congrFun hab 1).symm
      ext k; fin_cases k
      · exact hx0
      · exact hx1
      · exact (mul_eq_zero.mp (by
          simpa [Fin.sum_univ_four, oddBlockMatrix, hx0, hx1] using h3')).resolve_right hs
      · exact (mul_eq_zero.mp (by
          simpa [Fin.sum_univ_four, oddBlockMatrix, hx0, hx1] using h2')).resolve_right
          (neg_ne_zero.mpr hs)

/-! #### Model `A^4_3(λ, ε)` with forms `1`, `2` -/

/-- Structure constants for `A^4_3(λ, ε)` on `(f₁, f₂ | e₁, e₂)`:
`f₁ • e₁ = λ e₂`, `f₁ • e₂ = -ε λ e₁`. -/
def modelA4_3Const (lam eps : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 2 ∧ k = 3 then lam else if i = 0 ∧ j = 3 ∧ k = 2 then -(eps * lam) else 0
theorem modelA4_3Const_def (lam eps : K) (i j k : Fin 4) : modelA4_3Const lam eps i j k =
    if i = 0 ∧ j = 2 ∧ k = 3 then lam else if i = 0 ∧ j = 3 ∧ k = 2 then -(eps * lam) else 0 :=
  by rfl
@[simp] theorem modelA4_3Const_apply (lam eps : K) (i j k : Fin 4) :
    modelA4_3Const lam eps i j k = if i = 0 ∧ j = 2 ∧ k = 3 then lam
      else if i = 0 ∧ j = 3 ∧ k = 2 then -(eps * lam) else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_3(λ, ε)`. -/
def modelA4_3Mul (lam eps : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_3Const lam eps)
theorem modelA4_3Mul_def (lam eps : K) :
    modelA4_3Mul lam eps = coordMul (modelA4_3Const lam eps) := by rfl
@[simp] theorem modelA4_3Mul_apply (lam eps : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_3Mul lam eps x y k =
      if k = 2 then -(eps * lam) * (x 0 * y 3) else if k = 3 then lam * (x 0 * y 2) else 0 := by
  simp only [modelA4_3Mul, coordMul_apply, Fin.sum_univ_four, modelA4_3Const_apply]
  fin_cases k <;> simp <;> ring

private lemma prodSubmodule_nondegenerate_modelA4_3_of_block {lam eps a b d s : K}
    (hlam : lam ≠ 0) (heps : eps = 1 ∨ eps = -1) (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0) :
    ((coordForm (oddBlockMatrix a b d s)).restrict
      (prodSubmodule (modelA4_3Mul lam eps))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA4OddPar
  have heps_nz : eps ≠ 0 := by rcases heps with rfl | rfl <;> simp
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp
    (isPseudoEuclideanNovikovSuper_modelA4Odd_of_block hdet hs (modelA4_3Const lam eps)
      (fun _ _ _ hi ↦ by simp [hi])
      (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp))
  exact prodSubmodule_nondegenerate_modelA4Odd_of_block hdet hs
    (modelA4_3Mul lam eps) hPN.2.1.isLieAdmissibleSuper.1
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 3) (k := 2)
      (neg_ne_zero.mpr (mul_ne_zero heps_nz hlam)) (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 2) (k := 3) hlam
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨-(eps * lam) * (u 0 * v 3), lam * (u 0 * v 2), by ext i; fin_cases i <;> simp⟩)

/-- First bilinear form on `A^4_3`: `-e₁^*⊙e₂^* + f₁^*⊗f₁^* + f₂^*⊗f₂^*`. -/
def formA4_3_1 : LinearMap.BilinForm K (Fin 4 → K) := coordForm (oddBlockMatrix 1 0 1 1)
theorem formA4_3_1_def : formA4_3_1 (K := K) = coordForm (oddBlockMatrix 1 0 1 1) := by rfl
@[simp] theorem formA4_3_1_apply (x y : Fin 4 → K) :
    formA4_3_1 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_3_1, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_3(λ, ε)` with form `1` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_3_1 (lam eps : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      formA4_3_1 (modelA4_3Mul lam eps) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (by norm_num) one_ne_zero
    (modelA4_3Const lam eps) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_3(λ, ε)` with form `1` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_3_1 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_3_1 (K := K)).restrict (prodSubmodule (modelA4_3Mul lam eps))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_3_of_block hlam heps (by norm_num) one_ne_zero

/-- Second bilinear form on `A^4_3`:
`e₁^*⊙e₂^* + f₁^*⊗f₁^* - α f₁^*⊙f₂^* + (α² - 1) f₂^*⊗f₂^*`. -/
def formA4_3_2 (α : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (oddBlockMatrix 1 (-α) (α ^ 2 - 1) (-1))
theorem formA4_3_2_def (α : K) :
    formA4_3_2 α = coordForm (oddBlockMatrix 1 (-α) (α ^ 2 - 1) (-1)) := by rfl
@[simp] theorem formA4_3_2_apply (α : K) (x y : Fin 4 → K) :
    formA4_3_2 α x y = x 0 * y 0 - α * (x 0 * y 1 + x 1 * y 0) + (α ^ 2 - 1) * (x 1 * y 1) -
      x 2 * y 3 + x 3 * y 2 := by
  simp [formA4_3_2, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_3(λ, ε)` with form `2` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_3_2 (lam eps α : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_3_2 α) (modelA4_3Mul lam eps) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (det_sub_one_ne_zero α)
    (neg_ne_zero.mpr one_ne_zero) (modelA4_3Const lam eps) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_3(λ, ε)` with form `2` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_3_2 {lam eps : K} (α : K) (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_3_2 α).restrict (prodSubmodule (modelA4_3Mul lam eps))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_3_of_block hlam heps (det_sub_one_ne_zero α)
    (neg_ne_zero.mpr one_ne_zero)

/-! #### Model `A^4_4(λ)` with forms `1`, `2` -/

/-- Structure constants for `A^4_4(λ)` on `(f₁, f₂ | e₁, e₂)`:
`f₁ • e₁ = λ e₁`, `f₁ • e₂ = -λ e₂`. -/
def modelA4_4Const (lam : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 2 ∧ k = 2 then lam else if i = 0 ∧ j = 3 ∧ k = 3 then -lam else 0
theorem modelA4_4Const_def (lam : K) (i j k : Fin 4) : modelA4_4Const lam i j k =
    if i = 0 ∧ j = 2 ∧ k = 2 then lam else if i = 0 ∧ j = 3 ∧ k = 3 then -lam else 0 := by rfl
@[simp] theorem modelA4_4Const_apply (lam : K) (i j k : Fin 4) : modelA4_4Const lam i j k =
    if i = 0 ∧ j = 2 ∧ k = 2 then lam else if i = 0 ∧ j = 3 ∧ k = 3 then -lam else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_4(λ)`. -/
def modelA4_4Mul (lam : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_4Const lam)
theorem modelA4_4Mul_def (lam : K) : modelA4_4Mul lam = coordMul (modelA4_4Const lam) := by rfl
@[simp] theorem modelA4_4Mul_apply (lam : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_4Mul lam x y k =
      if k = 2 then lam * (x 0 * y 2) else if k = 3 then -lam * (x 0 * y 3) else 0 := by
  simp only [modelA4_4Mul, coordMul_apply, Fin.sum_univ_four, modelA4_4Const_apply]
  fin_cases k <;> simp <;> ring

private lemma prodSubmodule_nondegenerate_modelA4_4_of_block {lam a b d s : K}
    (hlam : lam ≠ 0) (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0) :
    ((coordForm (oddBlockMatrix a b d s)).restrict
      (prodSubmodule (modelA4_4Mul lam))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA4OddPar
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp
    (isPseudoEuclideanNovikovSuper_modelA4Odd_of_block hdet hs (modelA4_4Const lam)
      (fun _ _ _ hi ↦ by simp [hi])
      (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp))
  exact prodSubmodule_nondegenerate_modelA4Odd_of_block hdet hs (modelA4_4Mul lam)
    hPN.2.1.isLieAdmissibleSuper.1
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 2) (k := 2) hlam
      (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 3) (k := 3) (neg_ne_zero.mpr hlam)
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨lam * (u 0 * v 2), -lam * (u 0 * v 3), by ext i; fin_cases i <;> simp⟩)

/-- First bilinear form on `A^4_4`: `-e₁^*⊙e₂^* + ε f₁^*⊗f₁^* + f₂^*⊗f₂^*`. -/
def formA4_4_1 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) := coordForm (oddBlockMatrix eps 0 1 1)
theorem formA4_4_1_def (eps : K) : formA4_4_1 eps = coordForm (oddBlockMatrix eps 0 1 1) := by rfl
@[simp] theorem formA4_4_1_apply (eps : K) (x y : Fin 4 → K) :
    formA4_4_1 eps x y = eps * (x 0 * y 0) + x 1 * y 1 + x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_4_1, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_4(λ)` with form `1` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_4_1 (lam : K) {eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_4_1 eps) (modelA4_4Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero (modelA4_4Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_4(λ)` with form `1` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_4_1 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_4_1 eps).restrict (prodSubmodule (modelA4_4Mul lam))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_4_of_block hlam (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero

/-- Second bilinear form on `A^4_4`: `-e₁^*⊙e₂^* + f₁^*⊗f₁^* + ε f₂^*⊗f₂^*`. -/
def formA4_4_2 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) := coordForm (oddBlockMatrix 1 0 eps 1)
theorem formA4_4_2_def (eps : K) : formA4_4_2 eps = coordForm (oddBlockMatrix 1 0 eps 1) := by rfl
@[simp] theorem formA4_4_2_apply (eps : K) (x y : Fin 4 → K) :
    formA4_4_2 eps x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_4_2, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_4(λ)` with form `2` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_4_2 (lam : K) {eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_4_2 eps) (modelA4_4Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero (modelA4_4Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_4(λ)` with form `2` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_4_2 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_4_2 eps).restrict (prodSubmodule (modelA4_4Mul lam))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_4_of_block hlam (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero

/-! #### Model `A^4_5(λ)` with forms `1`, `2`, `3` -/

/-- Structure constants for `A^4_5(λ)` on `(f₁, f₂ | e₁, e₂)`:
`f₁ • e₁ = λ e₂`, `f₁ • e₂ = e₁`. -/
def modelA4_5Const (lam : K) (i j k : Fin 4) : K :=
  if i = 0 ∧ j = 2 ∧ k = 3 then lam else if i = 0 ∧ j = 3 ∧ k = 2 then 1 else 0
theorem modelA4_5Const_def (lam : K) (i j k : Fin 4) : modelA4_5Const lam i j k =
    if i = 0 ∧ j = 2 ∧ k = 3 then lam else if i = 0 ∧ j = 3 ∧ k = 2 then 1 else 0 := by rfl
@[simp] theorem modelA4_5Const_apply (lam : K) (i j k : Fin 4) : modelA4_5Const lam i j k =
    if i = 0 ∧ j = 2 ∧ k = 3 then lam else if i = 0 ∧ j = 3 ∧ k = 2 then 1 else 0 := by rfl

/-- Multiplication on `Fin 4 → K` for `A^4_5(λ)`. -/
def modelA4_5Mul (lam : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  coordMul (modelA4_5Const lam)
theorem modelA4_5Mul_def (lam : K) : modelA4_5Mul lam = coordMul (modelA4_5Const lam) := by rfl
@[simp] theorem modelA4_5Mul_apply (lam : K) (x y : Fin 4 → K) (k : Fin 4) :
    modelA4_5Mul lam x y k =
      if k = 2 then x 0 * y 3 else if k = 3 then lam * (x 0 * y 2) else 0 := by
  simp only [modelA4_5Mul, coordMul_apply, Fin.sum_univ_four, modelA4_5Const_apply]
  fin_cases k <;> simp; ring

private lemma prodSubmodule_nondegenerate_modelA4_5_of_block {lam a b d s : K}
    (hlam : lam ≠ 0) (hdet : a * d - b * b ≠ 0) (hs : s ≠ 0) :
    ((coordForm (oddBlockMatrix a b d s)).restrict
      (prodSubmodule (modelA4_5Mul lam))).Nondegenerate := by
  let _ := decompositionCoordGrading (K := K) modelA4OddPar
  have hPN := (isPseudoEuclideanNovikovSuper_iff _).mp
    (isPseudoEuclideanNovikovSuper_modelA4Odd_of_block hdet hs (modelA4_5Const lam)
      (fun _ _ _ hi ↦ by simp [hi])
      (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp))
  exact prodSubmodule_nondegenerate_modelA4Odd_of_block hdet hs (modelA4_5Mul lam)
    hPN.2.1.isLieAdmissibleSuper.1
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 3) (k := 2) one_ne_zero
      (by ext i; fin_cases i <;> simp))
    (pi_single_mem_prodSubmodule_of_mul (i := 0) (j := 2) (k := 3) hlam
      (by ext i; fin_cases i <;> simp))
    (prodSubmodule_le_iff.mpr fun u v ↦ Submodule.mem_span_pair.mpr
      ⟨u 0 * v 3, lam * (u 0 * v 2), by ext i; fin_cases i <;> simp⟩)

/-- First bilinear form on `A^4_5`: `-e₁^*⊙e₂^* + ε f₁^*⊗f₁^* + f₂^*⊗f₂^*`. -/
def formA4_5_1 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) := coordForm (oddBlockMatrix eps 0 1 1)
theorem formA4_5_1_def (eps : K) : formA4_5_1 eps = coordForm (oddBlockMatrix eps 0 1 1) := by rfl
@[simp] theorem formA4_5_1_apply (eps : K) (x y : Fin 4 → K) :
    formA4_5_1 eps x y = eps * (x 0 * y 0) + x 1 * y 1 + x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_5_1, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_5(λ)` with form `1` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_5_1 (lam : K) {eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_5_1 eps) (modelA4_5Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero (modelA4_5Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_5(λ)` with form `1` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_5_1 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_5_1 eps).restrict (prodSubmodule (modelA4_5Mul lam))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_5_of_block hlam (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero

/-- Second bilinear form on `A^4_5`: `-e₁^*⊙e₂^* + f₁^*⊗f₁^* + ε f₂^*⊗f₂^*`. -/
def formA4_5_2 (eps : K) : LinearMap.BilinForm K (Fin 4 → K) := coordForm (oddBlockMatrix 1 0 eps 1)
theorem formA4_5_2_def (eps : K) : formA4_5_2 eps = coordForm (oddBlockMatrix 1 0 eps 1) := by rfl
@[simp] theorem formA4_5_2_apply (eps : K) (x y : Fin 4 → K) :
    formA4_5_2 eps x y = x 0 * y 0 + eps * (x 1 * y 1) + x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_5_2, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_5(λ)` with form `2` is an even pseudo-Euclidean Novikov superalgebra for `ε = ±1`. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_5_2 (lam : K) {eps : K} (heps : eps = 1 ∨ eps = -1) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_5_2 eps) (modelA4_5Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero (modelA4_5Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_5(λ)` with form `2` for `λ ≠ 0`, `ε = ±1`. -/
theorem prodSubmodule_nondegenerate_modelA4_5_2 {lam eps : K} (hlam : lam ≠ 0)
    (heps : eps = 1 ∨ eps = -1) :
    ((formA4_5_2 eps).restrict (prodSubmodule (modelA4_5Mul lam))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_5_of_block hlam (by rcases heps with rfl | rfl <;> norm_num)
    one_ne_zero

/-- Third bilinear form on `A^4_5`:
`-e₁^*⊙e₂^* + f₁^*⊗f₁^* - γ f₁^*⊙f₂^* + (γ² + 1) f₂^*⊗f₂^*`. -/
def formA4_5_3 (γ : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  coordForm (oddBlockMatrix 1 (-γ) (γ ^ 2 + 1) 1)
theorem formA4_5_3_def (γ : K) :
    formA4_5_3 γ = coordForm (oddBlockMatrix 1 (-γ) (γ ^ 2 + 1) 1) := by rfl
@[simp] theorem formA4_5_3_apply (γ : K) (x y : Fin 4 → K) :
    formA4_5_3 γ x y = x 0 * y 0 - γ * (x 0 * y 1 + x 1 * y 0) + (γ ^ 2 + 1) * (x 1 * y 1) +
      x 2 * y 3 - x 3 * y 2 := by
  simp [formA4_5_3, oddBlockMatrix, coordForm_apply, Fin.sum_univ_four]; ring

/-- `A^4_5(λ)` with form `3` is an even pseudo-Euclidean Novikov superalgebra. -/
theorem isPseudoEuclideanNovikovSuper_modelA4_5_3 (lam γ : K) :
    let _ := decompositionCoordGrading (K := K) modelA4OddPar
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA4OddPar) 0
      (formA4_5_3 γ) (modelA4_5Mul lam) :=
  isPseudoEuclideanNovikovSuper_modelA4Odd_of_block (det_add_one_ne_zero γ) one_ne_zero
    (modelA4_5Const lam) (fun _ _ _ hi ↦ by simp [hi])
    (fun _ _ h ↦ by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp) (by simp)

/-- `A • A` is non-degenerate in `A^4_5(λ)` with form `3` for `λ ≠ 0`. -/
theorem prodSubmodule_nondegenerate_modelA4_5_3 {lam : K} (γ : K) (hlam : lam ≠ 0) :
    ((formA4_5_3 γ).restrict (prodSubmodule (modelA4_5Mul lam))).Nondegenerate :=
  prodSubmodule_nondegenerate_modelA4_5_of_block hlam (det_add_one_ne_zero γ) one_ne_zero

end Models

/-! ### Theorem L3062: Classification in dimension `4` (even non-degenerate `A • A`) -/

section ClassificationDim4
variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- On a 2-dimensional purely even non-degenerate submodule `S`, there exists an orthogonal basis
`f₁, f₂` with `B f₁ f₁ = 1` and `B f₂ f₂ = -1`. -/
private lemma exists_split_orthogonal_pair [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    {B : LinearMap.BilinForm K A} (hS : IsSuperSymmForm 𝒜 B) {S : Submodule K A}
    (hS2 : Module.finrank K S = 2) (hS_even : S ≤ 𝒜 0) (hndS : (B.restrict S).Nondegenerate) :
    ∃ f₁ f₂ : A, f₁ ∈ S ∧ f₂ ∈ S ∧ B f₁ f₁ = 1 ∧ B f₂ f₂ = -1 ∧ B f₁ f₂ = 0 ∧ B f₂ f₁ = 0 ∧
      S = Submodule.span K {f₁, f₂} := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isSymm (⟨fun x y ↦ by
    simpa [LinearMap.BilinForm.restrict_apply] using
      ((isSuperSymmForm_iff.mp hS) 0 0 x.1 y.1 (hS_even x.2) (hS_even y.2)).symm⟩ :
    (B.restrict S).IsSymm) hndS
  obtain ⟨iK, hiK⟩ := (isSquare_iff_exists_sq (-1 : K)).mp (IsAlgClosed.isSquare (-1 : K))
  let f₁ : A := (b ⟨0, by omega⟩).1; let f₂ : A := iK • (b ⟨1, by omega⟩).1
  have hf₁ : f₁ ∈ S := (b ⟨0, by omega⟩).2
  have hf₂ : f₂ ∈ S := Submodule.smul_mem S iK (b ⟨1, by omega⟩).2
  have h11 : B f₁ f₁ = 1 := hb ⟨0, by omega⟩ ⟨0, by omega⟩
  have h22 : B f₂ f₂ = -1 := by
    simp only [f₂, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show B (b ⟨1, by omega⟩).1 (b ⟨1, by omega⟩).1 = 1 from hb ⟨1, by omega⟩ ⟨1, by omega⟩]
    rw [mul_one, ← sq, ← hiK]
  have h12 : B f₁ f₂ = 0 := by
    simp [f₁, f₂, show B (b ⟨0, by omega⟩).1 (b ⟨1, by omega⟩).1 = 0 from
      hb ⟨0, by omega⟩ ⟨1, by omega⟩]
  have h21 : B f₂ f₁ = 0 := by
    simp [f₁, f₂, show B (b ⟨1, by omega⟩).1 (b ⟨0, by omega⟩).1 = 0 from
      hb ⟨1, by omega⟩ ⟨0, by omega⟩]
  exact ⟨f₁, f₂, hf₁, hf₂, h11, h22, h12, h21, span_pair_eq_of_finrank_two hS2 hf₁ hf₂
    (linearIndependent_orthonormal_pair one_ne_zero (neg_ne_zero.mpr one_ne_zero)
      h11 h22 h12 h21)⟩

/-- Case `dim(A • A) = 3, dim((A • A)⊥) = 1` is impossible in an even 4-dimensional
pseudo-Euclidean Novikov superalgebra. -/
private lemma not_finrank_prodSubmodule_eq_three [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 4)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate)
    (hP3 : Module.finrank K (prodSubmodule mul) = 3) : False := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hgrO := isGradedSubmodule_orthogonal hH hS hgrP
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  have hO1 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 1 := by
    have := finrank_add_finrank_orthogonal_of_nondegenerate hPE hgrP hnd; omega
  let _ := decompositionSubGrading 𝒜 hgrO
  have hO0_1 : Module.finrank K ↥(subGrading 𝒜 (B.orthogonal (prodSubmodule mul)) 0) = 1 := by
    have := finrank_subGrading_split hgrO; rcases hPE_O.even_finrank_odd_part with ⟨k, hk⟩; omega
  obtain ⟨⟨f₀, hf₀_mem⟩, hf₀_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hO0_1]; omega)
  let f₁ : A := f₀.1
  have hf₁_0 : f₁ ∈ 𝒜 0 := mem_subGrading_iff.mp hf₀_mem
  have hf₁_sp : Submodule.span K ({f₁} : Set A) = B.orthogonal (prodSubmodule mul) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr f₀.2))
      (by rw [finrank_span_singleton (fun h ↦ hf₀_ne (Subtype.ext (Subtype.ext h))), hO1])
  let L : ↥(prodSubmodule mul) →ₗ[K] ↥(prodSubmodule mul) :=
    { toFun := fun y ↦ ⟨mul f₁ y.1, mul_mem_prodSubmodule mul f₁ y.1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hL_surj : Function.Surjective L := fun z ↦ by
    have hP_le : prodSubmodule mul ≤ (LinearMap.range L).map (prodSubmodule mul).subtype := by
      have hmulO : mulSubmodule mul (B.orthogonal (prodSubmodule mul)) (prodSubmodule mul) ≤
          (LinearMap.range L).map (prodSubmodule mul).subtype := by
        rw [mulSubmodule_le_iff]; intro x hx y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hf₁_sp.symm ▸ hx)
        exact ⟨L ⟨c • y, Submodule.smul_mem _ _ hy⟩, ⟨⟨c • y, Submodule.smul_mem _ _ hy⟩, rfl⟩,
          by simp [L, map_smul, LinearMap.smul_apply]⟩
      exact le_trans (le_of_eq (prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd)) hmulO
    obtain ⟨w, ⟨u, rfl⟩, hw⟩ := hP_le z.2
    exact ⟨u, Subtype.ext hw⟩
  have hL_inj : ∀ y ∈ prodSubmodule mul, mul f₁ y = 0 → y = 0 := fun y hy h0 ↦
    congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr hL_surj) (a₁ := ⟨y, hy⟩) (a₂ := 0)
      (Subtype.ext (show mul f₁ y = mul f₁ 0 by rw [h0, map_zero])))
  let _ := decompositionSubGrading 𝒜 hgrP
  have hP_sum := finrank_subGrading_split hgrP; rw [hP3] at hP_sum
  rcases hPE_P.even_finrank_odd_part with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hP_even : prodSubmodule mul ≤ 𝒜 0 :=
      subGrading_le_of_finrank_zero hgrP 0 1 (by decide) (by omega)
    obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isSymm (⟨fun x y ↦ by
      simpa [LinearMap.BilinForm.restrict_apply] using
        ((isSuperSymmForm_iff.mp hS) 0 0 x.1 y.1 (hP_even x.2) (hP_even y.2)).symm⟩ :
      (B.restrict (prodSubmodule mul)).IsSymm) hnd
    let i0 : Fin (Module.finrank K (prodSubmodule mul)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank K (prodSubmodule mul)) := ⟨1, by omega⟩
    let i2 : Fin (Module.finrank K (prodSubmodule mul)) := ⟨2, by omega⟩
    let e0 : A := (b i0).1; let e1 : A := (b i1).1; let e2 : A := (b i2).1
    have hbij : ∀ i j, B (b i).1 (b j).1 = if i = j then 1 else 0 := hb
    have hcoeff : ∀ i : Fin (Module.finrank K (prodSubmodule mul)),
        mul f₁ (b i).1 = B (mul f₁ (b i).1) e0 • e0 + B (mul f₁ (b i).1) e1 • e1 +
          B (mul f₁ (b i).1) e2 • e2 := fun i ↦ by
      have hexp : ∑ j, b.equivFun (L (b i)) j • (b j).1 = mul f₁ (b i).1 := by
        have h := congrArg Subtype.val (b.sum_equivFun (L (b i)))
        simpa only [Submodule.coe_sum, SetLike.val_smul, L, LinearMap.coe_mk,
          AddHom.coe_mk] using h
      have hcoord : ∀ j, b.equivFun (L (b i)) j = B (mul f₁ (b i).1) (b j).1 := fun j ↦ by
        have hB := congrArg (fun w ↦ B w (b j).1) hexp
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hbij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hB
        exact hB
      have hsum : ∀ g : Fin (Module.finrank K (prodSubmodule mul)) → A,
          ∑ j, g j = g i0 + g i1 + g i2 := fun g ↦ by
        have hcard : (Finset.univ : Finset (Fin (Module.finrank K (prodSubmodule mul)))) =
            {i0, i1, i2} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hj : j.1 < 3 := by omega
          rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rw [hcard, Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
          Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]), Finset.sum_singleton, add_assoc]
      conv_lhs => rw [← hexp, hsum]
      simp only [hcoord, e0, e1, e2]
    have hsk : ∀ i j, B (mul f₁ (b i).1) (b j).1 = -B (mul f₁ (b j).1) (b i).1 := fun i j ↦ by
      have h1 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ (b i).1 hf₁_0 (hP_even (b i).2) (b j).1
      rw [koszulSign_zero_left, one_smul] at h1
      rw [h1, (isSuperSymmForm_iff.mp hS) 0 0 (b i).1 (mul f₁ (b j).1)
        (hP_even (b i).2) (hP_even (mul_mem_prodSubmodule mul f₁ (b j).1)),
        koszulSign_zero_left, one_smul]
    have hsk_diag : ∀ i, B (mul f₁ (b i).1) (b i).1 = 0 := fun i ↦ eq_zero_of_eq_neg (hsk i i)
    let a01 := B (mul f₁ e0) e1; let a02 := B (mul f₁ e0) e2; let a12 := B (mul f₁ e1) e2
    have hm0 : mul f₁ e0 = a01 • e1 + a02 • e2 := by
      simpa [e0, e1, e2, a01, a02, hsk_diag i0] using hcoeff i0
    have hm1 : mul f₁ e1 = (-a01) • e0 + a12 • e2 := by
      simpa [e0, e1, e2, a01, a12, hsk_diag i1, hsk i1 i0] using hcoeff i1
    have hm2 : mul f₁ e2 = (-a02) • e0 + (-a12) • e1 := by
      simpa [e0, e1, e2, a02, a12, hsk_diag i2, hsk i2 i0, hsk i2 i1] using hcoeff i2
    let w : A := a12 • e0 - a02 • e1 + a01 • e2
    have hwP : w ∈ prodSubmodule mul :=
      add_mem (sub_mem (Submodule.smul_mem _ _ (b i0).2) (Submodule.smul_mem _ _ (b i1).2))
        (Submodule.smul_mem _ _ (b i2).2)
    have hw0 : w = 0 := hL_inj w hwP (by
      simp only [w, map_add, map_sub, map_smul, hm0, hm1, hm2]; module)
    have ha12 : a12 = 0 := by
      have h := congrArg (B e0) hw0
      simp only [w, e0, e1, e2, map_add, map_sub, map_smul, smul_eq_mul, hbij, map_zero] at h
      simpa [i0, i1, i2, Fin.ext_iff] using h
    have ha02 : a02 = 0 := by
      have h := congrArg (B e1) hw0
      simp only [w, e0, e1, e2, map_add, map_sub, map_smul, smul_eq_mul, hbij, map_zero] at h
      exact neg_eq_zero.mp (by simpa [i0, i1, i2, Fin.ext_iff] using h)
    have ha01 : a01 = 0 := by
      have h := congrArg (B e2) hw0
      simp only [w, e0, e1, e2, map_add, map_sub, map_smul, smul_eq_mul, hbij, map_zero] at h
      simpa [i0, i1, i2, Fin.ext_iff] using h
    have he0_zero : e0 = 0 := hL_inj e0 (b i0).2 (by simp [hm0, ha01, ha02])
    exact zero_ne_one (α := K) (by simpa [e0, he0_zero] using (hbij i0 i0).symm)
  · have hP0_1 : Module.finrank K ↥(subGrading 𝒜 (prodSubmodule mul) 0) = 1 := by omega
    obtain ⟨⟨e, he_mem⟩, he_ne⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hP0_1]; omega)
    have he0 : e.1 ∈ 𝒜 0 := mem_subGrading_iff.mp he_mem
    have he_sp : Submodule.span K ({⟨e, he_mem⟩} : Set (subGrading 𝒜 (prodSubmodule mul) 0)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he_ne, hP0_1])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by
      rw [he_sp]; trivial :
        (⟨⟨mul f₁ e.1, mul_mem_prodSubmodule mul f₁ e.1⟩,
          mem_subGrading_iff.mpr (by simpa using hhom hf₁_0 he0)⟩ :
          subGrading 𝒜 (prodSubmodule mul) 0) ∈ _)
    have hfe : mul f₁ e.1 = c • e.1 := congrArg (fun z ↦ z.1.1) hc.symm
    have hee_nz : B e.1 e.1 ≠ 0 := fun h0 ↦ he_ne (Subtype.ext (hnd.1 e fun y ↦ by
      change B e.1 y.1 = 0
      rw [← proj_zero_add_proj_one 𝒜 y.1, map_add,
        (isHomogeneousForm_iff.mp hH) 0 1 e.1 (proj 𝒜 1 y.1) he0 (proj_mem 𝒜 1 y.1) (by decide),
        add_zero]
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by
        rw [he_sp]; trivial :
          (⟨⟨proj 𝒜 0 y.1, hgrP 0 y.1 y.2⟩, mem_subGrading_iff.mpr (proj_mem 𝒜 0 y.1)⟩ :
            subGrading 𝒜 (prodSubmodule mul) 0) ∈ _)
      have hy0 : proj 𝒜 0 y.1 = d • e.1 := congrArg (fun z ↦ z.1.1) hd.symm
      rw [hy0, map_smul, smul_eq_mul, h0, mul_zero]))
    have hsk := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f₁ e.1 hf₁_0 he0 e.1
    rw [koszulSign_zero_left, one_smul, hfe] at hsk
    have hc0 : c = 0 := (mul_eq_zero.mp (eq_zero_of_eq_neg
      (by simpa [map_smul, smul_eq_mul] using hsk))).resolve_right hee_nz
    exact he_ne (Subtype.ext (Subtype.ext (hL_inj e.1 e.2 (by rw [hfe, hc0, zero_smul]))))

/-- Subcase `dim(A • A) = 2, dim((A • A)⊥) = 2` with both purely even: lands in `A^4_2`
with form `2` or form `3`. -/
private theorem dim4_even_even [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 4)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) (hmul0 : mul ≠ 0)
    (hP2 : Module.finrank K (prodSubmodule mul) = 2)
    (hO2 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 2)
    (hP_even : prodSubmodule mul ≤ 𝒜 0) (hO_even : B.orthogonal (prodSubmodule mul) ≤ 𝒜 0) :
    ∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
      ((∃ α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_2Par)
          mul (modelA4_2Mul lam eps) B (formA4_2_2 eps α))) ∨
        Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_2Par)
          mul (modelA4_2Mul lam eps) B (formA4_2_3 eps))) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  have hprod0 := hPEN.derived_and_prod_properties.1
  have hOR : ∀ {x : A}, x ∈ B.orthogonal (prodSubmodule mul) ↔ ∀ y ∈ prodSubmodule mul, B x y = 0 :=
    fun {x} ↦ mem_orthogonal_iff_right_of_isGraded hH hS hgrP
  have hOf : ∀ x ∈ B.orthogonal (prodSubmodule mul), ∀ v : A, mul v x = 0 := fun x hx ↦
    (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
      (by rwa [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew])
  obtain ⟨bP, hbP⟩ := exists_orthonormal_basis_of_isSymm (⟨fun x y ↦ by
    simpa [LinearMap.BilinForm.restrict_apply] using
      ((isSuperSymmForm_iff.mp hS) 0 0 x.1 y.1 (hP_even x.2) (hP_even y.2)).symm⟩ :
    (B.restrict (prodSubmodule mul)).IsSymm) hnd
  let e₁ : A := (bP ⟨0, by omega⟩).1; let e₂ : A := (bP ⟨1, by omega⟩).1
  have he₁_P : e₁ ∈ prodSubmodule mul := (bP ⟨0, by omega⟩).2
  have he₂_P : e₂ ∈ prodSubmodule mul := (bP ⟨1, by omega⟩).2
  have he₁ : e₁ ∈ 𝒜 0 := hP_even he₁_P; have he₂ : e₂ ∈ 𝒜 0 := hP_even he₂_P
  have he11 : B e₁ e₁ = 1 := hbP ⟨0, by omega⟩ ⟨0, by omega⟩
  have he22 : B e₂ e₂ = 1 := hbP ⟨1, by omega⟩ ⟨1, by omega⟩
  have he12 : B e₁ e₂ = 0 := hbP ⟨0, by omega⟩ ⟨1, by omega⟩
  have he21 : B e₂ e₁ = 0 := hbP ⟨1, by omega⟩ ⟨0, by omega⟩
  have hP_sp : prodSubmodule mul = Submodule.span K {e₁, e₂} :=
    span_pair_eq_of_finrank_two hP2 he₁_P he₂_P
      (linearIndependent_orthonormal_pair one_ne_zero one_ne_zero he11 he22 he12 he21)
  obtain ⟨f₁, f₂, hf₁_O, hf₂_O, hf11, hf22, hf12, hf21, hO_sp⟩ :=
    exists_split_orthogonal_pair hS hO2 hO_even (isPseudoEuclideanSuperspace_iff.mp hPE_O).2.2
  have hf₁ : f₁ ∈ 𝒜 0 := hO_even hf₁_O; have hf₂ : f₂ ∈ 𝒜 0 := hO_even hf₂_O
  have hL_form : ∀ f ∈ B.orthogonal (prodSubmodule mul),
      ∃ c : K, mul f e₁ = c • e₂ ∧ mul f e₂ = (-c) • e₁ := fun f hfO ↦ by
    obtain ⟨a₁, b₁, h1⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f e₁)
    obtain ⟨a₂, b₂, h2⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f e₂)
    have hf0 : f ∈ 𝒜 0 := hO_even hfO
    have hs1 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f e₁ hf0 he₁ e₁
    have hs2 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f e₂ hf0 he₂ e₂
    have hs12 := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 f e₁ hf0 he₁ e₂
    rw [koszulSign_zero_left, one_smul, ← h1] at hs1
    rw [koszulSign_zero_left, one_smul, ← h2] at hs2
    rw [koszulSign_zero_left, one_smul, ← h1, ← h2] at hs12
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      he11, he12, he21, he22, mul_one, mul_zero, add_zero, zero_add] at hs1 hs2 hs12
    have ha₁ : a₁ = 0 := eq_zero_of_eq_neg hs1
    have hb₂ : b₂ = 0 := eq_zero_of_eq_neg hs2
    have ha₂ : a₂ = -b₁ := by linear_combination hs12
    exact ⟨b₁, by rw [← h1, ha₁, zero_smul, zero_add], by rw [← h2, hb₂, zero_smul, add_zero, ha₂]⟩
  obtain ⟨α, hf₁e₁, hf₁e₂⟩ := hL_form f₁ hf₁_O
  obtain ⟨β, hf₂e₁, hf₂e₂⟩ := hL_form f₂ hf₂_O
  by_cases hα : α ≠ 0
  · let c : K := β / α; let y₂ : A := f₂ - c • f₁
    have hy₂_O : y₂ ∈ B.orthogonal (prodSubmodule mul) :=
      sub_mem hf₂_O (Submodule.smul_mem _ _ hf₁_O)
    have hy₂_0 : y₂ ∈ 𝒜 0 := hO_even hy₂_O
    have hy₂e₁ : mul y₂ e₁ = 0 := by
      simp only [y₂, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hf₂e₁, hf₁e₁,
        smul_smul, div_mul_cancel₀ _ hα, sub_self]
    have hy₂e₂ : mul y₂ e₂ = 0 := by
      simp only [y₂, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hf₂e₂, hf₁e₂,
        smul_smul, mul_neg, div_mul_cancel₀ _ hα, sub_self]
    have h1y₂ : B f₁ y₂ = -c := by simp [y₂, hf12, hf11]
    have hy₂1 : B y₂ f₁ = -c := by simp [y₂, hf21, hf11]
    have hy₂y₂ : B y₂ y₂ = c ^ 2 - 1 := by
      simp only [y₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hf11, hf12, hf21, hf22]; ring
    let v : Fin 4 → A := ![e₁, e₂, f₁, y₂]
    exact ⟨α, 1, hα, Or.inl rfl, Or.inl ⟨c, pseudoEuclideanIso_of_gram modelA4_2Par
      (modelA4_2Const α 1) (evenBlockMatrix 1 1 (-c) (c ^ 2 - 1)) v hdim
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, evenBlockMatrix, he11, he12, he21,
        he22, hf11, h1y₂, hy₂1, hy₂y₂, hf₁_O e₁ he₁_P, hf₁_O e₂ he₂_P, hy₂_O e₁ he₁_P,
        hy₂_O e₂ he₂_P, hOR.mp hf₁_O e₁ he₁_P, hOR.mp hf₁_O e₂ he₂_P, hOR.mp hy₂_O e₁ he₁_P,
        hOR.mp hy₂_O e₂ he₂_P])
      (evenBlockMatrix_nd one_ne_zero (det_sub_one_ne_zero c))
      (fun k ↦ by fin_cases k <;> simp [v, he₁, he₂, hf₁, hy₂_0])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hprod0 e₁ he₁_P,
        hprod0 e₂ he₂_P, hOf f₁ hf₁_O, hOf y₂ hy₂_O, hf₁e₁, hf₁e₂, hy₂e₁, hy₂e₂])⟩⟩
  · push Not at hα
    have hβ : β ≠ 0 := fun h0 ↦ hmul0 (mul_eq_zero_of_prodSubmodule_eq_bot (by
      rw [prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd, ← le_bot_iff, mulSubmodule_le_iff]
      intro x hx y hy
      obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hO_sp ▸ hx)
      obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hy)
      simp [hf₁e₁, hf₁e₂, hf₂e₁, hf₂e₂, hα, h0]))
    let v : Fin 4 → A := ![e₁, e₂, f₂, f₁]
    exact ⟨β, 1, hβ, Or.inl rfl, Or.inr (pseudoEuclideanIso_of_gram modelA4_2Par
      (modelA4_2Const β 1) (evenBlockMatrix 1 (-1) 0 1) v hdim
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, evenBlockMatrix, he11, he12, he21,
        he22, hf11, hf12, hf21, hf22, hf₁_O e₁ he₁_P, hf₁_O e₂ he₂_P, hf₂_O e₁ he₁_P,
        hf₂_O e₂ he₂_P, hOR.mp hf₁_O e₁ he₁_P, hOR.mp hf₁_O e₂ he₂_P, hOR.mp hf₂_O e₁ he₁_P,
        hOR.mp hf₂_O e₂ he₂_P])
      (evenBlockMatrix_nd one_ne_zero (by norm_num))
      (fun k ↦ by fin_cases k <;> simp [v, he₁, he₂, hf₁, hf₂])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hprod0 e₁ he₁_P,
        hprod0 e₂ he₂_P, hOf f₁ hf₁_O, hOf f₂ hf₂_O, hf₁e₁, hf₁e₂, hf₂e₁, hf₂e₂, hα]))⟩

omit [FiniteDimensional K A] in
/-- Diagonalize a traceless invertible operator on a 2-dimensional symplectic space over an
algebraically closed field of characteristic zero into a symplectic eigenbasis. -/
private lemma exists_symplectic_eigenbasis [IsAlgClosed K] {B : LinearMap.BilinForm K A}
    {T : A →ₗ[K] A} {e₁ e₂ : A} {a b c : K} (hdet : a * a + b * c ≠ 0)
    (h11 : B e₁ e₁ = 0) (h22 : B e₂ e₂ = 0) (h12 : B e₁ e₂ = 1) (h21 : B e₂ e₁ = -1)
    (hT1 : T e₁ = a • e₁ + b • e₂) (hT2 : T e₂ = c • e₁ - a • e₂) :
    ∃ lam : K, ∃ x₁ x₂ : A, lam ≠ 0 ∧ x₁ ∈ Submodule.span K {e₁, e₂} ∧
      x₂ ∈ Submodule.span K {e₁, e₂} ∧ B x₁ x₁ = 0 ∧ B x₂ x₂ = 0 ∧ B x₁ x₂ = 1 ∧ B x₂ x₁ = -1 ∧
      T x₁ = lam • x₁ ∧ T x₂ = (-lam) • x₂ := by
  obtain ⟨lam, hlam_sq⟩ := (isSquare_iff_exists_sq (a * a + b * c)).mp (IsAlgClosed.isSquare _)
  have hlam : lam ≠ 0 := fun h0 ↦ hdet (by rw [hlam_sq, h0, sq, mul_zero])
  have hlam2 : lam * lam = a * a + b * c := by rw [← sq, ← hlam_sq]
  by_cases hc : c ≠ 0
  · let v₁ : A := c • e₁ + (lam - a) • e₂
    let d : K := (-2 * c * lam)⁻¹
    let v₂ : A := d • (c • e₁ + (-lam - a) • e₂)
    have hd_nz : -2 * c * lam ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hc) hlam
    refine ⟨lam, v₁, v₂, hlam,
      Submodule.mem_span_pair.mpr ⟨c, lam - a, rfl⟩,
      Submodule.mem_span_pair.mpr ⟨d * c, d * (-lam - a), by simp only [v₂, smul_add, smul_smul]⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [v₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h11, h12, h21, h22]; ring
    · simp only [v₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h11, h12, h21, h22]; ring
    · simp only [v₁, v₂, d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h11, h12, h21, h22]
      field_simp [hd_nz]; ring
    · simp only [v₁, v₂, d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h11, h12, h21, h22]
      field_simp [hd_nz]; ring
    · simp only [v₁, map_add, map_smul, hT1, hT2]
      have : c • (a • e₁ + b • e₂) + (lam - a) • (c • e₁ - a • e₂) =
          (lam * c) • e₁ + (c * b + a * a - lam * a) • e₂ := by module
      rw [this, show c * b + a * a - lam * a = lam * (lam - a) by linear_combination -hlam2]
      module
    · simp only [v₂, map_add, map_smul, hT1, hT2]
      have : c • (a • e₁ + b • e₂) + (-lam - a) • (c • e₁ - a • e₂) =
          (-lam * c) • e₁ + (c * b + a * a + lam * a) • e₂ := by module
      rw [this, show c * b + a * a + lam * a = (-lam) * (-lam - a) by linear_combination -hlam2]
      module
  · push Not at hc
    by_cases hb : b ≠ 0
    · let v₁ : A := (a + lam) • e₁ + b • e₂
      let d : K := (2 * b * lam)⁻¹
      let v₂ : A := d • ((a - lam) • e₁ + b • e₂)
      have hd_nz : 2 * b * lam ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hlam
      refine ⟨lam, v₁, v₂, hlam,
        Submodule.mem_span_pair.mpr ⟨a + lam, b, rfl⟩,
        Submodule.mem_span_pair.mpr ⟨d * (a - lam), d * b, by simp only [v₂, smul_add, smul_smul]⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [v₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          h11, h12, h21, h22]; ring
      · simp only [v₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          h11, h12, h21, h22]; ring
      · simp only [v₁, v₂, d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, h11, h12, h21, h22]
        field_simp [hd_nz]; ring
      · simp only [v₁, v₂, d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, h11, h12, h21, h22]
        field_simp [hd_nz]; ring
      · simp only [v₁, map_add, map_smul, hT1, hT2, hc, zero_smul, zero_sub]
        have : (a + lam) • (a • e₁ + b • e₂) + b • -(a • e₂) =
            (a * a + lam * a) • e₁ + (lam * b) • e₂ := by module
        rw [this, show a * a + lam * a = lam * (a + lam) by linear_combination -hlam2 - b * hc]
        module
      · simp only [v₂, map_add, map_smul, hT1, hT2, hc, zero_smul, zero_sub]
        have : (a - lam) • (a • e₁ + b • e₂) + b • -(a • e₂) =
            (a * a - lam * a) • e₁ + (-lam * b) • e₂ := by module
        rw [this, show a * a - lam * a = (-lam) * (a - lam) by linear_combination -hlam2 - b * hc]
        module
    · push Not at hb
      have ha : a ≠ 0 := fun h0 ↦ hdet (by simp [h0, hb])
      exact ⟨a, e₁, e₂, ha, Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩,
        Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩, h11, h22, h12, h21,
        by simp [hT1, hb], by simp [hT2, hc]⟩

/-- Subcase `dim(A • A) = 2, dim((A • A)⊥) = 2` with `A • A` purely odd and `(A • A)⊥` purely
even: lands in `A^4_3` (form `2`) or `A^4_4` (form `1`). -/
private theorem dim4_odd_even [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 4)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate)
    (hP2 : Module.finrank K (prodSubmodule mul) = 2)
    (hO2 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 2)
    (hP_odd : prodSubmodule mul ≤ 𝒜 1) (hO_even : B.orthogonal (prodSubmodule mul) ≤ 𝒜 0) :
    (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
      ∃ α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
        mul (modelA4_3Mul lam eps) B (formA4_3_2 α))) ∨
    (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
      Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
        mul (modelA4_4Mul lam) B (formA4_4_1 eps))) := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  have hprod0 := hPEN.derived_and_prod_properties.1
  have hOR : ∀ {x : A}, x ∈ B.orthogonal (prodSubmodule mul) ↔ ∀ y ∈ prodSubmodule mul, B x y = 0 :=
    fun {x} ↦ mem_orthogonal_iff_right_of_isGraded hH hS hgrP
  have hOf : ∀ x ∈ B.orthogonal (prodSubmodule mul), ∀ v : A, mul v x = 0 := fun x hx ↦
    (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
      (by rwa [← orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew])
  have hAlt_P : (B.restrict (prodSubmodule mul)).IsAlt := fun x ↦ eq_zero_of_eq_neg <| by
    simpa only [koszulSign_one_one, Units.neg_smul, one_smul, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply] using
      (isSuperSymmForm_iff.mp hS) 1 1 x.1 x.1 (hP_odd x.2) (hP_odd x.2)
  obtain ⟨⟨e₁, he₁_P⟩, ⟨e₂, he₂_P⟩, hli_P, he12, he21, he11, he22⟩ :=
    exists_symplectic_pair_of_finrank_two hP2 hAlt_P hnd
  have he₁ : e₁ ∈ 𝒜 1 := hP_odd he₁_P; have he₂ : e₂ ∈ 𝒜 1 := hP_odd he₂_P
  have hli := linearIndependent_coe_of_sub hli_P
  have hP_sp : prodSubmodule mul = Submodule.span K {e₁, e₂} :=
    span_pair_eq_of_finrank_two hP2 he₁_P he₂_P hli
  obtain ⟨f₁, f₂, hf₁_O, hf₂_O, hf11, hf22, hf12, hf21, hO_sp⟩ :=
    exists_split_orthogonal_pair hS hO2 hO_even (isPseudoEuclideanSuperspace_iff.mp hPE_O).2.2
  have hf₁ : f₁ ∈ 𝒜 0 := hO_even hf₁_O; have hf₂ : f₂ ∈ 𝒜 0 := hO_even hf₂_O
  have hL_sl2 : ∀ f ∈ B.orthogonal (prodSubmodule mul),
      ∃ a b c : K, mul f e₁ = a • e₁ + b • e₂ ∧ mul f e₂ = c • e₁ - a • e₂ := fun f hfO ↦ by
    obtain ⟨a, b, h1⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f e₁)
    obtain ⟨c, d, h2⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ mul_mem_prodSubmodule mul f e₂)
    have hs := (isLeftMulSkew_iff 𝒜).mp hSkew 0 1 f e₁ (hO_even hfO) he₁ e₂
    rw [koszulSign_zero_left, one_smul, ← h1, ← h2] at hs
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      show B e₁ e₁ = 0 from he11, show B e₁ e₂ = 1 from he12, show B e₂ e₂ = 0 from he22,
      mul_one, mul_zero, add_zero, zero_add] at hs
    have hd : d = -a := by linear_combination hs
    exact ⟨a, b, c, h1.symm, by rw [← h2, hd]; module⟩
  obtain ⟨a₁, b₁, c₁, h11, h12⟩ := hL_sl2 f₁ hf₁_O
  obtain ⟨a₂, b₂, c₂, h21, h22⟩ := hL_sl2 f₂ hf₂_O
  have hcomm := hPEN.eq_kly0.2.2.1 0 0 f₁ f₂ hf₁ hf₂
  have hc_e₁ := congrArg (fun g ↦ g e₁) hcomm
  have hc_e₂ := congrArg (fun g ↦ g e₂) hcomm
  simp only [supercommutator_linearMap_apply, leftMul_apply, koszulSign_zero_left, one_smul,
    LinearMap.zero_apply, sub_eq_zero] at hc_e₁ hc_e₂
  rw [h21, map_add, map_smul, map_smul, h11, h12, map_add, map_smul, map_smul, h21, h22] at hc_e₁
  rw [h22, map_sub, map_smul, map_smul, h11, h12, map_sub, map_smul, map_smul, h21, h22] at hc_e₂
  have hrel1 : (b₂ * c₁ - b₁ * c₂) • e₁ + (2 * (a₂ * b₁ - a₁ * b₂)) • e₂ = 0 := by
    have h0 := sub_eq_zero.mpr hc_e₁
    rw [← h0]; module
  have hrel2 : (2 * (a₁ * c₂ - a₂ * c₁)) • e₁ + (b₁ * c₂ - b₂ * c₁) • e₂ = 0 := by
    have h0 := sub_eq_zero.mpr hc_e₂
    rw [← h0]; module
  have hli' := Fintype.linearIndependent_iff.mp hli
  have heq_bc : b₂ * c₁ = b₁ * c₂ := sub_eq_zero.mp
    (hli' ![b₂ * c₁ - b₁ * c₂, 2 * (a₂ * b₁ - a₁ * b₂)] (by simpa [Fin.sum_univ_two] using hrel1) 0)
  have heq_ab : a₂ * b₁ = a₁ * b₂ := sub_eq_zero.mp ((mul_eq_zero.mp
    (hli' ![b₂ * c₁ - b₁ * c₂, 2 * (a₂ * b₁ - a₁ * b₂)]
      (by simpa [Fin.sum_univ_two] using hrel1) 1)).resolve_left two_ne_zero)
  have heq_ac : a₁ * c₂ = a₂ * c₁ := sub_eq_zero.mp ((mul_eq_zero.mp
    (hli' ![2 * (a₁ * c₂ - a₂ * c₁), b₁ * c₂ - b₂ * c₁]
      (by simpa [Fin.sum_univ_two] using hrel2) 0)).resolve_left two_ne_zero)
  have hdet_of_span : ∀ {g : A} {a b c : K},
      (∀ x ∈ B.orthogonal (prodSubmodule mul), ∀ y ∈ prodSubmodule mul,
        mul x y ∈ LinearMap.range ((mul g).comp (prodSubmodule mul).subtype)) →
      mul g e₁ = a • e₁ + b • e₂ → mul g e₂ = c • e₁ - a • e₂ → a * a + b * c ≠ 0 := by
    intro g a b c hgen hg1 hg2 hdet0
    let L : ↥(prodSubmodule mul) →ₗ[K] ↥(prodSubmodule mul) :=
      { toFun := fun y ↦ ⟨mul g y.1, mul_mem_prodSubmodule mul g y.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have hL_surj : Function.Surjective L := fun z ↦ by
      have hP_le : prodSubmodule mul ≤ (LinearMap.range L).map (prodSubmodule mul).subtype := by
        have hmulO : mulSubmodule mul (B.orthogonal (prodSubmodule mul)) (prodSubmodule mul) ≤
            (LinearMap.range L).map (prodSubmodule mul).subtype := by
          rw [mulSubmodule_le_iff]; intro x hx y hy
          obtain ⟨u, hu⟩ := hgen x hx y hy
          exact ⟨L u, ⟨u, rfl⟩, hu⟩
        exact le_trans (le_of_eq (prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd)) hmulO
      obtain ⟨w, ⟨u, rfl⟩, hw⟩ := hP_le z.2
      exact ⟨u, Subtype.ext hw⟩
    have hL_inj : ∀ y ∈ prodSubmodule mul, mul g y = 0 → y = 0 := fun y hy h0 ↦
      congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr hL_surj)
        (a₁ := ⟨y, hy⟩) (a₂ := 0) (Subtype.ext (show mul g y = mul g 0 by rw [h0, map_zero])))
    by_cases hc_nz : c ≠ 0
    · have hw0 := hL_inj (c • e₁ - a • e₂)
        (sub_mem (Submodule.smul_mem _ _ he₁_P) (Submodule.smul_mem _ _ he₂_P))
        (by rw [map_sub, map_smul, map_smul, hg1, hg2]
            have : c • (a • e₁ + b • e₂) - a • (c • e₁ - a • e₂) = (a * a + b * c) • e₂ := by
              module
            rw [this, hdet0, zero_smul])
      exact hc_nz (hli' ![c, -a] (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hw0) 0)
    · push Not at hc_nz
      have ha0 : a = 0 := mul_self_eq_zero.mp (by simpa [hc_nz] using hdet0)
      have hw0 := hL_inj e₂ he₂_P (by rw [hg2, hc_nz, ha0]; simp)
      exact one_ne_zero (hli' ![0, 1] (by simpa [Fin.sum_univ_two] using hw0) 1)
  by_cases h1zero : a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0
  · obtain ⟨ha₁, hb₁, hc₁⟩ := h1zero
    have hf₁_zero : ∀ y ∈ prodSubmodule mul, mul f₁ y = 0 := fun y hy ↦ by
      obtain ⟨_, _, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hy)
      simp [h11, h12, ha₁, hb₁, hc₁]
    have hdet2 : a₂ * a₂ + b₂ * c₂ ≠ 0 := hdet_of_span (fun x hx y hy ↦ by
      obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp (hO_sp ▸ hx)
      exact ⟨⟨r₂ • y, Submodule.smul_mem _ _ hy⟩, by
        simp [hf₁_zero y hy, map_smul, LinearMap.smul_apply]⟩) h21 h22
    obtain ⟨lam, x₁, x₂, hlam, hx₁_sp, hx₂_sp, hx11, hx22, hx12, hx21, hTx₁, hTx₂⟩ :=
      exists_symplectic_eigenbasis (T := mul f₂) hdet2 he11 he22 he12 he21 h21 h22
    have hx₁_P : x₁ ∈ prodSubmodule mul := hP_sp.symm ▸ hx₁_sp
    have hx₂_P : x₂ ∈ prodSubmodule mul := hP_sp.symm ▸ hx₂_sp
    let v : Fin 4 → A := ![f₂, f₁, x₁, x₂]
    exact Or.inr ⟨lam, -1, hlam, Or.inr rfl, pseudoEuclideanIso_of_gram modelA4OddPar
      (modelA4_4Const lam) (oddBlockMatrix (-1) 0 1 1) v hdim
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, oddBlockMatrix, hf11, hf12, hf21,
        hf22, hx11, hx12, hx21, hx22, hf₁_O x₁ hx₁_P, hf₁_O x₂ hx₂_P, hf₂_O x₁ hx₁_P,
        hf₂_O x₂ hx₂_P, hOR.mp hf₁_O x₁ hx₁_P, hOR.mp hf₁_O x₂ hx₂_P, hOR.mp hf₂_O x₁ hx₁_P,
        hOR.mp hf₂_O x₂ hx₂_P])
      (oddBlockMatrix_nd (by norm_num) one_ne_zero)
      (fun k ↦ by fin_cases k <;> simp [v, hf₁, hf₂, hP_odd hx₁_P, hP_odd hx₂_P])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hprod0 x₁ hx₁_P,
        hprod0 x₂ hx₂_P, hOf f₁ hf₁_O, hOf f₂ hf₂_O, hf₁_zero x₁ hx₁_P, hf₁_zero x₂ hx₂_P,
        hTx₁, hTx₂])⟩
  · have hprop : ∃ k : K, a₂ = k * a₁ ∧ b₂ = k * b₁ ∧ c₂ = k * c₁ := by
      by_cases ha₁ : a₁ ≠ 0
      · refine ⟨a₂ / a₁, by field_simp [ha₁], ?_, ?_⟩
        · rw [div_mul_eq_mul_div, heq_ab, mul_div_cancel_left₀ _ ha₁]
        · rw [div_mul_eq_mul_div, ← heq_ac, mul_div_cancel_left₀ _ ha₁]
      · push Not at ha₁
        by_cases hb₁ : b₁ ≠ 0
        · refine ⟨b₂ / b₁, ?_, by field_simp [hb₁], ?_⟩
          · rw [ha₁, mul_zero]
            exact (mul_eq_zero.mp (by simpa [ha₁] using heq_ab)).resolve_right hb₁
          · rw [div_mul_eq_mul_div, heq_bc, mul_div_cancel_left₀ _ hb₁]
        · push Not at hb₁
          have hc₁ : c₁ ≠ 0 := fun h ↦ h1zero ⟨ha₁, hb₁, h⟩
          refine ⟨c₂ / c₁, ?_, ?_, by field_simp [hc₁]⟩
          · rw [ha₁, mul_zero]
            exact (mul_eq_zero.mp (by simpa [ha₁] using heq_ac.symm)).resolve_right hc₁
          · rw [hb₁, mul_zero]
            exact (mul_eq_zero.mp (by simpa [hb₁] using heq_bc)).resolve_right hc₁
    obtain ⟨k, ha₂k, hb₂k, hc₂k⟩ := hprop
    have hf₂_eq : ∀ y ∈ prodSubmodule mul, mul f₂ y = k • mul f₁ y := fun y hy ↦ by
      obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp (hP_sp ▸ hy)
      simp only [map_add, map_smul, h11, h12, h21, h22, ha₂k, hb₂k, hc₂k]; module
    have hdet1 : a₁ * a₁ + b₁ * c₁ ≠ 0 := hdet_of_span (fun x hx y hy ↦ by
      obtain ⟨r₁, r₂, rfl⟩ := Submodule.mem_span_pair.mp (hO_sp ▸ hx)
      exact ⟨⟨(r₁ + r₂ * k) • y, Submodule.smul_mem _ _ hy⟩, by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, hf₂_eq y hy]; module⟩) h11 h12
    obtain ⟨lam, x₁, x₂, hlam, hx₁_sp, hx₂_sp, hx11, hx22, hx12, hx21, hTx₁, hTx₂⟩ :=
      exists_symplectic_eigenbasis (T := mul f₁) hdet1 he11 he22 he12 he21 h11 h12
    have hx₁_P : x₁ ∈ prodSubmodule mul := hP_sp.symm ▸ hx₁_sp
    have hx₂_P : x₂ ∈ prodSubmodule mul := hP_sp.symm ▸ hx₂_sp
    obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (2 : K)).mp (IsAlgClosed.isSquare (2 : K))
    have hr_nz : r ≠ 0 := fun h0 ↦ two_ne_zero (α := K) (by rw [hr, h0, sq, mul_zero])
    let y₂ : A := f₂ - k • f₁
    have hy₂_O : y₂ ∈ B.orthogonal (prodSubmodule mul) :=
      sub_mem hf₂_O (Submodule.smul_mem _ _ hf₁_O)
    have hy₂_0 : y₂ ∈ 𝒜 0 := hO_even hy₂_O
    have hy₂_zero : ∀ y ∈ prodSubmodule mul, mul y₂ y = 0 := fun y hy ↦ by
      simp [y₂, hf₂_eq y hy]
    let u₁ : A := r⁻¹ • (x₁ + x₂); let u₂ : A := r⁻¹ • (x₁ - x₂)
    have hu₁_P : u₁ ∈ prodSubmodule mul := Submodule.smul_mem _ _ (add_mem hx₁_P hx₂_P)
    have hu₂_P : u₂ ∈ prodSubmodule mul := Submodule.smul_mem _ _ (sub_mem hx₁_P hx₂_P)
    have hu11 : B u₁ u₁ = 0 := by
      simp only [u₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hx11, hx12, hx21, hx22]; ring
    have hu22 : B u₂ u₂ = 0 := by
      simp only [u₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hx11, hx12, hx21, hx22]; ring
    have hu12 : B u₁ u₂ = -1 := by
      simp only [u₁, u₂, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hx11, hx12, hx21, hx22]
      field_simp [hr_nz]; rw [← hr]; ring
    have hu21 : B u₂ u₁ = 1 := by
      simp only [u₁, u₂, map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hx11, hx12, hx21, hx22]
      field_simp [hr_nz]; rw [← hr]; ring
    have h1y₂ : B f₁ y₂ = -k := by simp [y₂, hf12, hf11]
    have hy₂1 : B y₂ f₁ = -k := by simp [y₂, hf21, hf11]
    have hy₂y₂ : B y₂ y₂ = k ^ 2 - 1 := by
      simp only [y₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hf11, hf12, hf21, hf22]; ring
    have hfu₁ : mul f₁ u₁ = lam • u₂ := by
      simp only [u₁, u₂, map_add, map_smul, hTx₁, hTx₂]; module
    have hfu₂ : mul f₁ u₂ = lam • u₁ := by
      simp only [u₁, u₂, map_sub, map_smul, hTx₁, hTx₂]; module
    let v : Fin 4 → A := ![f₁, y₂, u₁, u₂]
    exact Or.inl ⟨lam, -1, hlam, Or.inr rfl, k, pseudoEuclideanIso_of_gram modelA4OddPar
      (modelA4_3Const lam (-1)) (oddBlockMatrix 1 (-k) (k ^ 2 - 1) (-1)) v hdim
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, oddBlockMatrix, hf11, h1y₂, hy₂1,
        hy₂y₂, hu11, hu12, hu21, hu22, hf₁_O u₁ hu₁_P, hf₁_O u₂ hu₂_P, hy₂_O u₁ hu₁_P,
        hy₂_O u₂ hu₂_P, hOR.mp hf₁_O u₁ hu₁_P, hOR.mp hf₁_O u₂ hu₂_P, hOR.mp hy₂_O u₁ hu₁_P,
        hOR.mp hy₂_O u₂ hu₂_P])
      (oddBlockMatrix_nd (det_sub_one_ne_zero k) (neg_ne_zero.mpr one_ne_zero))
      (fun m ↦ by fin_cases m <;> simp [v, hf₁, hy₂_0, hP_odd hu₁_P, hP_odd hu₂_P])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v, hprod0 u₁ hu₁_P,
        hprod0 u₂ hu₂_P, hOf f₁ hf₁_O, hOf y₂ hy₂_O, hy₂_zero u₁ hu₁_P, hy₂_zero u₂ hu₂_P,
        hfu₁, hfu₂])⟩

/-- Section 6.1 Theorem (lines 3062–3452): every 4-dimensional even pseudo-Euclidean Novikov
superalgebra over an algebraically closed field of characteristic zero with non-degenerate
`A • A` is either trivial (`mul = 0`) or isomorphic to one of the coordinate models
`A^4_2` (forms `1`/`2`/`3`), `A^4_3` (forms `1`/`2`), `A^4_4` (forms `1`/`2`), or
`A^4_5` (forms `1`/`2`/`3`). -/
theorem theorem_dim4_even_nondegenerate [IsAlgClosed K] {𝒜 : ZMod 2 → Submodule K A}
    [DirectSum.Decomposition 𝒜] {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 4)
    (hnd : (B.restrict (prodSubmodule mul)).Nondegenerate) :
    mul = 0 ∨
      (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
        (Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_2Par)
            mul (modelA4_2Mul lam eps) B (formA4_2_1 eps)) ∨
          (∃ α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_2Par)
            mul (modelA4_2Mul lam eps) B (formA4_2_2 eps α))) ∨
          Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4_2Par)
            mul (modelA4_2Mul lam eps) B (formA4_2_3 eps)))) ∨
      (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
        (Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
            mul (modelA4_3Mul lam eps) B formA4_3_1) ∨
          (∃ α : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
            mul (modelA4_3Mul lam eps) B (formA4_3_2 α))))) ∨
      (∃ lam eps : K, lam ≠ 0 ∧ (eps = 1 ∨ eps = -1) ∧
        (Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
            mul (modelA4_4Mul lam) B (formA4_4_1 eps)) ∨
          Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
            mul (modelA4_4Mul lam) B (formA4_4_2 eps)))) ∨
      (∃ lam : K, lam ≠ 0 ∧
        ((∃ eps : K, (eps = 1 ∨ eps = -1) ∧
            Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
              mul (modelA4_5Mul lam) B (formA4_5_1 eps))) ∨
          (∃ eps : K, (eps = 1 ∨ eps = -1) ∧
            Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
              mul (modelA4_5Mul lam) B (formA4_5_2 eps))) ∨
          (∃ γ : K, Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA4OddPar)
            mul (modelA4_5Mul lam) B (formA4_5_3 γ))))) := by
  by_cases hmul0 : mul = 0; · exact Or.inl hmul0
  have hP_lt4 : Module.finrank K (prodSubmodule mul) < 4 := by
    rw [← hdim, ← finrank_top K A]
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (prodSubmodule_ne_top_of_mul_ne_zero hPEN hmul0))
  have hP_ge2 : 2 ≤ Module.finrank K (prodSubmodule mul) := by
    by_contra! hle
    exact hmul0 (mul_eq_zero_of_finrank_prodSubmodule_le_one hPEN hnd (by omega))
  have hP2 : Module.finrank K (prodSubmodule mul) = 2 := by
    by_contra hne
    exact not_finrank_prodSubmodule_eq_three hPEN hdim hnd (by omega)
  obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1; have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hgrO := isGradedSubmodule_orthogonal hH hS hgrP
  have hO2 : Module.finrank K (B.orthogonal (prodSubmodule mul)) = 2 := by
    have := finrank_add_finrank_orthogonal_of_nondegenerate hPE hgrP hnd; omega
  have hPE_P := isPseudoEuclideanSuperspace_restrict hPE hnd
  have hPE_O := isPseudoEuclideanSuperspace_orthogonal hPE hgrP hnd
  let _ := decompositionSubGrading 𝒜 hgrP
  let _ := decompositionSubGrading 𝒜 hgrO
  have hP_sum := finrank_subGrading_split hgrP; rw [hP2] at hP_sum
  have hO_sum := finrank_subGrading_split hgrO; rw [hO2] at hO_sum
  rcases hPE_P.even_finrank_odd_part with ⟨kP, hkP⟩
  rcases hPE_O.even_finrank_odd_part with ⟨kO, hkO⟩
  have hO_not_odd : ¬(B.orthogonal (prodSubmodule mul) ≤ 𝒜 1) := fun hO_odd ↦ by
    have hP_bot : prodSubmodule mul = ⊥ := by
      rw [prodSubmodule_eq_mulSubmodule_orthogonal hPEN hnd, ← le_bot_iff, mulSubmodule_le_iff]
      intro x hx y hy
      rcases (by omega : kP = 0 ∨ kP = 1) with rfl | rfl
      · have hP_even : prodSubmodule mul ≤ 𝒜 0 :=
          subGrading_le_of_finrank_zero hgrP 0 1 (by decide) (by omega)
        have hmem : mul x y ∈ 𝒜 0 ⊓ 𝒜 1 :=
          ⟨hP_even (mul_mem_prodSubmodule mul x y), by simpa using hhom (hO_odd hx) (hP_even hy)⟩
        rwa [Superalgebra.inf_eq_bot 𝒜] at hmem
      · have hP_odd : prodSubmodule mul ≤ 𝒜 1 :=
          subGrading_le_of_finrank_zero hgrP 1 0 (by decide) (by omega)
        have hmem : mul x y ∈ 𝒜 0 ⊓ 𝒜 1 :=
          ⟨by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hhom (hO_odd hx) (hP_odd hy),
            hP_odd (mul_mem_prodSubmodule mul x y)⟩
        rwa [Superalgebra.inf_eq_bot 𝒜] at hmem
    exact hmul0 (mul_eq_zero_of_prodSubmodule_eq_bot hP_bot)
  have hkO0 : kO = 0 := by
    rcases (by omega : kO = 0 ∨ kO = 1) with rfl | rfl
    · rfl
    · exact absurd (subGrading_le_of_finrank_zero hgrO 1 0 (by decide) (by omega)) hO_not_odd
  have hO_even : B.orthogonal (prodSubmodule mul) ≤ 𝒜 0 :=
    subGrading_le_of_finrank_zero hgrO 0 1 (by decide) (by omega)
  rcases (by omega : kP = 0 ∨ kP = 1) with rfl | rfl
  · obtain ⟨lam, eps, hlam, heps, hiso⟩ := dim4_even_even hPEN hdim hnd hmul0 hP2 hO2
      (subGrading_le_of_finrank_zero hgrP 0 1 (by decide) (by omega)) hO_even
    exact Or.inr (Or.inl ⟨lam, eps, hlam, heps, Or.inr hiso⟩)
  · rcases dim4_odd_even hPEN hdim hnd hP2 hO2
        (subGrading_le_of_finrank_zero hgrP 1 0 (by decide) (by omega)) hO_even with
      ⟨lam, eps, hlam, heps, α, hiso⟩ | ⟨lam, eps, hlam, heps, hiso⟩
    · exact Or.inr (Or.inr (Or.inl ⟨lam, eps, hlam, heps, Or.inr ⟨α, hiso⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lam, eps, hlam, heps, Or.inl hiso⟩)))

end ClassificationDim4
end Papers.arxiv_2605_20775
