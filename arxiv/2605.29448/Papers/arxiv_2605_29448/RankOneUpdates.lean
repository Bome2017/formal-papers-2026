module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29448.RankOneSecular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Deflation, Loewner Reconstruction, PSD Updates, Downdates, and Rank-`k` Updates

Continuation of `Papers/arxiv_2605_29448/RankOneSecular.lean` covering Appendix H.1–H.5 of
*How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral Functions*
(`arXiv:2605.29448v2`).

## Main declarations

- Appendix H.1 (deflation, Demmel Lemma 5.2, Loewner theorem & eigenvector lifting):
  `rankOne_mulVec_single_of_eq_zero`, `secularFun_filter_ne_zero`, `blockDiagOrthogonal`,
  `blockDiagOrthogonal_spec`, `secularFun_reduced_of_partition`, `secularFun_eq_zero_of_eigenpair`,
  `demmel_lemma_5_2`, `loewnerWeightSq`, `strictAnti_of_loewner_interlacing`,
  `loewner_inverse_eigenvalue_formula`, `liftedEigenvectorMat`,
  `liftedEigenvectorMat_apply_mem`, `liftedEigenvectorMat_apply_not_mem_left`,
  `liftedEigenvectorMat_apply_not_mem_right`, `liftedEigenvectorMat_spectral`.
- Appendix H.3–H.5 (PSD Case B, downdates, rank-`k` updates & Sylvester repair):
  `caseB_rankPreserving_update`, `caseB_rankZero_update`, `caseB_rankIncreasing_update`,
  `downdate_sign_flip`, `downdate_at_most_one_zero_eigenvalue`, `downdate_rank_drop_reduction`,
  `rankK_sequential_fold`, `rankK_secular_literal_disproof`, `rankK_secular_det_repaired`.

## Source correspondence

- Appendix H.1 (L3989–4546): deflation, `\label{sec:defl-eigenv}`.
- Appendix H.3–H.5 (L4629–5029): `\label{sec:case-b-when}`, `\label{sec:rank-k-more-than-one}`.

## Formalization notes

- Appendix H.5 (L5013, L5017): the rank-`k` determinant identity and `f_k(μ)` omit the scalar
  factor `ρ` inside `det(I_k + ρ Vᵀ (Λ - μ I)⁻¹ V)`; refuted by `rankK_secular_literal_disproof`
  and repaired by `rankK_secular_det_repaired`.
-/

public section

noncomputable section

open Matrix Finset
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2605_29448

/-! ### Appendix H.1: Deflation, Demmel Lemma 5.2, Loewner Theorem, Reconstruction -/

section AppendixH_DeflationAndLoewner

/-- Zero-entry deflation (`L4008–4019`): if `v i = 0`, the `i`-th standard basis vector `e_i`
is an eigenvector of `diagonal lam + ρ • vecMulVec v v` with unchanged eigenvalue `lam i`. -/
theorem rankOne_mulVec_single_of_eq_zero {m : ℕ} (lam v : Fin m → ℝ) (ρ : ℝ) {i : Fin m}
    (hv : v i = 0) :
    (diagonal lam + ρ • vecMulVec v v) *ᵥ Pi.single i (1 : ℝ) = lam i • Pi.single i (1 : ℝ) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [Matrix.vecMulVec_apply, hv]
  · simp [Matrix.vecMulVec_apply, hv, hki]

/-- Dropping zero entries `v i = 0` from the secular function (`L4022–4025`). -/
theorem secularFun_filter_ne_zero {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) :
    secularFun lam v ρ μ =
      1 + ρ * ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), v i ^ 2 / (lam i - μ) := by
  rw [secularFun_def]
  congr 2
  symm
  refine Finset.sum_filter_of_ne fun i _ hne ↦ by
    by_contra hv0
    exact hne (by simp [hv0])

/-- Block-diagonal orthogonal operator over a partition `(Σ l : Fin L, α l) ⊕ β`, used for
multi-block Householder deflation (`L4170–4195`). -/
def blockDiagOrthogonal {L : ℕ} {α : Fin L → Type*} {β : Type*} [DecidableEq β]
    (H : ∀ l, Matrix (α l) (α l) ℝ) :
    Matrix ((Σ l : Fin L, α l) ⊕ β) ((Σ l : Fin L, α l) ⊕ β) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl ⟨l₁, x₁⟩, Sum.inl ⟨l₂, x₂⟩ => if h : l₁ = l₂ then H l₁ x₁ (h ▸ x₂) else 0
    | Sum.inr y₁, Sum.inr y₂ => if y₁ = y₂ then 1 else 0
    | _, _ => 0

/-- Multi-block orthogonal matrix `blockDiagOrthogonal H` preserves column orthonormality and
leaves `diagonal Λ` invariant whenever `Λ` is constant on each block `α l` (`L4174–4194`). -/
theorem blockDiagOrthogonal_spec {L : ℕ} {α : Fin L → Type*} {β : Type*}
    [∀ l, Fintype (α l)] [∀ l, DecidableEq (α l)] [Fintype β] [DecidableEq β]
    (H : ∀ l, Matrix (α l) (α l) ℝ) (hH : ∀ l, (H l)ᵀ * H l = 1)
    (Λ : (Σ l : Fin L, α l) ⊕ β → ℝ) (lamBlock : Fin L → ℝ)
    (hΛ : ∀ l x, Λ (Sum.inl ⟨l, x⟩) = lamBlock l) :
    let Hbar : Matrix ((Σ l : Fin L, α l) ⊕ β) ((Σ l : Fin L, α l) ⊕ β) ℝ :=
      blockDiagOrthogonal H
    Hbarᵀ * Hbar = 1 ∧ Hbar * diagonal Λ * Hbarᵀ = diagonal Λ := by
  dsimp only
  set Hbar : Matrix ((Σ l : Fin L, α l) ⊕ β) ((Σ l : Fin L, α l) ⊕ β) ℝ :=
    blockDiagOrthogonal H
  have h1 : Hbarᵀ * Hbar = 1 := by
    ext (⟨l₁, x₁⟩ | y₁) (⟨l₂, x₂⟩ | y₂)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
      have hinr : ∑ y : β, Hbarᵀ (Sum.inl ⟨l₁, x₁⟩) (Sum.inr y) *
          Hbar (Sum.inr y) (Sum.inl ⟨l₂, x₂⟩) = 0 := by
        simp [Hbar, blockDiagOrthogonal]
      rw [hinr, add_zero]
      by_cases hl : l₁ = l₂
      · subst hl
        rw [Finset.sum_eq_single l₁]
        · have hHH := congrFun (congrFun (hH l₁) x₁) x₂
          simpa [Hbar, blockDiagOrthogonal, Matrix.mul_apply, Matrix.one_apply] using hHH
        · intro l _ hlne
          simp [Hbar, blockDiagOrthogonal, hlne]
        · intro hmem; exact absurd (Finset.mem_univ l₁) hmem
      · rw [Finset.sum_eq_zero]
        · simp [hl]
        · intro l _
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hl1 : l = l₁
          · subst hl1; simp [Hbar, blockDiagOrthogonal, hl]
          · simp [Hbar, blockDiagOrthogonal, hl1]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal]
    · by_cases hy : y₁ = y₂
      · subst hy
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal, hy, Ne.symm hy]
  have h2 : Hbar * diagonal Λ * Hbarᵀ = diagonal Λ := by
    have hHt : ∀ l, H l * (H l)ᵀ = 1 := fun l ↦ orthogonal_mul_transpose_eq_one (hH l)
    ext (⟨l₁, x₁⟩ | y₁) (⟨l₂, x₂⟩ | y₂)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
      have hinr : ∑ y : β, (Hbar * diagonal Λ) (Sum.inl ⟨l₁, x₁⟩) (Sum.inr y) *
          Hbarᵀ (Sum.inr y) (Sum.inl ⟨l₂, x₂⟩) = 0 := by
        simp [Matrix.mul_diagonal, Hbar, blockDiagOrthogonal]
      rw [hinr, add_zero]
      simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      by_cases hl : l₁ = l₂
      · subst hl
        rw [Finset.sum_eq_single l₁]
        · have hHH := congrFun (congrFun (hHt l₁) x₁) x₂
          have hsum : ∑ x : α l₁, Hbar (Sum.inl ⟨l₁, x₁⟩) (Sum.inl ⟨l₁, x⟩) *
                Λ (Sum.inl ⟨l₁, x⟩) * Hbar (Sum.inl ⟨l₁, x₂⟩) (Sum.inl ⟨l₁, x⟩) =
              lamBlock l₁ * ∑ x : α l₁, H l₁ x₁ x * (H l₁)ᵀ x x₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Hbar, blockDiagOrthogonal, hΛ, Matrix.transpose_apply]; ring
          have hdiag : diagonal Λ (Sum.inl ⟨l₁, x₁⟩) (Sum.inl ⟨l₁, x₂⟩) =
              lamBlock l₁ * (if x₁ = x₂ then 1 else 0) := by
            by_cases hx : x₁ = x₂ <;> simp [hΛ, hx]
          rw [hsum, ← Matrix.mul_apply, hHH, Matrix.one_apply, hdiag]
        · intro l _ hlne
          simp [Hbar, blockDiagOrthogonal, hlne.symm]
        · intro hmem; exact absurd (Finset.mem_univ l₁) hmem
      · rw [Finset.sum_eq_zero]
        · simp [hl]
        · intro l _
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hl1 : l = l₁
          · subst hl1; simp [Hbar, blockDiagOrthogonal, Ne.symm hl]
          · simp [Hbar, blockDiagOrthogonal, Ne.symm hl1]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal,
        Matrix.diagonal_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal,
        Matrix.diagonal_apply]
    · by_cases hy : y₁ = y₂
      · subst hy
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal,
          Matrix.diagonal_apply]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Hbar, blockDiagOrthogonal,
          Matrix.diagonal_apply, hy]
  exact ⟨h1, h2⟩

/-- Reduced secular equation (`eq:reduced_secular`, L4225–4243): grouping repeated eigenvalues into
disjoint blocks `E l` with common value `lamBlock l` and residual weights `α_l^2 = ∑ i ∈ E l, v_i^2`
reduces `secularFun lam v ρ μ` to `1 + ρ ∑_l α_l^2 / (λ_l - μ) + ρ ∑_{i ∈ E^c, v_i ≠ 0} ...`. -/
theorem secularFun_reduced_of_partition {m L : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ)
    (E : Fin L → Finset (Fin m)) (hdisj : ∀ a b, a ≠ b → Disjoint (E a) (E b))
    (lamBlock : Fin L → ℝ) (hE : ∀ l, ∀ i ∈ E l, lam i = lamBlock l) :
    let Ec := Finset.univ \ (Finset.univ.biUnion E)
    let alphaSq : Fin L → ℝ := fun l ↦ ∑ i ∈ E l, v i ^ 2
    secularFun lam v ρ μ =
      1 + ρ * (∑ l, alphaSq l / (lamBlock l - μ)) +
        ρ * (∑ i ∈ Ec.filter (fun i ↦ v i ≠ 0), v i ^ 2 / (lam i - μ)) := by
  dsimp only
  set U := Finset.univ.biUnion E
  set Ec := Finset.univ \ U
  have hsplit : ∑ i : Fin m, v i ^ 2 / (lam i - μ) =
      (∑ i ∈ U, v i ^ 2 / (lam i - μ)) + (∑ i ∈ Ec, v i ^ 2 / (lam i - μ)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
  have hU : ∑ i ∈ U, v i ^ 2 / (lam i - μ) =
      ∑ l : Fin L, (∑ i ∈ E l, v i ^ 2) / (lamBlock l - μ) := by
    rw [Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj a b hab)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hE l i hi]
  have hEc : ∑ i ∈ Ec, v i ^ 2 / (lam i - μ) =
      ∑ i ∈ Ec.filter (fun i ↦ v i ≠ 0), v i ^ 2 / (lam i - μ) := by
    symm
    refine Finset.sum_filter_of_ne fun i _ hne ↦ by
      by_contra hv0
      exact hne (by simp [hv0])
  rw [secularFun_def, hsplit, hU, hEc]
  ring

/-- Eigenpair necessity of the secular equation away from poles. -/
theorem secularFun_eq_zero_of_eigenpair {m : ℕ} {lam v : Fin m → ℝ} {ρ μ : ℝ}
    (hμ : ∀ k, lam k ≠ μ) {x : Fin m → ℝ} (hx : x ≠ 0)
    (heig : (diagonal lam + ρ • vecMulVec v v) *ᵥ x = μ • x) :
    secularFun lam v ρ μ = 0 := by
  have hdet : (diagonal lam + ρ • vecMulVec v v - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_eq_zero.mpr heig
  rw [det_rankOne_sub_mul_one_eq_secular lam v ρ μ hμ] at hdet
  have hprod : ∏ j, (lam j - μ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hμ j)
  exact (mul_eq_zero.mp hdet).resolve_left hprod

/-- **Demmel Lemma 5.2 (`thm:demmel52`, L4286–4302)**: for any `ρ : ℝ`, if `μ` avoids all poles
`lam k` and satisfies the secular equation `secularFun lam v ρ μ = 0`, then
`w := (diagonal lam - μ • 1)⁻¹ *ᵥ v` (`k ↦ v k / (lam k - μ)`) is nonzero and an eigenvector of
`diagonal lam + ρ • vecMulVec v v` with eigenvalue `μ`. -/
theorem demmel_lemma_5_2 {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ)
    (hμ : ∀ k, lam k ≠ μ) (hsec : secularFun lam v ρ μ = 0) :
    let w : Fin m → ℝ := fun k ↦ v k / (lam k - μ)
    w ≠ 0 ∧
    w = (diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ v ∧
    (diagonal lam + ρ • vecMulVec v v) *ᵥ w = μ • w := by
  dsimp only
  set w : Fin m → ℝ := fun k ↦ v k / (lam k - μ)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv0 : ∀ k, v k = 0 := fun k ↦ by
      have hk := congrFun hw0 k
      exact (div_eq_zero_iff.mp hk).resolve_right (sub_ne_zero.mpr (hμ k))
    have h1 : secularFun lam v ρ μ = 1 := by simp [secularFun_def, hv0]
    linarith
  have hw_inv : w = (diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ v := by
    have hdiag : diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ) =
        diagonal (fun k ↦ lam k - μ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hd : IsUnit (fun k ↦ lam k - μ) :=
      Pi.isUnit_iff.mpr fun k ↦ Ne.isUnit (sub_ne_zero.mpr (hμ k))
    have hinv_mul : (diagonal (fun k ↦ lam k - μ))⁻¹ * diagonal (fun k ↦ lam k - μ) = 1 := by
      rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
        show (fun k ↦ Ring.inverse (fun k ↦ lam k - μ) k * (lam k - μ)) = fun _ ↦ 1 from
          Ring.inverse_mul_cancel _ hd,
        Matrix.diagonal_one]
    have hDw : diagonal (fun k ↦ lam k - μ) *ᵥ w = v := by
      ext k
      simp only [w, mulVec_diagonal]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr (hμ k))
    rw [hdiag]
    calc w = ((diagonal (fun k ↦ lam k - μ))⁻¹ * diagonal (fun k ↦ lam k - μ)) *ᵥ w := by
          rw [hinv_mul, one_mulVec]
      _ = (diagonal (fun k ↦ lam k - μ))⁻¹ *ᵥ v := by rw [← mulVec_mulVec, hDw]
  have heig : (diagonal lam + ρ • vecMulVec v v) *ᵥ w = μ • w := by
    have hvw : ρ * (v ⬝ᵥ w) = -1 := by
      have hdot : v ⬝ᵥ w = ∑ k, v k ^ 2 / (lam k - μ) := by
        simp only [dotProduct, w]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdot]
      linarith [secularFun_def lam v ρ μ ▸ hsec]
    ext k
    simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply,
      mulVec_diagonal, op_smul_eq_smul, smul_eq_mul]
    rw [← mul_assoc, hvw]
    have hk : lam k - μ ≠ 0 := sub_ne_zero.mpr (hμ k)
    simp only [w]
    field_simp
    ring
  exact ⟨hw_ne, hw_inv, heig⟩

/-- Loewner squared weight formula (`eqn:lowner`, L4344–4347):
`v_i^2 = (∏ j, (lam' j - lam i)) / (∏ j ≠ i, (lam j - lam i))`. -/
def loewnerWeightSq {m : ℕ} (lam lam' : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∏ j, (lam' j - lam i)) / (∏ j ∈ Finset.univ.erase i, (lam j - lam i))

/-- Unfolding equation for `loewnerWeightSq`. -/
theorem loewnerWeightSq_def {m : ℕ} (lam lam' : Fin m → ℝ) (i : Fin m) :
    loewnerWeightSq lam lam' i =
      (∏ j, (lam' j - lam i)) / (∏ j ∈ Finset.univ.erase i, (lam j - lam i)) := by rfl

/-- Strict interlacing of descending sequences `lam` and `lam'` implies `StrictAnti lam'` and
disjointness `lam i ≠ lam' k`. -/
theorem strictAnti_of_loewner_interlacing {m : ℕ} {lam lam' : Fin m → ℝ}
    (hlam : StrictAnti lam) (hlow : ∀ i, lam i < lam' i)
    (hup : ∀ (i : Fin m) (hi : 0 < i.1), lam' i < lam ⟨i.1 - 1, by omega⟩) :
    StrictAnti lam' ∧ ∀ i k, lam i ≠ lam' k := by
  have hanti : StrictAnti lam' := fun a b hab ↦ by
    have hb : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
    have hle : lam ⟨b.1 - 1, by omega⟩ ≤ lam a :=
      hlam.antitone (Fin.mk_le_mk.mpr (by omega))
    exact ((hup b hb).trans_le hle).trans (hlow a)
  refine ⟨hanti, fun i k heq ↦ ?_⟩
  rcases le_or_gt k i with hki | hik
  · exact absurd (heq ▸ hlow k) (not_lt_of_ge (hlam.antitone hki))
  · have hk : 0 < k.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hik
    have hik_le : i ≤ ⟨k.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hlt : lam' k < lam i := (hup k hk).trans_le (hlam.antitone hik_le)
    linarith

private lemma loewnerWeightSq_pos {m : ℕ} {lam lam' : Fin m → ℝ} (hlam : StrictAnti lam)
    (hlow : ∀ i, lam i < lam' i)
    (hup : ∀ (i : Fin m) (hi : 0 < i.1), lam' i < lam ⟨i.1 - 1, by omega⟩)
    (i : Fin m) : 0 < loewnerWeightSq lam lam' i := by
  let ltSet := Finset.univ.filter (· < i)
  let gtSet := Finset.univ.filter (i < ·)
  have hdisj : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; exact lt_asymm h1 h2
  have herase : Finset.univ.erase i = ltSet ∪ gtSet := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ltSet, gtSet]
    exact ne_iff_lt_or_gt
  have hnum : ∏ j : Fin m, (lam' j - lam i) =
      (lam' i - lam i) *
        ((∏ j ∈ ltSet, (lam' j - lam i)) * (∏ j ∈ gtSet, (lam' j - lam i))) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ lam' j - lam i) (Finset.mem_univ i),
      herase, Finset.prod_union hdisj]
  have hden : ∏ j ∈ Finset.univ.erase i, (lam j - lam i) =
      (∏ j ∈ ltSet, (lam j - lam i)) * (∏ j ∈ gtSet, (lam j - lam i)) := by
    rw [herase, Finset.prod_union hdisj]
  have hneg_num : ∏ j ∈ gtSet, (lam' j - lam i) =
      (-1 : ℝ) ^ gtSet.card * ∏ j ∈ gtSet, (lam i - lam' j) := by
    rw [show (fun j ↦ lam' j - lam i) = fun j ↦ -(lam i - lam' j) from
      funext fun j ↦ by ring, Finset.prod_neg]
  have hneg_den : ∏ j ∈ gtSet, (lam j - lam i) =
      (-1 : ℝ) ^ gtSet.card * ∏ j ∈ gtSet, (lam i - lam j) := by
    rw [show (fun j ↦ lam j - lam i) = fun j ↦ -(lam i - lam j) from
      funext fun j ↦ by ring, Finset.prod_neg]
  have hlt1 : 0 < ∏ j ∈ ltSet, (lam' j - lam i) := Finset.prod_pos fun j hj ↦ by
    have hij : j < i := (Finset.mem_filter.mp hj).2
    linarith [hlow j, hlam hij]
  have hlt2 : 0 < ∏ j ∈ ltSet, (lam j - lam i) := Finset.prod_pos fun j hj ↦ by
    have hij : j < i := (Finset.mem_filter.mp hj).2
    linarith [hlam hij]
  have hgt1 : 0 < ∏ j ∈ gtSet, (lam i - lam' j) := Finset.prod_pos fun j hj ↦ by
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
    have hle : lam ⟨j.1 - 1, by omega⟩ ≤ lam i := hlam.antitone (Fin.mk_le_mk.mpr (by omega))
    linarith [hup j hj_pos]
  have hgt2 : 0 < ∏ j ∈ gtSet, (lam i - lam j) := Finset.prod_pos fun j hj ↦ by
    have hij : i < j := (Finset.mem_filter.mp hj).2
    linarith [hlam hij]
  have hpow : ((-1 : ℝ) ^ gtSet.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [loewnerWeightSq_def, hnum, hden, hneg_num, hneg_den]
  have hsimp : (lam' i - lam i) *
        ((∏ j ∈ ltSet, (lam' j - lam i)) *
          ((-1 : ℝ) ^ gtSet.card * ∏ j ∈ gtSet, (lam i - lam' j))) /
      ((∏ j ∈ ltSet, (lam j - lam i)) *
        ((-1 : ℝ) ^ gtSet.card * ∏ j ∈ gtSet, (lam i - lam j))) =
      (lam' i - lam i) *
        ((∏ j ∈ ltSet, (lam' j - lam i)) * (∏ j ∈ gtSet, (lam i - lam' j))) /
      ((∏ j ∈ ltSet, (lam j - lam i)) * (∏ j ∈ gtSet, (lam i - lam j))) := by
    field_simp [hpow]
  rw [hsimp]
  exact div_pos (mul_pos (sub_pos.mpr (hlow i)) (mul_pos hlt1 hgt1)) (mul_pos hlt2 hgt2)

/-- **Loewner's theorem (`thm:lowner` / `eqn:lowner`, L4326–4349)**: for descending `lam` and
strictly interlacing `lam'` (`lam i < lam' i` and `lam' i < lam (i - 1)`), setting
`v i = √(loewnerWeightSq lam lam' i)` yields `v i > 0`, makes every `lam' k` a root of the
secular equation `1 + ∑ i, v i ^ 2 / (lam i - lam' k) = 0`, produces exact orthonormal
eigenvectors, and realizes `lam'` as the exact sorted eigenvalue tuple of
`diagonal lam + vecMulVec v v`. -/
theorem loewner_inverse_eigenvalue_formula {m : ℕ} {lam lam' : Fin m → ℝ}
    (hlam : StrictAnti lam) (hlow : ∀ i, lam i < lam' i)
    (hup : ∀ (i : Fin m) (hi : 0 < i.1), lam' i < lam ⟨i.1 - 1, by omega⟩) :
    let v : Fin m → ℝ := fun i ↦ Real.sqrt (loewnerWeightSq lam lam' i)
    let C := diagonal lam + vecMulVec v v
    let hC : C.IsHermitian := by
      simpa only [one_smul] using isHermitian_diagAddRankOne lam v 1
    (∀ i, 0 < v i) ∧
    (∀ i, v i ^ 2 = loewnerWeightSq lam lam' i) ∧
    (∀ k, secularFun lam v 1 (lam' k) = 0) ∧
    (∀ k, C *ᵥ Matrix.rankOneAddEigenvector lam v (lam' k) =
      lam' k • Matrix.rankOneAddEigenvector lam v (lam' k)) ∧
    (∀ k, hC.eigenvalues₀ k = lam' (Fin.cast (Fintype.card_fin m) k)) := by
  dsimp only
  set v : Fin m → ℝ := fun i ↦ Real.sqrt (loewnerWeightSq lam lam' i)
  set C := diagonal lam + vecMulVec v v
  set hC : C.IsHermitian := by
    simpa only [one_smul] using isHermitian_diagAddRankOne lam v 1
  have hvSq_pos : ∀ i, 0 < loewnerWeightSq lam lam' i := loewnerWeightSq_pos hlam hlow hup
  have hv_pos : ∀ i, 0 < v i := fun i ↦ Real.sqrt_pos.mpr (hvSq_pos i)
  have hv_sq : ∀ i, v i ^ 2 = loewnerWeightSq lam lam' i :=
    fun i ↦ Real.sq_sqrt (hvSq_pos i).le
  obtain ⟨hanti', hdisj⟩ := strictAnti_of_loewner_interlacing hlam hlow hup
  have hsec : ∀ k : Fin m, secularFun lam v 1 (lam' k) = 0 := fun k ↦ by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    let P : Polynomial ℝ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (lam' j))
    let Q : Polynomial ℝ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (lam j))
    have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hQ_deg : Q.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hdeg_PQ : (P - Q).natDegree < m := by
      by_cases h0 : P - Q = 0
      · simp [h0, hm]
      · have hle : (P - Q).natDegree ≤ m := by
          simpa [hP_deg, hQ_deg] using Polynomial.natDegree_sub_le P Q
        have hcP : P.coeff m = 1 := hP_deg ▸ hP_mon.leadingCoeff
        have hcQ : Q.coeff m = 1 := hQ_deg ▸ hQ_mon.leadingCoeff
        have hc0 : (P - Q).coeff m = 0 := by rw [Polynomial.coeff_sub, hcP, hcQ, sub_self]
        refine lt_of_le_of_ne hle fun hEq ↦ ?_
        have hlc : (P - Q).leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hEq, hc0]
        exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    let vals : Fin m → ℝ := fun i ↦ (P - Q).eval (lam i)
    let L : Polynomial ℝ := Lagrange.interpolate Finset.univ lam vals
    have hL_deg : L.natDegree < m := by
      have hd := Lagrange.degree_interpolate_lt (s := Finset.univ) vals hlam.injective.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hd
      by_cases hL0 : L = 0
      · simp [hL0, hm]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hL0).mpr hd
    have hPQ_eq_L : P - Q = L := by
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (P - Q) L hlam.injective
        (fun i ↦ ?_) (by simpa [Fintype.card_fin] using max_lt hdeg_PQ hL_deg)
      exact (Lagrange.eval_interpolate_at_node vals hlam.injective.injOn (Finset.mem_univ i)).symm
    have heval := congrArg (Polynomial.eval (lam' k)) hPQ_eq_L
    have hP_eval : P.eval (lam' k) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (lam' k))
    have hQ_eval : Q.eval (lam' k) = ∏ j : Fin m, (lam' k - lam j) := by
      simp [Q, Polynomial.eval_prod]
    have hL_eval : L.eval (lam' k) =
        ∑ i : Fin m, (vals i / ∏ j ∈ Finset.univ.erase i, (lam i - lam j)) *
          ∏ j ∈ Finset.univ.erase i, (lam' k - lam j) := by
      simp only [L, Lagrange.interpolate_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
    have hcoeff_eq : ∀ i : Fin m,
        vals i / (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) = -(v i ^ 2) := by
      intro i
      have hQi : Q.eval (lam i) = 0 := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (lam i))
      have hPi : P.eval (lam i) = (-1 : ℝ) ^ m * ∏ j : Fin m, (lam' j - lam i) := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [show (fun j : Fin m ↦ lam i - lam' j) = fun j ↦ -(lam' j - lam i) from
          funext fun j ↦ by ring, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hdeni : ∏ j ∈ Finset.univ.erase i, (lam i - lam j) =
          (-1 : ℝ) ^ (m - 1) * ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by
        rw [show (fun j : Fin m ↦ lam i - lam j) = fun j ↦ -(lam j - lam i) from
          funext fun j ↦ by ring, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      have hsign : (-1 : ℝ) ^ m / (-1 : ℝ) ^ (m - 1) = -1 := by
        have hm1 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        rw [hm1, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
      have hvals : vals i = P.eval (lam i) - Q.eval (lam i) := by
        simp [vals, Polynomial.eval_sub]
      rw [hvals, hQi, sub_zero, hPi, hdeni, hv_sq, loewnerWeightSq_def]
      have hdiv : (-1 : ℝ) ^ m * (∏ j, (lam' j - lam i)) /
          ((-1 : ℝ) ^ (m - 1) * ∏ j ∈ Finset.univ.erase i, (lam j - lam i)) =
          ((-1 : ℝ) ^ m / (-1 : ℝ) ^ (m - 1)) *
            ((∏ j, (lam' j - lam i)) / ∏ j ∈ Finset.univ.erase i, (lam j - lam i)) := by ring
      rw [hdiv, hsign, neg_one_mul]
    have hprod_ne : ∏ j : Fin m, (lam' k - lam j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hdisj j k).symm
    have hL_simpl : L.eval (lam' k) =
        (∏ j : Fin m, (lam' k - lam j)) * ∑ i : Fin m, v i ^ 2 / (lam i - lam' k) := by
      rw [hL_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff_eq i]
      have hne_ik : lam' k - lam i ≠ 0 := sub_ne_zero.mpr (hdisj i k).symm
      have hsplit_k : ∏ j : Fin m, (lam' k - lam j) =
          (lam' k - lam i) * ∏ j ∈ Finset.univ.erase i, (lam' k - lam j) :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ lam' k - lam j) (Finset.mem_univ i)).symm
      rw [hsplit_k, show lam i - lam' k = -(lam' k - lam i) by ring]
      field_simp
    rw [Polynomial.eval_sub, hP_eval, zero_sub, hQ_eval, hL_simpl] at heval
    have heq_cancel : -1 = ∑ i : Fin m, v i ^ 2 / (lam i - lam' k) := by
      apply mul_left_cancel₀ hprod_ne
      simpa [mul_neg, mul_one] using heval
    rw [secularFun_def, one_mul, ← heq_cancel]
    ring
  have hadd_sec : ∀ k, 1 * Matrix.addRationalSecular lam (fun i ↦ v i ^ 2) (lam' k) = 1 :=
      fun k ↦ by
    have := hsec k
    rw [secularFun_eq_sub_addRationalSecular] at this
    linarith
  have heig : ∀ k, C *ᵥ Matrix.rankOneAddEigenvector lam v (lam' k) =
      lam' k • Matrix.rankOneAddEigenvector lam v (lam' k) := fun k ↦ by
    have h1 := Matrix.rankOneAdd_mulVec_eigenvector (α := (1 : ℝ)) (fun i ↦ hdisj i k) (hadd_sec k)
    simpa only [C, one_smul] using h1
  have heigs0 : ∀ k, hC.eigenvalues₀ k = lam' (Fin.cast (Fintype.card_fin m) k) := fun k ↦ by
    have hm : 0 < m := by have := k.isLt; simp at this; omega
    let j0 : Fin m := (Fin.cast (Fintype.card_fin m) k).rev
    have hC_inc := eigenvaluesInc_of_eigenbasis_Fin hm hC hanti'.antitone
      (Matrix.dotProduct_rankOneAddEigenvector ⟨⟨0, hm⟩, (hv_pos _).ne'⟩ hanti'.injective
        (fun j i ↦ hdisj i j) hadd_sec)
      heig j0
    rw [Matrix.IsHermitian.eigenvaluesInc_def] at hC_inc
    have hk_eq : (Fin.cast (Fintype.card_fin m).symm j0).rev = k := by
      have hk_lt : k.1 < m := by simpa using k.isLt
      ext; simp [j0, Fintype.card_fin]; omega
    rw [hk_eq] at hC_inc
    simpa only [j0, Fin.rev_rev] using hC_inc
  exact ⟨hv_pos, hv_sq, hsec, heig, heigs0⟩

private def rangeEquivSum {m mbar : ℕ} (j : Fin mbar ↪ Fin m) :
    Fin mbar ⊕ {s : Fin m // s ∉ Set.range j} ≃ Fin m where
  toFun
    | Sum.inl t => j t
    | Sum.inr s => s.1
  invFun s := by
    classical
    exact if hs : s ∈ Set.range j then Sum.inl hs.choose else Sum.inr ⟨s, hs⟩
  left_inv x := by
    classical
    cases x with
    | inl t =>
      have h : j t ∈ Set.range j := ⟨t, rfl⟩
      dsimp only
      simp [h]
    | inr s =>
      dsimp only
      simp [s.2]
  right_inv s := by
    classical
    dsimp only
    by_cases hs : s ∈ Set.range j
    · simp [hs, hs.choose_spec]
    · simp [hs]

/-- Lifted eigenvector matrix `Q̃` after deflation (`L4452–4473`): given an embedding
`j : Fin mbar ↪ Fin m` of active coordinates and orthogonal `R : Matrix (Fin mbar) (Fin mbar) ℝ`,
places `R` on the `j × j` subblock and `1` on the complement `Jᶜ`. -/
def liftedEigenvectorMat {m mbar : ℕ} (j : Fin mbar ↪ Fin m)
    (R : Matrix (Fin mbar) (Fin mbar) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.reindex (rangeEquivSum j) (rangeEquivSum j) (Matrix.fromBlocks R 0 0 1)

/-- Active-block entries of `liftedEigenvectorMat j R` equal those of `R`. -/
@[simp]
theorem liftedEigenvectorMat_apply_mem {m mbar : ℕ} (j : Fin mbar ↪ Fin m)
    (R : Matrix (Fin mbar) (Fin mbar) ℝ) (t₁ t₂ : Fin mbar) :
    liftedEigenvectorMat j R (j t₁) (j t₂) = R t₁ t₂ := by
  have h1 : (rangeEquivSum j).symm (j t₁) = Sum.inl t₁ :=
    (rangeEquivSum j).symm_apply_eq.mpr rfl
  have h2 : (rangeEquivSum j).symm (j t₂) = Sum.inl t₂ :=
    (rangeEquivSum j).symm_apply_eq.mpr rfl
  simp [liftedEigenvectorMat, Matrix.reindex_apply, h1, h2]

/-- Rows of `liftedEigenvectorMat j R` outside `Set.range j` agree with the identity matrix. -/
@[simp]
theorem liftedEigenvectorMat_apply_not_mem_left {m mbar : ℕ} (j : Fin mbar ↪ Fin m)
    (R : Matrix (Fin mbar) (Fin mbar) ℝ) {s c : Fin m} (hs : s ∉ Set.range j) :
    liftedEigenvectorMat j R s c = if s = c then 1 else 0 := by
  have h1 : (rangeEquivSum j).symm s = Sum.inr ⟨s, hs⟩ :=
    (rangeEquivSum j).symm_apply_eq.mpr rfl
  by_cases hc : c ∈ Set.range j
  · obtain ⟨t, rfl⟩ := hc
    have h2 : (rangeEquivSum j).symm (j t) = Sum.inl t :=
      (rangeEquivSum j).symm_apply_eq.mpr rfl
    have hne : s ≠ j t := fun h ↦ hs ⟨t, h.symm⟩
    simp [liftedEigenvectorMat, Matrix.reindex_apply, h1, h2, hne]
  · have h2 : (rangeEquivSum j).symm c = Sum.inr ⟨c, hc⟩ :=
      (rangeEquivSum j).symm_apply_eq.mpr rfl
    simp [liftedEigenvectorMat, Matrix.reindex_apply, h1, h2, Matrix.one_apply, Subtype.ext_iff]

/-- Columns of `liftedEigenvectorMat j R` outside `Set.range j` agree with the identity matrix. -/
@[simp]
theorem liftedEigenvectorMat_apply_not_mem_right {m mbar : ℕ} (j : Fin mbar ↪ Fin m)
    (R : Matrix (Fin mbar) (Fin mbar) ℝ) {s c : Fin m} (hc : c ∉ Set.range j) :
    liftedEigenvectorMat j R s c = if s = c then 1 else 0 := by
  have h2 : (rangeEquivSum j).symm c = Sum.inr ⟨c, hc⟩ :=
    (rangeEquivSum j).symm_apply_eq.mpr rfl
  by_cases hs : s ∈ Set.range j
  · obtain ⟨t, rfl⟩ := hs
    have h1 : (rangeEquivSum j).symm (j t) = Sum.inl t :=
      (rangeEquivSum j).symm_apply_eq.mpr rfl
    have hne : j t ≠ c := fun h ↦ hc ⟨t, h⟩
    simp [liftedEigenvectorMat, Matrix.reindex_apply, h1, h2, hne]
  · have h1 : (rangeEquivSum j).symm s = Sum.inr ⟨s, hs⟩ :=
      (rangeEquivSum j).symm_apply_eq.mpr rfl
    simp [liftedEigenvectorMat, Matrix.reindex_apply, h1, h2, Matrix.one_apply, Subtype.ext_iff]

/-- The lifted eigenvector matrix `Q̃ = liftedEigenvectorMat j R` is orthogonal whenever `R` is,
and lifts a deflated spectral factorization `Λ_mbar + ρ v_mbar v_mbarᵀ = R Λ_R Rᵀ` to
`Λ + ρ vbar vbarᵀ = Q̃ Λ̃ Q̃ᵀ` (`L4465–4480`). -/
theorem liftedEigenvectorMat_spectral {m mbar : ℕ} (j : Fin mbar ↪ Fin m)
    {R : Matrix (Fin mbar) (Fin mbar) ℝ} (hR : Rᵀ * R = 1) :
    (liftedEigenvectorMat j R)ᵀ * liftedEigenvectorMat j R = 1 ∧
    (∀ (lam vbar : Fin m → ℝ) (lamR : Fin mbar → ℝ) (ρ : ℝ),
      (∀ s, s ∉ Set.range j → vbar s = 0) →
      diagonal (lam ∘ j) + ρ • vecMulVec (vbar ∘ j) (vbar ∘ j) = R * diagonal lamR * Rᵀ →
      let lamTilde : Fin m → ℝ := fun s ↦
        if hs : s ∈ Set.range j then lamR hs.choose else lam s
      diagonal lam + ρ • vecMulVec vbar vbar =
        liftedEigenvectorMat j R * diagonal lamTilde * (liftedEigenvectorMat j R)ᵀ) := by
  classical
  let e := rangeEquivSum j
  let Qblk : Matrix (Fin mbar ⊕ {s : Fin m // s ∉ Set.range j})
      (Fin mbar ⊕ {s : Fin m // s ∉ Set.range j}) ℝ := Matrix.fromBlocks R 0 0 1
  have hQblock : Qblkᵀ * Qblk = 1 := by
    dsimp only [Qblk]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply]
    simp [hR, Matrix.fromBlocks_one]
  have horth : (liftedEigenvectorMat j R)ᵀ * liftedEigenvectorMat j R = 1 := by
    rw [liftedEigenvectorMat, Matrix.transpose_reindex]
    simp only [Matrix.reindex_apply]
    rw [← Matrix.submatrix_mul Qblkᵀ Qblk e.symm e.symm e.symm e.symm.bijective, hQblock,
      Matrix.submatrix_one _ e.symm.injective]
  refine ⟨horth, fun lam vbar lamR ρ hv_zero hsub ↦ ?_⟩
  dsimp only
  set lamTilde : Fin m → ℝ := fun s ↦ if hs : s ∈ Set.range j then lamR hs.choose else lam s
  have hL : Matrix.reindex e.symm e.symm (diagonal lam + ρ • vecMulVec vbar vbar) =
      Matrix.fromBlocks (diagonal (lam ∘ j) + ρ • vecMulVec (vbar ∘ j) (vbar ∘ j))
        0 0 (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1) := by
    ext (t₁ | ⟨s₁, hs₁⟩) (t₂ | ⟨s₂, hs₂⟩)
    · simp [e, rangeEquivSum, Matrix.diagonal_apply, Matrix.vecMulVec_apply, j.injective.eq_iff]
    · simp [e, rangeEquivSum, Matrix.vecMulVec_apply, hv_zero s₂ hs₂,
        show j t₁ ≠ s₂ from fun h ↦ hs₂ ⟨t₁, h⟩]
    · simp [e, rangeEquivSum, Matrix.vecMulVec_apply, hv_zero s₁ hs₁,
        show s₁ ≠ j t₂ from fun h ↦ hs₁ ⟨t₂, h.symm⟩]
    · simp [e, rangeEquivSum, Matrix.diagonal_apply, Matrix.vecMulVec_apply, hv_zero s₁ hs₁,
        Subtype.ext_iff]
  have hdiag : Matrix.reindex e.symm e.symm (diagonal lamTilde) =
      Matrix.fromBlocks (diagonal lamR) 0 0
        (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1) := by
    ext (t₁ | ⟨s₁, hs₁⟩) (t₂ | ⟨s₂, hs₂⟩)
    · by_cases ht : t₁ = t₂
      · subst ht
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.diagonal_apply, ↓reduceIte, Matrix.fromBlocks_apply₁₁, e, rangeEquivSum, lamTilde]
        split_ifs with hmem
        · rw [j.injective hmem.choose_spec]
        · exact absurd ⟨t₁, rfl⟩ hmem
      · simp [e, rangeEquivSum, ht, j.injective.ne ht]
    · simp [e, rangeEquivSum, show j t₁ ≠ s₂ from fun h ↦ hs₂ ⟨t₁, h⟩]
    · simp [e, rangeEquivSum, show s₁ ≠ j t₂ from fun h ↦ hs₁ ⟨t₂, h.symm⟩]
    · by_cases hs : s₁ = s₂
      · subst hs
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.diagonal_apply, ↓reduceIte, Matrix.fromBlocks_apply₂₂, e, rangeEquivSum,
          lamTilde]
        split_ifs with h
        · exact absurd h hs₁
        · rfl
      · have hne : e (Sum.inr ⟨s₁, hs₁⟩) ≠ e (Sum.inr ⟨s₂, hs₂⟩) := fun heq ↦
          hs (by simpa [e, rangeEquivSum] using heq)
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.diagonal_apply, hne, ↓reduceIte, Matrix.fromBlocks_apply₂₂, Subtype.ext_iff, hs]
  have hblock : Matrix.fromBlocks (diagonal (lam ∘ j) + ρ • vecMulVec (vbar ∘ j) (vbar ∘ j))
        0 0 (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1) =
      Matrix.fromBlocks R 0 0 1 *
        Matrix.fromBlocks (diagonal lamR) 0 0
          (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1) *
        (Matrix.fromBlocks R 0 0 1)ᵀ := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hsub]
  have hL_back : diagonal lam + ρ • vecMulVec vbar vbar =
      (Matrix.fromBlocks (diagonal (lam ∘ j) + ρ • vecMulVec (vbar ∘ j) (vbar ∘ j))
        0 0 (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1)).submatrix
          e.symm e.symm := by
    have h1 := congrArg (fun M ↦ M.submatrix e.symm e.symm) hL
    simp only [Matrix.reindex_apply] at h1
    rw [← h1]
    ext a b; simp
  have hdiag_back : diagonal lamTilde =
      (Matrix.fromBlocks (diagonal lamR) 0 0
        (diagonal fun s : {s : Fin m // s ∉ Set.range j} ↦ lam s.1)).submatrix
          e.symm e.symm := by
    have h1 := congrArg (fun M ↦ M.submatrix e.symm e.symm) hdiag
    simp only [Matrix.reindex_apply] at h1
    rw [← h1]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hL_back, hblock,
    Matrix.submatrix_mul (Matrix.fromBlocks R 0 0 1 * _) _ e.symm e.symm e.symm e.symm.bijective,
    Matrix.submatrix_mul (Matrix.fromBlocks R 0 0 1) _ e.symm e.symm e.symm e.symm.bijective,
    ← hdiag_back]
  rfl

end AppendixH_DeflationAndLoewner

/-! ### Appendix H.3–H.5: Case B PSD, Downdates `ρ < 0`, Rank-`k` Updates & Repair -/

section AppendixH_CaseB_Downdate_RankK

private lemma rank_eq_of_isometry_conj {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix (Fin r) (Fin r) ℝ) : (Q * M * Qᵀ).rank = M.rank := by
  have hle1 : (Q * M * Qᵀ).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left (Q * M) Qᵀ).trans (Matrix.rank_mul_le_right Q M)
  have hM : Qᵀ * (Q * M * Qᵀ) * Q = M := by
    calc Qᵀ * (Q * M * Qᵀ) * Q = (Qᵀ * Q) * M * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  have hle2 : M.rank ≤ (Q * M * Qᵀ).rank := by
    conv_lhs => rw [← hM]
    exact (Matrix.rank_mul_le_left (Qᵀ * (Q * M * Qᵀ)) Q).trans
      (Matrix.rank_mul_le_right Qᵀ (Q * M * Qᵀ))
  exact le_antisymm hle1 hle2

private lemma rank_eq_card_of_posDef {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    M.rank = r := by
  have hinj : Function.Injective M.mulVecLin := fun x y hxy ↦ by
    have hsub : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
    by_contra hne
    have hpos := hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp [hsub] at hpos
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Case B-PSD-RankPreserving** (`sec:case-b-psd-2`, L4686–4703): when `uPerp Q u = 0`, the
`r × r` spectral factorization of `Λ + ρ v vᵀ` updates `B = Q Λ Qᵀ` while preserving rank when
`ρ > 0` and `∀ i, 0 < lam i`. -/
theorem caseB_rankPreserving_update {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (lam : Fin r → ℝ) (ρ : ℝ) {u : Fin m → ℝ} (hu : uPerp Q u = 0) :
    let v := Qᵀ *ᵥ u
    (∀ (U : Matrix (Fin r) (Fin r) ℝ) (lam' : Fin r → ℝ), Uᵀ * U = 1 →
      diagonal lam + ρ • vecMulVec v v = U * diagonal lam' * Uᵀ →
      (Q * U)ᵀ * (Q * U) = 1 ∧
        Q * diagonal lam * Qᵀ + ρ • vecMulVec u u = (Q * U) * diagonal lam' * (Q * U)ᵀ) ∧
    (0 < ρ → (∀ i, 0 < lam i) →
      (Q * diagonal lam * Qᵀ + ρ • vecMulVec u u).rank = r ∧
      (Q * diagonal lam * Qᵀ).rank = r) := by
  dsimp only
  have hcor := rankOne_eigenpair_correspondence hQ lam ρ hu
  refine ⟨fun U lam' hU hM ↦ hcor.2.2 U lam' hU hM, fun hρ hlam ↦ ?_⟩
  have hB_rank : (Q * diagonal lam * Qᵀ).rank = r := by
    rw [rank_eq_of_isometry_conj hQ]
    exact rank_eq_card_of_posDef (Matrix.PosDef.diagonal hlam)
  have hM_psd : (diagonal lam + ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_diagAddRankOne lam (Qᵀ *ᵥ u) ρ, fun x hx ↦ ?_⟩
    have hx1 : 0 < x ⬝ᵥ diagonal lam *ᵥ x := by
      simpa using (Matrix.PosDef.diagonal hlam).dotProduct_mulVec_pos hx
    have hx2 : 0 ≤ x ⬝ᵥ (ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)) *ᵥ x := by
      have hvec : (ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)).PosSemidef :=
        (Matrix.posSemidef_vecMulVec_self_star (Qᵀ *ᵥ u)).smul hρ.le
      simpa using hvec.dotProduct_mulVec_nonneg x
    rw [star_trivial, add_mulVec, dotProduct_add]
    linarith
  have hupd_rank : (Q * diagonal lam * Qᵀ + ρ • vecMulVec u u).rank = r := by
    rw [rankOne_update_of_uPerp_eq_zero Q lam ρ hu, rank_eq_of_isometry_conj hQ]
    exact rank_eq_card_of_posDef hM_psd
  exact ⟨hupd_rank, hB_rank⟩

/-- **Case B-PSD-RankIncreasing base case `r = 0`** (`L4712–4725`): for `B = 0` and `u ≠ 0`,
`0 + ρ u uᵀ = Q Λ Qᵀ` with single orthonormal column `u / ‖u‖` and eigenvalue `ρ ‖u‖²`. -/
theorem caseB_rankZero_update {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0) (ρ : ℝ) :
    let alpha := Real.sqrt (u ⬝ᵥ u)
    let ubar := (1 / alpha) • u
    let Q : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ ubar i
    let lam1 : Fin 1 → ℝ := fun _ ↦ ρ * alpha ^ 2
    0 < alpha ∧ Qᵀ * Q = 1 ∧
      (0 : Matrix (Fin m) (Fin m) ℝ) + ρ • vecMulVec u u = Q * diagonal lam1 * Qᵀ ∧
      (ρ ≠ 0 → ((0 : Matrix (Fin m) (Fin m) ℝ) + ρ • vecMulVec u u).rank = 1) := by
  dsimp only
  have hdot : 0 < u ⬝ᵥ u := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)) fun h ↦
      hu (funext fun i ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp h.symm i
      (Finset.mem_univ i)
  set alpha := Real.sqrt (u ⬝ᵥ u)
  have halpha : 0 < alpha := Real.sqrt_pos.mpr hdot
  have hsq : alpha ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hdot.le
  set ubar := (1 / alpha) • u
  set Q : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ ubar i
  set lam1 : Fin 1 → ℝ := fun _ ↦ ρ * alpha ^ 2
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, Q]
    calc ∑ x : Fin m, ubar x * ubar x
        = (1 / alpha ^ 2) * ∑ x : Fin m, u x * u x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by
            simp [ubar]; ring
      _ = 1 := by rw [show ∑ x : Fin m, u x * u x = u ⬝ᵥ u from rfl, ← hsq]
                  field_simp [halpha.ne']
  have hfac : (0 : Matrix (Fin m) (Fin m) ℝ) + ρ • vecMulVec u u = Q * diagonal lam1 * Qᵀ := by
    ext a b
    simp only [zero_add, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, ↓reduceIte, Q, lam1, ubar, Pi.smul_apply]
    field_simp [halpha.ne']
  refine ⟨halpha, hQ, hfac, fun hρ ↦ ?_⟩
  rw [hfac, rank_eq_of_isometry_conj hQ]
  have hinj : Function.Injective (diagonal lam1).mulVecLin := fun x y hxy ↦ by
    ext k; fin_cases k
    have hk := congrFun hxy 0
    simp only [Matrix.mulVecLin_apply, mulVec_diagonal, lam1] at hk
    exact mul_left_cancel₀ (mul_ne_zero hρ (pow_ne_zero 2 halpha.ne')) hk
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Case B-PSD-RankIncreasing inductive step** (`sec:case-b-psd`, L4728–4864): when
`uPerp Q u ≠ 0`, prepending `uBarPerp = (1 / ‖u_⊥‖) • u_⊥` to `Q`, `0` to `lam`, and `‖u_⊥‖` to
`Qᵀ u` produces an orthonormal `(r + 1)`-column basis `Q̂` with
`B + ρ u uᵀ = Q̂ (Λ̂ + ρ v̂ v̂ᵀ) Q̂ᵀ` and increases rank from `r` to `r + 1` when `ρ > 0` and
`∀ i, 0 < lam i`. -/
theorem caseB_rankIncreasing_update {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (lam : Fin r → ℝ) (ρ : ℝ) {u : Fin m → ℝ} (hu : uPerp Q u ≠ 0) :
    let up := uPerp Q u
    let alpha := Real.sqrt (up ⬝ᵥ up)
    let uBarPerp := (1 / alpha) • up
    let Qhat : Matrix (Fin m) (Fin (r + 1)) ℝ :=
      Matrix.of fun row col ↦ Fin.cases (uBarPerp row) (fun j ↦ Q row j) col
    let lamHat : Fin (r + 1) → ℝ := Fin.cases 0 lam
    let vHat : Fin (r + 1) → ℝ := Fin.cases alpha (Qᵀ *ᵥ u)
    0 < alpha ∧
    Qhatᵀ * Qhat = 1 ∧
    Q * diagonal lam * Qᵀ = Qhat * diagonal lamHat * Qhatᵀ ∧
    Qhatᵀ *ᵥ u = vHat ∧
    Qhat *ᵥ vHat = u ∧
    Q * diagonal lam * Qᵀ + ρ • vecMulVec u u =
      Qhat * (diagonal lamHat + ρ • vecMulVec vHat vHat) * Qhatᵀ ∧
    (0 < ρ → (∀ i, 0 < lam i) →
      (diagonal lamHat + ρ • vecMulVec vHat vHat).PosDef ∧
      (Q * diagonal lam * Qᵀ + ρ • vecMulVec u u).rank = r + 1) := by
  dsimp only
  set up := uPerp Q u
  have hdot : 0 < up ⬝ᵥ up := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (up i)) fun h ↦
      hu (funext fun i ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (up j)).mp h.symm i
      (Finset.mem_univ i)
  set alpha := Real.sqrt (up ⬝ᵥ up)
  have halpha : 0 < alpha := Real.sqrt_pos.mpr hdot
  have hsq : alpha ^ 2 = up ⬝ᵥ up := Real.sq_sqrt hdot.le
  set uBarPerp := (1 / alpha) • up
  set Qhat : Matrix (Fin m) (Fin (r + 1)) ℝ :=
    Matrix.of fun row col ↦ Fin.cases (uBarPerp row) (fun j ↦ Q row j) col
  set lamHat : Fin (r + 1) → ℝ := Fin.cases 0 lam
  set vHat : Fin (r + 1) → ℝ := Fin.cases alpha (Qᵀ *ᵥ u)
  have hQup : Qᵀ *ᵥ up = 0 := (dotProduct_uParallel_uPerp hQ u).1
  have hQubp : Qᵀ *ᵥ uBarPerp = 0 := by
    rw [show uBarPerp = (1 / alpha) • up from rfl, mulVec_smul, hQup, smul_zero]
  have hubp_norm : uBarPerp ⬝ᵥ uBarPerp = 1 := by
    rw [show uBarPerp = (1 / alpha) • up from rfl, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← hsq]
    field_simp [halpha.ne']
  have hQhat : Qhatᵀ * Qhat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [Qhat, dotProduct] using hubp_norm
      | succ j' =>
        have hj := congrFun hQubp j'
        have hj' : ∑ x : Fin m, uBarPerp x * Q x j' = 0 := by
          simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply,
            mul_comm] using hj
        simpa [Qhat, (Fin.succ_ne_zero j').symm] using hj'
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hi := congrFun hQubp i'
        simpa [Qhat, Matrix.mulVec, dotProduct] using hi
      | succ j' =>
        have hij := congrFun (congrFun hQ i') j'
        simpa [Qhat, Matrix.mul_apply, Matrix.one_apply] using hij
  have hB_eq : Q * diagonal lam * Qᵀ = Qhat * diagonal lamHat * Qhatᵀ := by
    ext a b
    have hR : (Qhat * diagonal lamHat) a 0 = 0 := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Qhat, lamHat]
    have hRs : ∀ i : Fin r, (Qhat * diagonal lamHat) a i.succ = (Q * diagonal lam) a i := by
      intro i
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [Qhat, lamHat, Matrix.diagonal_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, hR, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hRs i]; simp [Qhat]
  have hQhatT_u : Qhatᵀ *ᵥ u = vHat := by
    ext i
    cases i using Fin.cases with
    | zero =>
      have hperp := (dotProduct_uParallel_uPerp hQ u).2
      have hsplit : u = uParallel Q u + up := (uParallel_add_uPerp Q u).symm
      have hdot_u : uBarPerp ⬝ᵥ u = alpha := by
        calc uBarPerp ⬝ᵥ u
            = (1 / alpha) * (up ⬝ᵥ (uParallel Q u + up)) := by
              conv_lhs => rw [hsplit]
              simp [uBarPerp, smul_dotProduct, smul_eq_mul, mul_add]
          _ = (1 / alpha) * (up ⬝ᵥ uParallel Q u + up ⬝ᵥ up) := by rw [dotProduct_add]
          _ = (1 / alpha) * alpha ^ 2 := by rw [dotProduct_comm up, hperp, zero_add, hsq]
          _ = alpha := by field_simp [halpha.ne']
      simpa [Qhat, vHat, Matrix.mulVec] using hdot_u
    | succ i' =>
      simp [Qhat, vHat, Matrix.mulVec, dotProduct]
  have hQhat_vHat : Qhat *ᵥ vHat = u := by
    ext a
    have hmul : (Qhat *ᵥ vHat) a = alpha * uBarPerp a + (Q *ᵥ (Qᵀ *ᵥ u)) a := by
      simp [Qhat, vHat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
    rw [hmul, show alpha * uBarPerp a = up a by simp [uBarPerp]; field_simp [halpha.ne'],
      add_comm, ← uParallel_apply]
    exact congrFun (uParallel_add_uPerp Q u) a
  have hupd : Q * diagonal lam * Qᵀ + ρ • vecMulVec u u =
      Qhat * (diagonal lamHat + ρ • vecMulVec vHat vHat) * Qhatᵀ := by
    have houter : vecMulVec u u = Qhat * vecMulVec vHat vHat * Qhatᵀ := by
      conv_lhs => rw [← hQhat_vHat]
      ext a b
      simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
      rw [Finset.sum_mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hB_eq, houter]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨halpha, hQhat, hB_eq, hQhatT_u, hQhat_vHat, hupd, fun hρ hlam ↦ ?_⟩
  have hM_psd : (diagonal lamHat + ρ • vecMulVec vHat vHat).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_diagAddRankOne lamHat vHat ρ, fun x hx ↦ ?_⟩
    have h1 : x ⬝ᵥ diagonal lamHat *ᵥ x = ∑ i : Fin r, lam i * x i.succ ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_succ, lamHat, Fin.cases_zero,
        zero_mul, mul_zero, zero_add, Fin.cases_succ]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : x ⬝ᵥ (ρ • vecMulVec vHat vHat) *ᵥ x = ρ * (vHat ⬝ᵥ x) ^ 2 := by
      simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul,
        dotProduct_comm x vHat]
      ring
    rw [star_trivial, add_mulVec, dotProduct_add, h1, h2]
    have hs1 : 0 ≤ ∑ i : Fin r, lam i * x i.succ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).le (sq_nonneg _)
    have hs2 : 0 ≤ ρ * (vHat ⬝ᵥ x) ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
    refine lt_of_le_of_ne (add_nonneg hs1 hs2) fun heq0 ↦ hx ?_
    have hzero1 : ∑ i : Fin r, lam i * x i.succ ^ 2 = 0 := by linarith
    have hzero2 : ρ * (vHat ⬝ᵥ x) ^ 2 = 0 := by linarith
    have hsucc : ∀ i : Fin r, x i.succ = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_nonneg (hlam k).le (sq_nonneg _))).mp hzero1 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hlam i).ne')
    have hvx : vHat ⬝ᵥ x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero2).resolve_left hρ.ne')
    have hx0 : x 0 = 0 := by
      simp only [dotProduct, Fin.sum_univ_succ, vHat, Fin.cases_zero, Fin.cases_succ, hsucc,
        mul_zero, Finset.sum_const_zero, add_zero] at hvx
      exact (mul_eq_zero.mp hvx).resolve_left halpha.ne'
    ext k; cases k using Fin.cases <;> simp [hx0, hsucc]
  refine ⟨hM_psd, ?_⟩
  rw [hupd, rank_eq_of_isometry_conj hQhat]
  exact rank_eq_card_of_posDef hM_psd

/-- **Downdate sign flip** (`sec:downdate-with-rho`, L4946–4960): for `ρ < 0`,
`diagonal lam + ρ • vecMulVec v v = -(diagonal (-lam) + (-ρ) • vecMulVec v v)`, negating and
reversing the ascending eigenvalues. -/
theorem downdate_sign_flip {m : ℕ} (lam v : Fin m → ℝ) (ρ : ℝ) :
    let C := diagonal lam + ρ • vecMulVec v v
    let Cneg := diagonal (-lam) + (-ρ) • vecMulVec v v
    let hC := isHermitian_diagAddRankOne lam v ρ
    let hCneg := isHermitian_diagAddRankOne (-lam) v (-ρ)
    C = -Cneg ∧
      ∀ i : Fin (Fintype.card (Fin m)), hC.eigenvaluesInc i = -hCneg.eigenvaluesInc i.rev := by
  dsimp only
  have hmat : diagonal lam + ρ • vecMulVec v v = -(diagonal (-lam) + (-ρ) • vecMulVec v v) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]; ring
  refine ⟨hmat, fun i ↦ ?_⟩
  have hneg := (isHermitian_diagAddRankOne lam v ρ).eigenvaluesInc_neg i.rev
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr
    (show -(diagonal lam + ρ • vecMulVec v v) = diagonal (-lam) + (-ρ) • vecMulVec v v by
      rw [hmat, neg_neg])
    (isHermitian_diagAddRankOne lam v ρ).neg (isHermitian_diagAddRankOne (-lam) v (-ρ))
  have hcongr_i := congrFun hcongr i.rev
  rw [Fin.rev_rev] at hneg
  linarith

/-- At most one eigenvalue can hit zero during a rank-1 downdate (`L4961–4966`): if `lam` is
nondecreasing with `∀ i, 0 < lam i`, `v ⬝ᵥ v = 1`, and `ρ < 0`, then every updated eigenvalue
with index `0 < i.1` stays strictly positive. -/
theorem downdate_at_most_one_zero_eigenvalue {m : ℕ} {lam v : Fin m → ℝ}
    (hlam : Monotone lam) (hpos : ∀ i, 0 < lam i) (hv : v ⬝ᵥ v = 1) {ρ : ℝ} (hρ : ρ < 0) :
    let hC := isHermitian_diagAddRankOne lam v ρ
    ∀ (i : Fin m), 0 < i.1 → 0 < hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) := by
  dsimp only
  intro i hi
  have hupd := (rankOne_eigenvalue_updates hlam hv ρ).2.2.1 hρ
  exact lt_of_lt_of_le (hpos ⟨i.1 - 1, by omega⟩) (hupd.2.1 i hi)

/-- Rank-drop column reduction (`L4966–4972`): when the lowest updated eigenvalue `lam' 0 = 0`,
dropping the first column of `Q̃` yields an orthonormal `m × r` factorization of the same
matrix. -/
theorem downdate_rank_drop_reduction {m r : ℕ} {Qtilde : Matrix (Fin m) (Fin (r + 1)) ℝ}
    (hQ : Qtildeᵀ * Qtilde = 1) {lam' : Fin (r + 1) → ℝ} (h0 : lam' 0 = 0) :
    let Qred : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun row j ↦ Qtilde row j.succ
    Qredᵀ * Qred = 1 ∧
      Qtilde * diagonal lam' * Qtildeᵀ = Qred * diagonal (lam' ∘ Fin.succ) * Qredᵀ := by
  dsimp only
  set Qred : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun row j ↦ Qtilde row j.succ
  have hQred : Qredᵀ * Qred = 1 := by
    ext i j
    have hij := congrFun (congrFun hQ i.succ) j.succ
    simpa [Qred, Matrix.mul_apply, Matrix.one_apply] using hij
  have hfac : Qtilde * diagonal lam' * Qtildeᵀ = Qred * diagonal (lam' ∘ Fin.succ) * Qredᵀ := by
    ext a b
    have h0col : (Qtilde * diagonal lam') a 0 = 0 := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, h0]
    have hsuc : ∀ j : Fin r, (Qtilde * diagonal lam') a j.succ =
        (Qred * diagonal (lam' ∘ Fin.succ)) a j := fun j ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [Qred, Matrix.diagonal_apply, (Fin.succ_ne_zero j).symm]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, h0col, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsuc j]; simp [Qred]
  exact ⟨hQred, hfac⟩

/-- Rank-`k` update decomposition (`sec:rank-k-more-than-one`, L4978–5008):
`B + ρ (U Uᵀ)` equals the sequential fold of `k` rank-1 column updates, and factors inside
the eigenbasis `Q` whenever `(Q * Qᵀ) * U = U`. -/
theorem rankK_sequential_fold {m k r : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (ρ : ℝ) :
    Fin.foldl k (fun M t ↦ M + ρ • vecMulVec (fun i ↦ U i t) (fun i ↦ U i t)) B =
      B + ρ • (U * Uᵀ) ∧
    (∀ (Q : Matrix (Fin m) (Fin r) ℝ) (lam : Fin r → ℝ), (Q * Qᵀ) * U = U →
      Q * diagonal lam * Qᵀ + ρ • (U * Uᵀ) =
        Q * (diagonal lam + ρ • ((Qᵀ * U) * (Qᵀ * U)ᵀ)) * Qᵀ) := by
  have hsum : U * Uᵀ = ∑ t : Fin k, vecMulVec (fun i ↦ U i t) (fun i ↦ U i t) := by
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  let f : Fin k → Matrix (Fin m) (Fin m) ℝ :=
    fun t ↦ ρ • vecMulVec (fun i ↦ U i t) (fun i ↦ U i t)
  have hfold : ∀ (n : ℕ) (hn : n ≤ k) (M : Matrix (Fin m) (Fin m) ℝ),
      Fin.foldl n (fun acc (t : Fin n) ↦ acc + f (t.castLE hn)) M =
        M + ∑ t : Fin n, f (t.castLE hn) := by
    intro n hn M
    induction n generalizing M with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ_last]
      have hcast : (fun acc (t : Fin n) ↦ acc + f (t.castSucc.castLE hn)) =
          (fun acc (t : Fin n) ↦ acc + f (t.castLE (Nat.le_of_succ_le hn))) := rfl
      rw [hcast, ih (Nat.le_of_succ_le hn), Fin.sum_univ_castSucc, add_assoc]
      rfl
  have h1 : Fin.foldl k (fun M t ↦ M + ρ • vecMulVec (fun i ↦ U i t) (fun i ↦ U i t)) B =
      B + ρ • (U * Uᵀ) := by
    have h := hfold k le_rfl B
    simpa only [f, Fin.castLE_refl, ← Finset.smul_sum, ← hsum] using h
  refine ⟨h1, fun Q lam hproj ↦ ?_⟩
  have hU : U * Uᵀ = Q * ((Qᵀ * U) * (Qᵀ * U)ᵀ) * Qᵀ := by
    have hU' : Uᵀ = Uᵀ * (Q * Qᵀ) := by
      have := congrArg Matrix.transpose hproj
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this.symm
    have hU_eq : ((Q * Qᵀ) * U) * (Uᵀ * (Q * Qᵀ)) = U * Uᵀ := by
      rw [hproj, ← hU']
    calc U * Uᵀ = ((Q * Qᵀ) * U) * (Uᵀ * (Q * Qᵀ)) := hU_eq.symm
      _ = Q * ((Qᵀ * U) * (Qᵀ * U)ᵀ) * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hU]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Literal-statement disproof for Appendix H.5 (L5013, L5017): omitting `ρ` inside
`det(I_k + ρ Vᵀ (Λ - μ I)⁻¹ V)` fails for `ρ = 2`, `Λ = 1 : Matrix (Fin 2) (Fin 2) ℝ`,
`V = 1`, `μ = 0` (`9 ≠ 4`). -/
theorem rankK_secular_literal_disproof :
    let ρ : ℝ := 2
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : ℝ := 0
    (diagonal lam + ρ • (V * Vᵀ) - μ • 1).det = 9 ∧
      (diagonal lam - μ • 1).det * (1 + Vᵀ * (diagonal lam - μ • 1)⁻¹ * V).det = 4 ∧
      (diagonal lam + ρ • (V * Vᵀ) - μ • 1).det ≠
        (diagonal lam - μ • 1).det * (1 + Vᵀ * (diagonal lam - μ • 1)⁻¹ * V).det ∧
      (1 + Vᵀ * (diagonal lam - μ • 1)⁻¹ * V).det ≠
        (1 + ρ • (Vᵀ * (diagonal lam - μ • 1)⁻¹ * V)).det := by
  dsimp only
  have h1 : (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) + (2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) -
      (0 : ℝ) • 1) = (3 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet1 : (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) +
      (2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ) - (0 : ℝ) • 1).det = 9 := by
    rw [h1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hinv : (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) -
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 := by
    have hdiag1 : diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := diagonal_one
    simp [hdiag1]
  have h2 : (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) -
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det *
      (1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) - (0 : ℝ) • 1)⁻¹ * 1).det = 4 := by
    have hdiag1 : diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := diagonal_one
    rw [hinv]
    simp only [hdiag1, zero_smul, sub_zero, Matrix.det_one, one_mul, Matrix.transpose_one]
    rw [show (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have h3 : (1 + (2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) - (0 : ℝ) • 1)⁻¹ * 1)).det = 9 := by
    rw [hinv]
    simp only [Matrix.transpose_one, Matrix.one_mul]
    rw [show (1 + (2 : ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ) = (3 : ℝ) • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  refine ⟨hdet1, h2, ?_, ?_⟩
  · rw [hdet1, h2]; norm_num
  · have h4 : (1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) - (0 : ℝ) • 1)⁻¹ * 1).det = 4 := by
      simpa [diagonal_one] using h2
    rw [h4, h3]; norm_num

/-- **Sylvester determinant repair for rank-`k` updates** (repaired L5013 & L5017):
whenever `∀ i, lam i ≠ μ`,
`det(diagonal lam + ρ V Vᵀ - μ I) = det(diagonal lam - μ I) *`
`det(I_k + ρ Vᵀ (diagonal lam - μ I)⁻¹ V)`. -/
theorem rankK_secular_det_repaired {m k : ℕ} (lam : Fin m → ℝ) (V : Matrix (Fin m) (Fin k) ℝ)
    (ρ μ : ℝ) (hμ : ∀ i, lam i ≠ μ) :
    (diagonal lam + ρ • (V * Vᵀ) - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det =
      (diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det *
        ((1 : Matrix (Fin k) (Fin k) ℝ) +
          ρ • (Vᵀ * (diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * V)).det := by
  set D : Matrix (Fin m) (Fin m) ℝ := diagonal (fun i ↦ lam i - μ)
  have hD_eq : diagonal lam - μ • (1 : Matrix (Fin m) (Fin m) ℝ) = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hD_mul_inv : D * D⁻¹ = 1 := by
    have hd : IsUnit (fun i ↦ lam i - μ) :=
      Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (sub_ne_zero.mpr (hμ i))
    dsimp only [D]
    rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (lam i - μ) * Ring.inverse (fun i ↦ lam i - μ) i) = fun _ ↦ 1 from
        Ring.mul_inverse_cancel _ hd,
      Matrix.diagonal_one]
  have hfac : diagonal lam + ρ • (V * Vᵀ) - μ • (1 : Matrix (Fin m) (Fin m) ℝ) =
      D * (1 + (D⁻¹ * (ρ • V)) * Vᵀ) := by
    calc diagonal lam + ρ • (V * Vᵀ) - μ • (1 : Matrix (Fin m) (Fin m) ℝ)
        = D + ρ • (V * Vᵀ) := by rw [← hD_eq]; abel
      _ = D * 1 + (D * D⁻¹) * ((ρ • V) * Vᵀ) := by
          rw [Matrix.mul_one, hD_mul_inv, Matrix.one_mul, Matrix.smul_mul]
      _ = D * (1 + (D⁻¹ * (ρ • V)) * Vᵀ) := by
          rw [Matrix.mul_add]
          simp only [Matrix.mul_assoc]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm (D⁻¹ * (ρ • V)) Vᵀ, hD_eq]
  congr 2
  simp only [Matrix.mul_smul, Matrix.mul_assoc]

end AppendixH_CaseB_Downdate_RankK

end Papers.arxiv_2605_29448
