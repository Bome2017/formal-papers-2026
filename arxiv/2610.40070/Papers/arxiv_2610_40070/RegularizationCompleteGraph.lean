module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.RegularizationAR1

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.PosDef

/-!
# Complete-Graph Equicorrelated Closed Form and Default Regularization

This module formalizes the equicorrelated complete-graph closed form and the default
regularization parameter `defaultRegularization` from Section 4.4 (`subsec:choice-epsilon`) of
*Graphical Modeling from Marginal Information via Optimal Transport* (`arXiv:2610.40070v1`):

* Exact equicorrelated covariance `equicorrCovMat` and precision `equicorrPrecMat` for the complete
  graph `⊤` with scalar marginals `σ² I_d`.
* Default regularization parameter `defaultRegularization`, its scaling and nonnegativity
  properties, and its specialization to path and complete graphs.

## Main declarations

* `equicorrCovMat`, `equicorrPrecMat`, `equicorrCovMat_posDef`,
  `equicorrPrecMat_mul_equicorrCovMat`, `equicorrCovMat_inv`, `graphSolution_top_eq_equicorrCovMat`
* `defaultRegularization`, `defaultRegularization_bandedGraph_one`, `defaultRegularization_top`,
  `graphSolution_bandedGraph_one_defaultRegularization`, `exists_ar1Corr_eq_defaultRegularization`

## Source correspondence

* Section 4.4 (`multimargins_main.tex:546-554`, `subsec:choice-epsilon`): complete-graph
  equicorrelated closed form and `defaultRegularization`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix

public section

/-! ### Complete Graph Equicorrelated Closed Form -/

/-- Equicorrelated covariance matrix
`C = \sigma^2 [(1 - \rho) I_p + \rho 1_p 1_p^\top] \otimes I_d`. -/
noncomputable def equicorrCovMat (p d : ℕ) (σSq ρ : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if a = b then σSq * ((if i = j then 1 - ρ else 0) + ρ) else 0

lemma equicorrCovMat_def (p d : ℕ) (σSq ρ : ℝ) :
    equicorrCovMat p d σSq ρ =
      Matrix.of fun (i, a) (j, b) ↦
        if a = b then σSq * ((if i = j then 1 - ρ else 0) + ρ) else 0 := by
  rfl

@[simp]
lemma equicorrCovMat_apply (p d : ℕ) (σSq ρ : ℝ) (i j : Fin p) (a b : Fin d) :
    equicorrCovMat p d σSq ρ (i, a) (j, b) =
      if a = b then σSq * ((if i = j then 1 - ρ else 0) + ρ) else 0 := by
  rfl

lemma equicorrCovMat_isSymm (p d : ℕ) (σSq ρ : ℝ) :
    (equicorrCovMat p d σSq ρ).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, equicorrCovMat_apply]
  by_cases hab : a = b
  · subst hab
    simp [eq_comm]
  · simp [hab, Ne.symm hab]

lemma blockDiag_equicorrCovMat (p d : ℕ) (σSq ρ : ℝ) :
    blockDiag (equicorrCovMat p d σSq ρ) =
      fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i a b
  simp only [blockDiag_apply, equicorrCovMat_apply, ↓reduceIte, sub_add_cancel, mul_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Positive definiteness of `equicorrCovMat p d σSq ρ` when `0 < σSq` and `0 ≤ ρ < 1`
(`subsec:choice-epsilon`). -/
theorem equicorrCovMat_posDef {p d : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (equicorrCovMat p d σSq ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (equicorrCovMat_isSymm p d σSq ρ), fun {x} hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (equicorrCovMat p d σSq ρ *ᵥ x) =
      ∑ a : Fin d, σSq * ((1 - ρ) * ∑ i : Fin p, x (i, a) ^ 2 +
        ρ * (∑ i : Fin p, x (i, a)) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, star_trivial, equicorrCovMat_apply]
    calc
      ∑ i : Fin p, ∑ a : Fin d, x (i, a) *
          ∑ j : Fin p, ∑ b : Fin d,
            (if a = b then σSq * ((if i = j then 1 - ρ else 0) + ρ) else 0) * x (j, b)
          = ∑ a : Fin d, ∑ i : Fin p, ∑ j : Fin p,
              σSq * (x (i, a) * ((if i = j then 1 - ρ else 0) + ρ) * x (j, a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; ring
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ a : Fin d, σSq * ((1 - ρ) * ∑ i : Fin p, x (i, a) ^ 2 +
            ρ * (∑ i : Fin p, x (i, a)) ^ 2) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsplit : ∀ i j : Fin p,
            σSq * (x (i, a) * ((if i = j then 1 - ρ else 0) + ρ) * x (j, a)) =
              σSq * ((if i = j then (1 - ρ) * x (i, a) ^ 2 else 0) +
                ρ * (x (i, a) * x (j, a))) := fun i j ↦ by
          split_ifs with hij
          · subst hij; ring
          · ring
        simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        have hd : (∑ i : Fin p, ∑ j : Fin p,
            if i = j then (1 - ρ) * x (i, a) ^ 2 else 0) =
            (1 - ρ) * ∑ i : Fin p, x (i, a) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hr : (∑ i : Fin p, ∑ j : Fin p, ρ * (x (i, a) * x (j, a))) =
            ρ * (∑ i : Fin p, x (i, a)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hd, hr]
  rw [hquad]
  have hex : ∃ a₀ : Fin d, ∃ i₀ : Fin p, x (i₀, a₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext ⟨i, a⟩
    exact hall a i
  obtain ⟨a₀, i₀, hia⟩ := hex
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  · exact mul_nonneg hσ.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hρ₀ (sq_nonneg _)))
  · have hsum_pos : 0 < ∑ i : Fin p, x (i, a₀) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hia⟩
    exact mul_pos hσ (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hρ₁) hsum_pos)
      (mul_nonneg hρ₀ (sq_nonneg _)))

/-- Equicorrelated precision matrix inverse to `equicorrCovMat p d σSq ρ`. -/
noncomputable def equicorrPrecMat (p d : ℕ) (σSq ρ : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if a = b then
      (if i = j then 1 + ((p : ℝ) - 2) * ρ else -ρ) /
        (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ))
    else 0

lemma equicorrPrecMat_def (p d : ℕ) (σSq ρ : ℝ) :
    equicorrPrecMat p d σSq ρ =
      Matrix.of fun (i, a) (j, b) ↦
        if a = b then
          (if i = j then 1 + ((p : ℝ) - 2) * ρ else -ρ) /
            (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ))
        else 0 := by
  rfl

@[simp]
lemma equicorrPrecMat_apply (p d : ℕ) (σSq ρ : ℝ) (i j : Fin p) (a b : Fin d) :
    equicorrPrecMat p d σSq ρ (i, a) (j, b) =
      if a = b then
        (if i = j then 1 + ((p : ℝ) - 2) * ρ else -ρ) /
          (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ))
      else 0 := by
  rfl

lemma equicorrPrecMat_isSymm (p d : ℕ) (σSq ρ : ℝ) :
    (equicorrPrecMat p d σSq ρ).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, equicorrPrecMat_apply]
  by_cases hab : a = b
  · subst hab
    simp [eq_comm]
  · simp [hab, Ne.symm hab]

private lemma equicorr_denom_pos {p : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    0 < σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h2 : 0 < 1 + ((p : ℝ) - 1) * ρ := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  exact mul_pos (mul_pos hσ h1) h2

/-- Matrix-inverse product identity `equicorrPrecMat * equicorrCovMat = 1`
(`subsec:choice-epsilon`). -/
theorem equicorrPrecMat_mul_equicorrCovMat {p d : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    equicorrPrecMat p d σSq ρ * equicorrCovMat p d σSq ρ = 1 := by
  have hden : σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) ≠ 0 :=
    (equicorr_denom_pos hσ hρ₀ hρ₁).ne'
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ₁).ne'
  have h1pρ : 1 + ((p : ℝ) - 1) * ρ ≠ 0 := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith [mul_nonneg hp0 hρ₀]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, equicorrPrecMat_apply, equicorrCovMat_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b
  · subst hab
    have hc : ∀ k : Fin p,
        (∑ c : Fin d,
          (if a = c then (if i = k then 1 + ((p : ℝ) - 2) * ρ else -ρ) /
            (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ)) else 0) *
          (if c = a then σSq * ((if k = j then 1 - ρ else 0) + ρ) else 0)) =
          ((1 - ρ) * (1 + ((p : ℝ) - 1) * ρ))⁻¹ *
            (((if i = k then 1 + ((p : ℝ) - 1) * ρ else 0) - ρ) *
              ((if k = j then 1 - ρ else 0) + ρ)) := fun k ↦ by
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        have hlin : (if i = k then 1 + ((p : ℝ) - 2) * ρ else -ρ) =
            (if i = k then 1 + ((p : ℝ) - 1) * ρ else 0) - ρ := by
          split_ifs <;> ring
        rw [hlin]
        field_simp [hσ.ne', h1ρ, h1pρ]
      · intro c _ hca; simp [hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hc, ← Finset.mul_sum]
    have hsum : (∑ k : Fin p, ((if i = k then 1 + ((p : ℝ) - 1) * ρ else 0) - ρ) *
        ((if k = j then 1 - ρ else 0) + ρ)) =
        if i = j then (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) else 0 := by
      have hexp : ∀ k : Fin p,
          ((if i = k then 1 + ((p : ℝ) - 1) * ρ else 0) - ρ) *
            ((if k = j then 1 - ρ else 0) + ρ) =
            (if k = i then (if i = j then (1 + ((p : ℝ) - 1) * ρ) * (1 - ρ) else 0) else 0) +
            (if k = i then (1 + ((p : ℝ) - 1) * ρ) * ρ else 0) -
            (if k = j then ρ * (1 - ρ) else 0) - ρ ^ 2 := fun k ↦ by
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki hkj; simp; ring
        · subst hki; simp [hkj]; ring
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, Ne.symm hki, hkj]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin p,
          if k = i then (if i = j then (1 + ((p : ℝ) - 1) * ρ) * (1 - ρ) else 0) else 0) =
          if i = j then (1 + ((p : ℝ) - 1) * ρ) * (1 - ρ) else 0 := by
        rw [Finset.sum_eq_single i] <;> simp_all
      have hs2 : (∑ k : Fin p, if k = i then (1 + ((p : ℝ) - 1) * ρ) * ρ else 0) =
          (1 + ((p : ℝ) - 1) * ρ) * ρ := by
        rw [Finset.sum_eq_single i] <;> simp_all
      have hs3 : (∑ k : Fin p, if k = j then ρ * (1 - ρ) else 0) = ρ * (1 - ρ) := by
        rw [Finset.sum_eq_single j] <;> simp_all
      have hs4 : (∑ _ : Fin p, ρ ^ 2) = (p : ℝ) * ρ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hs1, hs2, hs3, hs4]
      split_ifs <;> ring
    rw [hsum]
    by_cases hij : i = j
    · simp only [hij, and_self, ↓reduceIte]
      exact inv_mul_cancel₀ (mul_ne_zero h1ρ h1pρ)
    · simp [hij]
  · have hc0 : ∀ k : Fin p, ∀ c : Fin d,
        (if a = c then (if i = k then 1 + ((p : ℝ) - 2) * ρ else -ρ) /
          (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ)) else 0) *
        (if c = b then σSq * ((if k = j then 1 - ρ else 0) + ρ) else 0) = 0 := fun k c ↦ by
      by_cases hac : a = c
      · have hcb : c ≠ b := fun h ↦ hab (hac.trans h)
        simp [hcb]
      · simp [hac]
    simp [hc0, hab]

lemma equicorrCovMat_inv {p d : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (equicorrCovMat p d σSq ρ)⁻¹ = equicorrPrecMat p d σSq ρ :=
  Matrix.inv_eq_left_inv (equicorrPrecMat_mul_equicorrCovMat hσ hρ₀ hρ₁)

/-- Closed-form complete-graph entropic OT solution (`subsec:choice-epsilon`): for `0 < σSq`,
`0 < ρ < 1`, and scalar marginals `σSq • 1`, the equicorrelated covariance
`equicorrCovMat p d σSq ρ` solves the complete-graph problem at regularization
`ε = σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) / ρ`. -/
theorem graphSolution_top_eq_equicorrCovMat {p d : ℕ} {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    graphSolution (⊤ : SimpleGraph (Fin p))
        (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
        (σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) / ρ) =
      equicorrCovMat p d σSq ρ := by
  symm
  have hden : 0 < σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) :=
    equicorr_denom_pos hσ hρ₀.le hρ₁
  have hε : 0 < σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) / ρ := div_pos hden hρ₀
  have hS : ∀ _ : Fin p, (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    fun _ ↦ Matrix.PosDef.one.smul hσ
  have hC_pd : (equicorrCovMat p d σSq ρ).PosDef :=
    equicorrCovMat_posDef hσ hρ₀.le hρ₁
  have hC_mem : equicorrCovMat p d σSq ρ ∈
      CovConstraintSet (fun _ : Fin p ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, blockDiag_equicorrCovMat p d σSq ρ⟩
  let G : SimpleGraph (Fin p) := ⊤
  let C := equicorrCovMat p d σSq ρ
  let ε := σSq * (1 - ρ) * (1 + ((p : ℝ) - 1) * ρ) / ρ
  let M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := ε • C⁻¹ - tensorLaplacian G d
  let Λ : Fin p → Matrix (Fin d) (Fin d) ℝ := blockDiag M
  have hM_symm : M.IsSymm :=
    ((Matrix.isHermitian_iff_isSymm.mp hC_pd.inv.isHermitian).smul ε).sub
      (tensorLaplacian_isSymm G d)
  have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by
    rw [show Λ i = M.submatrix (Prod.mk i) (Prod.mk i) from blockDiag_def M i]
    exact hM_symm.submatrix (Prod.mk i)
  refine graphSolution_of_kkt G hε hS hC_mem hC_pd ⟨Λ, hΛ_symm, ?_⟩
  rw [equicorrCovMat_inv hσ hρ₀.le hρ₁]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [M, Λ, Matrix.add_apply, blockDiagAdj_apply, ↓reduceIte, blockDiag_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [equicorrCovMat_inv hσ hρ₀.le hρ₁]
    ring
  · have hadj : G.Adj i j := hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, equicorrPrecMat_apply,
      tensorLaplacian_apply, hij, ↓reduceIte, hadj, blockDiagAdj_apply, add_zero]
    by_cases hab : a = b
    · subst hab
      have h1pρ : 1 + ρ * ((p : ℝ) - 1) ≠ 0 := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        nlinarith
      simp only [↓reduceIte]
      field_simp [hden.ne', hρ₀.ne']
    · simp [hab]

/-! ### Default Regularization Parameter -/

/-- Default regularization parameter `\varepsilon = \bar{\sigma}^2 \cdot \bar{\delta} / 2`,
where `\bar{\sigma}^2 = (p d)^{-1} \sum_i \mathrm{tr}(\Sigma_i)` and
`\bar{\delta} = p^{-1} \sum_i \delta_i` (`subsec:choice-epsilon`). -/
noncomputable def defaultRegularization {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (((p * d : ℕ) : ℝ)⁻¹ * ∑ i : Fin p, (S i).trace) *
    ((p : ℝ)⁻¹ * ∑ i : Fin p, (G.degree i : ℝ)) / 2

lemma defaultRegularization_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    defaultRegularization G S =
      (((p * d : ℕ) : ℝ)⁻¹ * ∑ i : Fin p, (S i).trace) *
        ((p : ℝ)⁻¹ * ∑ i : Fin p, (G.degree i : ℝ)) / 2 := by
  rfl

lemma defaultRegularization_smul {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {d : ℕ} (c : ℝ) (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    defaultRegularization G (fun i ↦ c • S i) = c * defaultRegularization G S := by
  simp only [defaultRegularization_def, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma defaultRegularization_nonneg {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef) :
    0 ≤ defaultRegularization G S := by
  rw [defaultRegularization_def]
  have htr : 0 ≤ ∑ i : Fin p, (S i).trace := Finset.sum_nonneg fun i _ ↦ (hS i).trace_nonneg
  have hdeg : 0 ≤ ∑ i : Fin p, (G.degree i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  positivity

private lemma sum_degree_bandedGraph_one (p : ℕ) :
    ∑ i : Fin p, ((bandedGraph p 1).degree i : ℝ) = 2 * ((p - 1 : ℕ) : ℝ) := by
  have hdeg : ∀ i : Fin p, ((bandedGraph p 1).degree i : ℝ) =
      ∑ j : Fin p, if (bandedGraph p 1).Adj i j then (1 : ℝ) else 0 := by
    intro i
    rw [SimpleGraph.degree_eq_sum_if_adj]
  simp_rw [hdeg, bandedGraph_one_eq_path]
  have hsplit : ∀ i j : Fin p,
      (if Nat.dist i.1 j.1 = 1 then (1 : ℝ) else 0) =
        (if j.1 = i.1 + 1 then (1 : ℝ) else 0) + (if i.1 = j.1 + 1 then (1 : ℝ) else 0) := by
    intro i j
    rw [Nat.dist_eq_max_sub_min]
    split_ifs <;> first | omega | norm_num
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hup : (∑ i : Fin p, ∑ j : Fin p, if j.1 = i.1 + 1 then (1 : ℝ) else 0) =
      ((p - 1 : ℕ) : ℝ) := by
    have hinner : ∀ i : Fin p,
        (∑ j : Fin p, if j.1 = i.1 + 1 then (1 : ℝ) else 0) =
          if i.1 + 1 < p then (1 : ℝ) else 0 := by
      intro i
      by_cases hi : i.1 + 1 < p
      · rw [ite_eq_left hi, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp
        · intro j _ hj
          have : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : j.1 ≠ i.1 + 1 := by have := j.isLt; omega
        simp [this]
    simp_rw [hinner]
    cases p with
    | zero => simp
    | succ m =>
      have hcard : (∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then (1 : ℝ) else 0) = (m : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
        rw [ite_eq_right hlast, add_zero]
        simp
      simpa using hcard
  have hdn : (∑ i : Fin p, ∑ j : Fin p, if i.1 = j.1 + 1 then (1 : ℝ) else 0) =
      ((p - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    exact hup
  rw [hup, hdn, two_mul]

/-- Exact value of `defaultRegularization` on the path graph `bandedGraph p 1` with scalar
marginals `σSq • 1` (`subsec:choice-epsilon`). -/
theorem defaultRegularization_bandedGraph_one {p d : ℕ} (hp : 1 ≤ p) (hd : 0 < d) (σSq : ℝ) :
    defaultRegularization (bandedGraph p 1) (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      σSq * ((p : ℝ) - 1) / p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [defaultRegularization_def, sum_degree_bandedGraph_one]
  have htr : (∑ _ : Fin p, (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).trace) =
      ((p * d : ℕ) : ℝ) * σSq := by
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    ring
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  rw [htr, hp1]
  push_cast
  field_simp [hp0, hd0]

/-- Exact value of `defaultRegularization` on the complete graph `⊤` with scalar marginals
`σSq • 1` (`subsec:choice-epsilon`). -/
theorem defaultRegularization_top {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (σSq : ℝ) :
    defaultRegularization (⊤ : SimpleGraph (Fin p))
        (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      σSq * ((p : ℝ) - 1) / 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [defaultRegularization_def]
  have htr : (∑ _ : Fin p, (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).trace) =
      ((p * d : ℕ) : ℝ) * σSq := by
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    ring
  have hdeg : (∑ i : Fin p, (((⊤ : SimpleGraph (Fin p)).degree i) : ℝ)) =
      (p : ℝ) * ((p : ℝ) - 1) := by
    have htop : ∀ i : Fin p, (⊤ : SimpleGraph (Fin p)).degree i = p - 1 := fun i ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
        Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp, Nat.cast_one]
    simp [htop, hp1]
    ring
  rw [htr, hdeg]
  push_cast
  field_simp [hp0, hd0]

/-- Matching the path-graph closed form with `defaultRegularization` induces an AR(1) coupling whose
nearest-neighbor correlation solves `(1 - ρ ^ 2) / ρ = (p - 1) / p` (`subsec:choice-epsilon`). -/
theorem graphSolution_bandedGraph_one_defaultRegularization {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hmatch : (1 - ρ ^ 2) / ρ = ((p : ℝ) - 1) / p) :
    graphSolution (bandedGraph p 1) (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
        (defaultRegularization (bandedGraph p 1)
          (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ar1CovMat p d σSq ρ := by
  rw [defaultRegularization_bandedGraph_one (by omega) hd σSq,
    show σSq * ((p : ℝ) - 1) / p = σSq * (1 - ρ ^ 2) / ρ by
      rw [mul_div_assoc, ← hmatch, ← mul_div_assoc]]
  exact graphSolution_path_eq_ar1CovMat hp hσ hρ₀ hρ₁

/-- Existence of a unique moderate coupling parameter `ρ ∈ (0, 1)` matching
`defaultRegularization` on the path graph `bandedGraph p 1` for every `2 ≤ p`
(`subsec:choice-epsilon`). -/
theorem exists_ar1Corr_eq_defaultRegularization {p : ℕ} (hp : 2 ≤ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (1 - ρ ^ 2) / ρ = ((p : ℝ) - 1) / p := by
  let f : ℝ → ℝ := fun ρ ↦ (p : ℝ) * ρ ^ 2 + ((p : ℝ) - 1) * ρ - p
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 < 0 := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [f]; linarith
  have hf1 : 0 < f 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    simp [f]; linarith
  have hivt := intermediate_value_Ioo (a := (0 : ℝ)) (b := 1) (by norm_num) hf_cont.continuousOn
  obtain ⟨ρ, hρ, hfρ⟩ := hivt ⟨hf0, hf1⟩
  refine ⟨ρ, hρ.1, hρ.2, ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : (p : ℝ) * ρ ^ 2 + ((p : ℝ) - 1) * ρ - p = 0 := hfρ
  field_simp [hρ.1.ne', hp0]
  linarith

end

end Papers.arxiv_2610_40070
