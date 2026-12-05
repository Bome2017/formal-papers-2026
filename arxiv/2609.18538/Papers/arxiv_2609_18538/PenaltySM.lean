module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_18538.Attainability

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Matrix-Free Penalty--Split--Merge Framework

Formalization of Section 4 (`sec:penalty_sm`) of Meiling Wang and Yong Xia's *The Projected
Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues* (`arXiv:2609.18538`).

## Main declarations

- **Deflated penalty formulation and spectral scaling (`subsec:sm_inner`)**:
  `Papers.arxiv_2609_18538.ker_stackedDeflation_eq`,
  `Papers.arxiv_2609_18538.stackedDeflation_transpose_mul_self`,
  `Papers.arxiv_2609_18538.stackedDeflation_hasFullRowRank`,
  `Papers.arxiv_2609_18538.phiPath_antitone`,
  `Papers.arxiv_2609_18538.deflated_penalty_characterization`,
  `Papers.arxiv_2609_18538.deflatedPenaltyMatrix_mulVec`,
  `Papers.arxiv_2609_18538.scaledOperator_spectrum_bounds`,
  `Papers.arxiv_2609_18538.innerResidual_scaledOperator_eq`.
- **Hellmann--Feynman sensitivity and penalty prediction (`subsec:hf_prediction`)**:
  `Papers.arxiv_2609_18538.phiPath_eq_sSup_rayleigh`,
  `Papers.arxiv_2609_18538.prop_hf_sensitivity`,
  `Papers.arxiv_2609_18538.hf_exact_branch_asymptotics`.
- **Projected certification (`subsec:projected_certification`)**:
  `Papers.arxiv_2609_18538.deflatedProjector_isSymm`,
  `Papers.arxiv_2609_18538.deflatedProjector_idempotent`,
  `Papers.arxiv_2609_18538.deflatedProjector_range_eq`,
  `Papers.arxiv_2609_18538.projected_unit_feasible`.
- **Penalty--Split--Merge outer loop certificates (`subsec:psm_algorithm`)**:
  `Papers.arxiv_2609_18538.psmStep_certified_spec`,
  `Papers.arxiv_2609_18538.psmRun_certified_spec`.

## Source correspondence

- `main5.tex`, Section 4 (`sec:penalty_sm`, Subsections 4.1--4.4:
  `eq:penalty_characterization_sm`, `eq:shift_scale`, `eq:inner_residual`,
  `prop:hf_sensitivity`, `eq:projector`, `eq:projected_residuals`, `eq:outer_stop`,
  `alg:penalty_sm`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_18538

/-! ### Private Linear-Algebraic Helpers -/

section Helpers

private lemma mulVec_dotProduct_mulVec_sm {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
    (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by
  calc
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z))
        = (M *ᵥ (C *ᵥ z)) ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    _ = ((M *ᵥ (C *ᵥ z)) ᵥ* B) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]

private lemma mulVec_dotProduct_mulVec_one_sm {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ) (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (C *ᵥ z) = y ⬝ᵥ ((Bᵀ * C) *ᵥ z) := by
  simpa only [Matrix.mul_one, one_mulVec] using mulVec_dotProduct_mulVec_sm B 1 C y z

private lemma isSymm_smul_sm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (c : ℝ) :
    (c • M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]

private lemma posSemidef_transpose_mul_self_sm {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix ι κ ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma posSemidef_of_isSymm_of_dotProduct_nonneg {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (hquad : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun x ↦ ?_⟩
    have hx0 : x = 0 := by ext i; exact Fin.elim0 i
    simp [hx0]
  · have : NeZero d := ⟨hd⟩
    rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hM]
    obtain ⟨v, _, hveq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue M
    rw [← hveq]
    exact hquad v

private noncomputable def reindexStacked {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin (m + s)) (Fin n) ℝ :=
  (stackedDeflation A X).submatrix finSumFinEquiv.symm id

private lemma reindexStacked_transpose_mul_self {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    (reindexStacked A X)ᵀ * reindexStacked A X =
      (stackedDeflation A X)ᵀ * stackedDeflation A X := by
  ext i j
  simp only [reindexStacked, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq]
  exact Equiv.sum_comp finSumFinEquiv.symm
    (fun r ↦ stackedDeflation A X r i * stackedDeflation A X r j)

private lemma ker_reindexStacked_eq {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    LinearMap.ker (reindexStacked A X).mulVecLin =
      LinearMap.ker (stackedDeflation A X).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, reindexStacked]
  constructor
  · intro hx
    ext r
    have hr := congrFun hx (finSumFinEquiv r)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hr
  · intro hx
    ext k
    have hk := congrFun hx (finSumFinEquiv.symm k)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hk

private lemma hasFullRowRank_reindexStacked_iff {m n s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    (reindexStacked A X).HasFullRowRank ↔ (stackedDeflation A X).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective,
    Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  constructor
  · intro hinj v₁ v₂ hv
    have hv' : (reindexStacked A X)ᵀ *ᵥ (v₁ ∘ finSumFinEquiv.symm) =
        (reindexStacked A X)ᵀ *ᵥ (v₂ ∘ finSumFinEquiv.symm) := by
      ext i
      have h1 := Equiv.sum_comp finSumFinEquiv.symm
        (fun r ↦ (stackedDeflation A X)ᵀ i r * v₁ r)
      have h2 := Equiv.sum_comp finSumFinEquiv.symm
        (fun r ↦ (stackedDeflation A X)ᵀ i r * v₂ r)
      have hvi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, reindexStacked, Matrix.transpose_apply,
        Matrix.submatrix_apply, Function.comp_apply, id_eq] at h1 h2 hvi ⊢
      rw [h1, h2, hvi]
    have hcomp := hinj hv'
    ext r
    simpa using congrFun hcomp (finSumFinEquiv r)
  · intro hinj w₁ w₂ hw
    have hw' : (stackedDeflation A X)ᵀ *ᵥ (w₁ ∘ finSumFinEquiv) =
        (stackedDeflation A X)ᵀ *ᵥ (w₂ ∘ finSumFinEquiv) := by
      ext i
      have h1 := Equiv.sum_comp finSumFinEquiv
        (fun k ↦ (reindexStacked A X)ᵀ i k * w₁ k)
      have h2 := Equiv.sum_comp finSumFinEquiv
        (fun k ↦ (reindexStacked A X)ᵀ i k * w₂ k)
      have hwi := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, reindexStacked, Matrix.transpose_apply,
        Matrix.submatrix_apply, Function.comp_apply, id_eq,
        finSumFinEquiv.symm_apply_apply] at h1 h2 hwi ⊢
      rw [h1, h2, hwi]
    have hcomp := hinj hw'
    ext k
    simpa using congrFun hcomp (finSumFinEquiv.symm k)

end Helpers

/-! ### 1. Deflated Penalty Formulation and Split--Merge Inner Operator (`subsec:sm_inner`) -/

section SubsecSMInner

variable {m n s : ℕ}

/-- Kernel identification `ker Â_X = 𝒮_X = ker A ∩ ker Xᵀ` (`subsec:sm_inner`). -/
theorem ker_stackedDeflation_eq
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    LinearMap.ker (stackedDeflation A X).mulVecLin = deflationSubspace A X := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, mem_deflationSubspace_iff, stackedDeflation_def]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · ext i
      simpa [Matrix.mulVec, dotProduct] using congrFun hx (Sum.inl i)
    · ext j
      simpa [Matrix.mulVec, dotProduct] using congrFun hx (Sum.inr j)
  · rintro ⟨hAx, hXx⟩
    ext r
    rcases r with i | j
    · simpa [Matrix.mulVec, dotProduct] using congrFun hAx i
    · simpa [Matrix.mulVec, dotProduct] using congrFun hXx j

/-- Gram identity `Â_Xᵀ Â_X = Aᵀ A + X Xᵀ` (`subsec:sm_inner`). -/
theorem stackedDeflation_transpose_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    (stackedDeflation A X)ᵀ * stackedDeflation A X = Aᵀ * A + X * Xᵀ := by
  rw [stackedDeflation_def, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_transpose]

/-- Full row rank of `Â_X` and dimension `dim 𝒮_X = n - (m + s)` when `A` has full row rank,
`X` has orthonormal columns, and `A * X = 0` (`subsec:sm_inner`). -/
theorem stackedDeflation_hasFullRowRank
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (hAX : A * X = 0) :
    (stackedDeflation A X).HasFullRowRank ∧
      Module.finrank ℝ (deflationSubspace A X) = n - (m + s) := by
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp hX
  have hXtAt : Xᵀ * Aᵀ = 0 := by
    rw [← Matrix.transpose_mul, hAX, Matrix.transpose_zero]
  have hfull : (stackedDeflation A X).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
    intro v₁ v₂ hv
    have hsub : (stackedDeflation A X)ᵀ *ᵥ (v₁ - v₂) = 0 := by
      rw [mulVec_sub, hv, sub_self]
    let y : Fin m → ℝ := fun i ↦ (v₁ - v₂) (Sum.inl i)
    let z : Fin s → ℝ := fun j ↦ (v₁ - v₂) (Sum.inr j)
    have hdecomp : (stackedDeflation A X)ᵀ *ᵥ (v₁ - v₂) = Aᵀ *ᵥ y + X *ᵥ z := by
      ext k
      simp [stackedDeflation_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y, z]
    rw [hdecomp] at hsub
    have hz : z = 0 := by
      have h0 : Xᵀ *ᵥ (Aᵀ *ᵥ y + X *ᵥ z) = 0 := by rw [hsub, mulVec_zero]
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hXtAt, hXtX, zero_mulVec, one_mulVec,
        zero_add] at h0
      exact h0
    have hy : y = 0 := by
      rw [hz, mulVec_zero, add_zero] at hsub
      have hinjA := Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hA
      exact hinjA (hsub.trans (mulVec_zero Aᵀ).symm)
    have hdiff0 : v₁ - v₂ = 0 := by
      ext r
      rcases r with i | j
      · exact congrFun hy i
      · exact congrFun hz j
    exact sub_eq_zero.mp hdiff0
  have hfin : Module.finrank ℝ (deflationSubspace A X) = n - (m + s) := by
    have hrank := (stackedDeflation A X).mulVecLin.finrank_range_add_finrank_ker
    have htop : LinearMap.range (stackedDeflation A X).mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, ← Matrix.hasFullRowRank_def]
      exact hfull
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ker_stackedDeflation_eq] at hrank
    omega
  exact ⟨hfull, hfin⟩

/-- The deflated dominant-eigenvalue path `φ_X(ρ) = λ_max(M_ρ^(X))` is nonincreasing on `ℝ`
(`subsec:sm_inner`, `subsec:hf_prediction`). -/
theorem phiPath_antitone
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) :
    Antitone (phiPath H A X) := by
  intro ρ₁ ρ₂ hρ
  have heq : ∀ ρ : ℝ,
      phiPath H A X ρ = -penaltyPath (-H) (reindexStacked A X) ρ := fun ρ ↦ by
    rw [phiPath_def, deflatedPenaltyMatrix_def, maxEigenvalue_def, penaltyPath_def,
      reindexStacked_transpose_mul_self, stackedDeflation_transpose_mul_self]
    congr 2
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [heq ρ₁, heq ρ₂]
  exact neg_le_neg (penaltyPath_monotone (-H) (reindexStacked A X) hρ)

/-- **Deflated Penalty Characterization (`eq:penalty_characterization_sm`)**:
when `H` is symmetric, `A` has full row rank, `X` has orthonormal columns with `A X = 0`, and
`m + s < n`, the constrained Rayleigh maximum over unit vectors in `𝒮_X = ker A ∩ ker Xᵀ` equals
`inf_{ρ ≥ 0} φ_X(ρ) = inf_{ρ ∈ ℝ} φ_X(ρ)`. -/
theorem deflated_penalty_characterization
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (hAX : A * X = 0)
    (hms : m + s < n) :
    IsGreatest ((fun u : Fin n → ℝ ↦ u ⬝ᵥ (H *ᵥ u)) ''
        {u : Fin n → ℝ | u ∈ deflationSubspace A X ∧ euclidNorm u = 1})
      (sInf ((phiPath H A X) '' Set.Ici 0)) ∧
    sInf ((phiPath H A X) '' Set.Ici 0) = sInf (Set.range (phiPath H A X)) := by
  let Ahat := reindexStacked A X
  obtain ⟨hfull, hfin_sub⟩ := stackedDeflation_hasFullRowRank hA hX hAX
  have hAhat : Ahat.HasFullRowRank := (hasFullRowRank_reindexStacked_iff A X).mpr hfull
  have hker_eq : LinearMap.ker Ahat.mulVecLin = deflationSubspace A X :=
    (ker_reindexStacked_eq A X).trans (ker_stackedDeflation_eq A X)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker Ahat.mulVecLin) = n - (m + s) := by
    rw [hker_eq]
    exact hfin_sub
  obtain ⟨Z, hZ⟩ := exists_isOrthoBasis_of_submodule hfin_ker
  have hpart5 := lem_orthogonal_interlacing_part5 hms hH.neg hZ
  have hmax_dual := cor_max_dual hH hAhat hms hZ
  have hmono_cons := rem_monotonicity_consequences hH.neg hAhat hms hZ
  have hphi_eq : phiPath H A X = fun ρ : ℝ ↦ -penaltyPath (-H) Ahat ρ := funext fun ρ ↦ by
    rw [phiPath_def, deflatedPenaltyMatrix_def, maxEigenvalue_def, penaltyPath_def,
      reindexStacked_transpose_mul_self, stackedDeflation_transpose_mul_self]
    congr 2
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hmax_eq : maxPenaltyPath H Ahat = phiPath H A X := funext fun ρ ↦ by
    rw [maxPenaltyPath_eq_neg_penaltyPath, hphi_eq]
  have hrange_eq : sInf ((phiPath H A X) '' Set.Ici 0) = sInf (Set.range (phiPath H A X)) := by
    have himg1 : (phiPath H A X) '' Set.Ici 0 =
        Neg.neg '' ((penaltyPath (-H) Ahat) '' Set.Ici 0) := by
      ext r
      simp only [Set.mem_image, hphi_eq]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact ⟨penaltyPath (-H) Ahat ρ, ⟨ρ, hρ, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨ρ, hρ, rfl⟩, rfl⟩
        exact ⟨ρ, hρ, rfl⟩
    have himg2 : Set.range (phiPath H A X) =
        Neg.neg '' Set.range (penaltyPath (-H) Ahat) := by
      ext r
      simp only [Set.mem_range, Set.mem_image, hphi_eq]
      constructor
      · rintro ⟨ρ, rfl⟩
        exact ⟨penaltyPath (-H) Ahat ρ, ⟨ρ, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨ρ, rfl⟩, rfl⟩
        exact ⟨ρ, rfl⟩
    rw [himg1, himg2, Set.image_neg_eq_neg, Set.image_neg_eq_neg, Real.sInf_neg, Real.sInf_neg,
      hmono_cons.1]
  have hval_eq : sInf ((phiPath H A X) '' Set.Ici 0) = maxEigenvalue (Zᵀ * H * Z) := by
    rw [hrange_eq, hmax_dual, hmax_eq]
  refine ⟨?_, hrange_eq⟩
  rw [hval_eq]
  have hZt : Zᵀ * (-H) * Z = -(Zᵀ * H * Z) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hZt, minEigenvalue_neg] at hpart5
  obtain ⟨⟨u₀, ⟨hu₀_ker, hu₀_norm⟩, hu₀_eq⟩, hle⟩ := hpart5
  have hu₀_sub : u₀ ∈ deflationSubspace A X := by
    rwa [← hker_eq, LinearMap.mem_ker, mulVecLin_apply]
  have hu₀_H : u₀ ⬝ᵥ (H *ᵥ u₀) = maxEigenvalue (Zᵀ * H * Z) := by
    dsimp only at hu₀_eq
    rw [neg_mulVec, dotProduct_neg] at hu₀_eq
    linarith
  refine ⟨⟨u₀, ⟨hu₀_sub, hu₀_norm⟩, hu₀_H⟩, ?_⟩
  rintro _ ⟨u, ⟨hu_sub, hu_norm⟩, rfl⟩
  have hu_ker : Ahat *ᵥ u = 0 := by
    have hmem : u ∈ LinearMap.ker Ahat.mulVecLin := hker_eq.symm ▸ hu_sub
    exact hmem
  have h1 := hle ⟨u, ⟨hu_ker, hu_norm⟩, rfl⟩
  dsimp only at h1
  rw [neg_mulVec, dotProduct_neg] at h1
  linarith

/-- Matrix-free action `M_ρ^(X) v = H v - ρ Aᵀ (A v) - ρ X (Xᵀ v)` (`subsec:sm_inner`). -/
theorem deflatedPenaltyMatrix_mulVec
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) (v : Fin n → ℝ) :
    (deflatedPenaltyMatrix H A X ρ) *ᵥ v =
      H *ᵥ v - ρ • (Aᵀ *ᵥ (A *ᵥ v)) - ρ • (X *ᵥ (Xᵀ *ᵥ v)) := by
  rw [deflatedPenaltyMatrix_def, sub_mulVec, smul_mulVec, add_mulVec, mulVec_mulVec, mulVec_mulVec,
    smul_add, sub_add_eq_sub_sub]

/-- **Shift-Scale Spectral Containment (`eq:shift_scale`)**:
for `ρ ≥ 0`, `Aᵀ A + X Xᵀ ⪯ ν_X I_n` and the shifted/scaled operator `𝒦_ρ^(X)` satisfies
`0 ⪯ 𝒦_ρ^(X) ⪯ I_n`, placing all of its eigenvalues in `[0, 1]`. -/
theorem scaledOperator_spectrum_bounds
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (_hAX : A * X = 0)
    {lamMinLB lamMaxUB nuBarA ρ : ℝ}
    (hlamMin : lamMinLB ≤ Matrix.minEigenvalue H)
    (hlamMax : maxEigenvalue H ≤ lamMaxUB)
    (hnuA : Matrix.spectralNorm A ^ 2 ≤ nuBarA)
    (hρ : 0 ≤ ρ) :
    ((nuBound s nuBarA) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Aᵀ * A + X * Xᵀ)).PosSemidef ∧
    (scaledOperator H A X (nuBound s nuBarA) lamMinLB lamMaxUB ρ).PosSemidef ∧
    ((1 : Matrix (Fin n) (Fin n) ℝ) -
      scaledOperator H A X (nuBound s nuBarA) lamMinLB lamMaxUB ρ).PosSemidef := by
  let νX := nuBound s nuBarA
  let η := shiftParam νX lamMinLB ρ
  let σ := scaleParam νX lamMinLB lamMaxUB ρ
  let G := Aᵀ * A + X * Xᵀ
  have hAtA_symm : (Aᵀ * A).IsSymm := (posSemidef_transpose_mul_self_sm A).isHermitian.isSymm
  have hXXt_symm : (X * Xᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_symm : G.IsSymm := hAtA_symm.add hXXt_symm
  have hG_psd : G.PosSemidef := by
    rw [show G = Aᵀ * A + X * Xᵀ from rfl, ← stackedDeflation_transpose_mul_self A X]
    exact posSemidef_transpose_mul_self_sm (stackedDeflation A X)
  have hquadA : ∀ x : Fin n → ℝ, x ⬝ᵥ ((Aᵀ * A) *ᵥ x) ≤ nuBarA * (x ⬝ᵥ x) := by
    intro x
    have hnormA : euclidNorm (A *ᵥ x) ≤ Matrix.spectralNorm A * euclidNorm x := by
      have heq : (WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℝ (Fin m)) =
          A.toEuclideanLin (WithLp.toLp 2 x) := by
        ext i
        simp
      rw [euclidNorm_def, euclidNorm_def, heq]
      exact Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)
    have hsq : euclidNorm (A *ᵥ x) ^ 2 ≤ (Matrix.spectralNorm A * euclidNorm x) ^ 2 :=
      pow_le_pow_left₀ (euclidNorm_nonneg _) hnormA 2
    rw [euclidNorm_sq, mul_pow, euclidNorm_sq] at hsq
    have hdotA : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
      (mulVec_dotProduct_mulVec_one_sm A A x x).symm
    rw [hdotA]
    exact hsq.trans
      (mul_le_mul_of_nonneg_right hnuA (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hnu_psd : (νX • (1 : Matrix (Fin n) (Fin n) ℝ) - G).PosSemidef := by
    refine posSemidef_of_isSymm_of_dotProduct_nonneg
      ((isSymm_smul_sm Matrix.isSymm_one νX).sub hG_symm) fun x ↦ ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases hs : s = 0
    · have hXXt0 : X * Xᵀ = 0 := by
        subst hs
        ext i j
        simp [Matrix.mul_apply]
      have hνX_eq : νX = nuBarA := by simp [νX, nuBound_def, hs]
      have hGx : x ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
        simp [G, hXXt0]
      rw [hνX_eq, hGx]
      linarith [hquadA x]
    · have hνX_eq : νX = nuBarA + 1 := by simp [νX, nuBound_def, hs]
      have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp hX
      have hproj_nn : 0 ≤ (x - X *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (x - X *ᵥ (Xᵀ *ᵥ x)) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hcross : (X *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ x = (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
      have hself : (X *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ x)) = (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := by
        rw [mulVec_dotProduct_mulVec_one_sm X X (Xᵀ *ᵥ x) (Xᵀ *ᵥ x), hXtX, one_mulVec]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hself,
        dotProduct_comm x] at hproj_nn
      have hquadX : x ⬝ᵥ ((X * Xᵀ) *ᵥ x) ≤ x ⬝ᵥ x := by
        rw [← mulVec_mulVec]
        linarith
      have hGx : x ⬝ᵥ (G *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) + x ⬝ᵥ ((X * Xᵀ) *ᵥ x) := by
        simp [G, add_mulVec, dotProduct_add]
      rw [hνX_eq, hGx]
      linarith [hquadA x, hquadX]
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (one_le_scaleParam νX lamMinLB lamMaxUB ρ)
  have hK_symm : (scaledOperator H A X νX lamMinLB lamMaxUB ρ).IsSymm := by
    rw [scaledOperator_def]
    refine isSymm_smul_sm ?_ σ⁻¹
    exact (hH.sub (isSymm_smul_sm hG_symm ρ)).add (isSymm_smul_sm Matrix.isSymm_one η)
  have hK_psd : (scaledOperator H A X νX lamMinLB lamMaxUB ρ).PosSemidef := by
    refine posSemidef_of_isSymm_of_dotProduct_nonneg hK_symm fun x ↦ ?_
    rw [scaledOperator_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr hσ_pos.le) ?_
    rw [deflatedPenaltyMatrix_def, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hH_lb : lamMinLB * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
      have h1 := Matrix.minEigenvalue_mul_dotProduct_le H x
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith
    have hG_ub : x ⬝ᵥ (G *ᵥ x) ≤ νX * (x ⬝ᵥ x) := by
      have h1 := hnu_psd.dotProduct_mulVec_nonneg x
      simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] using h1
    have hη_ge : ρ * νX - lamMinLB ≤ η := le_max_left _ _
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith
  have hIK_psd : ((1 : Matrix (Fin n) (Fin n) ℝ) -
      scaledOperator H A X νX lamMinLB lamMaxUB ρ).PosSemidef := by
    refine posSemidef_of_isSymm_of_dotProduct_nonneg (Matrix.isSymm_one.sub hK_symm) fun x ↦ ?_
    rw [sub_mulVec, one_mulVec, scaledOperator_def, smul_mulVec, deflatedPenaltyMatrix_def,
      add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hH_ub : x ⬝ᵥ (H *ᵥ x) ≤ lamMaxUB * (x ⬝ᵥ x) := by
      have h1 := dotProduct_le_maxEigenvalue_mul H x
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith
    have hG_nn : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by
      simpa only [star_trivial] using hG_psd.dotProduct_mulVec_nonneg x
    have hσ_ge : lamMaxUB + η ≤ σ := le_max_right _ _
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnum : 0 ≤ σ * (x ⬝ᵥ x) - (x ⬝ᵥ (H *ᵥ x) - ρ * (x ⬝ᵥ (G *ᵥ x)) + η * (x ⬝ᵥ x)) := by
      nlinarith
    have hdiv : σ⁻¹ * (x ⬝ᵥ (H *ᵥ x) - ρ * (x ⬝ᵥ (G *ᵥ x)) + η * (x ⬝ᵥ x)) ≤ x ⬝ᵥ x := by
      rw [inv_mul_le_iff₀ hσ_pos]
      linarith
    linarith
  exact ⟨hnu_psd, hK_psd, hIK_psd⟩

/-- **Inner Residual Equivalence (`eq:inner_residual`)**:
for any unit vector `u` (`u ⬝ᵥ u = 1`), the unshifted Rayleigh quotient `θ^pen = σ_ρ μ - η_ρ`
equals `uᵀ M_ρ^(X) u` and `r_M = ‖M_ρ^(X) u - θ^pen u‖ / max{1, |θ^pen|}` equals
`σ_ρ ‖𝒦_ρ^(X) u - μ u‖ / max{1, |θ^pen|}`. -/
theorem innerResidual_scaledOperator_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (nuBarA lamMinLB lamMaxUB ρ : ℝ)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    let νX := nuBound s nuBarA
    let η := shiftParam νX lamMinLB ρ
    let σ := scaleParam νX lamMinLB lamMaxUB ρ
    let μ := u ⬝ᵥ (scaledOperator H A X νX lamMinLB lamMaxUB ρ *ᵥ u)
    let θPen := σ * μ - η
    θPen = u ⬝ᵥ (deflatedPenaltyMatrix H A X ρ *ᵥ u) ∧
      innerResidual (deflatedPenaltyMatrix H A X ρ) u θPen =
        σ * euclidNorm (scaledOperator H A X νX lamMinLB lamMaxUB ρ *ᵥ u - μ • u) /
          max 1 |θPen| := by
  intro νX η σ μ θPen
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (one_le_scaleParam νX lamMinLB lamMaxUB ρ)
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hμ : μ = σ⁻¹ * (u ⬝ᵥ (deflatedPenaltyMatrix H A X ρ *ᵥ u) + η) := by
    simp only [μ, σ, η, scaledOperator_def, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul, hu, mul_one]
  have hθ : θPen = u ⬝ᵥ (deflatedPenaltyMatrix H A X ρ *ᵥ u) := by
    dsimp only [θPen]
    rw [hμ, ← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul, add_sub_cancel_right]
  have hvec : deflatedPenaltyMatrix H A X ρ *ᵥ u - θPen • u =
      σ • (scaledOperator H A X νX lamMinLB lamMaxUB ρ *ᵥ u - μ • u) := by
    ext i
    simp only [scaledOperator_def, θPen, Pi.sub_apply, Pi.smul_apply, smul_mulVec, add_mulVec,
      one_mulVec, Pi.add_apply, smul_eq_mul]
    calc
      (deflatedPenaltyMatrix H A X ρ *ᵥ u) i - (σ * μ - η) * u i
          = (σ * σ⁻¹) * ((deflatedPenaltyMatrix H A X ρ *ᵥ u) i + η * u i) - (σ * μ) * u i := by
              rw [mul_inv_cancel₀ hσ_ne, one_mul]
              ring
      _ = σ * (σ⁻¹ * ((deflatedPenaltyMatrix H A X ρ *ᵥ u) i + η * u i) - μ * u i) := by ring
  refine ⟨hθ, ?_⟩
  rw [innerResidual_def, hvec, euclidNorm_smul, abs_of_pos hσ_pos]

end SubsecSMInner

/-! ### 2. Hellmann--Feynman Sensitivity and Penalty Prediction (`subsec:hf_prediction`) -/

section SubsecHFPrediction

variable {m n s : ℕ}

private lemma deflatedPenaltyMatrix_quad_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (deflatedPenaltyMatrix H A X ρ *ᵥ u) =
      u ⬝ᵥ (H *ᵥ u) - ρ * constraintViolation A X u := by
  rw [deflatedPenaltyMatrix_def, sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_add, smul_eq_mul, constraintViolation_def, euclidNorm_sq,
    euclidNorm_sq]
  have hA : u ⬝ᵥ ((Aᵀ * A) *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) :=
    (mulVec_dotProduct_mulVec_one_sm A A u u).symm
  have hX : u ⬝ᵥ ((X * Xᵀ) *ᵥ u) = (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) := by
    calc u ⬝ᵥ ((X * Xᵀ) *ᵥ u)
        = u ⬝ᵥ ((Xᵀᵀ * Xᵀ) *ᵥ u) := by rw [Matrix.transpose_transpose]
      _ = (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) := (mulVec_dotProduct_mulVec_one_sm Xᵀ Xᵀ u u).symm
  rw [hA, hX]

/-- Variational Rayleigh characterization `φ_X(ρ) = sup_{‖u‖=1} (uᵀ H u - ρ 𝒱_X(u))`
(`subsec:hf_prediction`). -/
theorem phiPath_eq_sSup_rayleigh [NeZero n]
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (ρ : ℝ) :
    phiPath H A X ρ =
      sSup (Set.range fun u : {u : Fin n → ℝ // u ⬝ᵥ u = 1} ↦
        u.1 ⬝ᵥ (H *ᵥ u.1) - ρ * constraintViolation A X u.1) := by
  rw [phiPath_def, maxEigenvalue_eq_sSup]
  congr 1
  ext r
  simp only [Set.mem_range, deflatedPenaltyMatrix_quad_eq]

private lemma simple_top_eigenvector_spectral_gap {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (hsimp : IsSimpleEigenvalue M (maxEigenvalue M))
    {u : Fin d → ℝ} (hu_norm : euclidNorm u = 1)
    (hu_eig : M *ᵥ u = maxEigenvalue M • u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 →
      v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalue M - δ * ((v - (u ⬝ᵥ v) • u) ⬝ᵥ (v - (u ⬝ᵥ v) • u)) := by
  have hu_dot : u ⬝ᵥ u = 1 := euclidNorm_eq_one_iff_dotProduct.mp hu_norm
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_dot
  have hd_ne : d ≠ 0 := by
    rintro rfl
    simp at hu_dot
  have : NeZero d := ⟨hd_ne⟩
  let φ₀ := maxEigenvalue M
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hev_le : ∀ i : Fin d, ev i ≤ φ₀ := fun i ↦ by
    have hbi : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      rw [← euclidNorm_sq, euclidNorm_def]
      exact sq_eq_one_iff.mpr (Or.inl (b.orthonormal.1 i))
    have hle := dotProduct_le_maxEigenvalue M hbi
    rw [hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hbi, mul_one] at hle
    exact hle
  have hex_top : ∃ i₀ : Fin d, ev i₀ = φ₀ := by
    by_contra hnot
    push Not at hnot
    have hcoeff_zero : ∀ i : Fin d, b.repr (WithLp.toLp 2 u) i = 0 := by
      intro i
      have hdot1 : (b i).ofLp ⬝ᵥ (M *ᵥ u) = φ₀ * ((b i).ofLp ⬝ᵥ u) := by
        rw [hu_eig, dotProduct_smul, smul_eq_mul]
      have hdot2 : (b i).ofLp ⬝ᵥ (M *ᵥ u) = ev i * ((b i).ofLp ⬝ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq,
          hHerm.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
      have hprod : (φ₀ - ev i) * ((b i).ofLp ⬝ᵥ u) = 0 := by linarith
      have hdot0 : (b i).ofLp ⬝ᵥ u = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm (hnot i)))
      rw [b.repr_apply_apply, PiLp.inner_apply]
      rw [dotProduct_comm] at hdot0
      simpa [dotProduct, RCLike.inner_apply, conj_trivial] using hdot0
    have hrepr0 : b.repr (WithLp.toLp 2 u) = 0 := by
      ext i
      exact hcoeff_zero i
    have huLp0 : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) = 0 :=
      b.repr.injective (hrepr0.trans (map_zero b.repr).symm)
    have hu0 : u = 0 := congrArg WithLp.ofLp huLp0
    simp [hu0] at hu_dot
  obtain ⟨i₀, hi₀⟩ := hex_top
  have hev_unique : ∀ i : Fin d, i ≠ i₀ → ev i < φ₀ := by
    intro i hne
    refine lt_of_le_of_ne (hev_le i) fun heq ↦ ?_
    have hmem_i : (b i).ofLp ∈ eigenspace M φ₀ :=
      mem_eigenspace_iff.mpr (heq ▸ hHerm.mulVec_eigenvectorBasis i)
    have hmem_i₀ : (b i₀).ofLp ∈ eigenspace M φ₀ :=
      mem_eigenspace_iff.mpr (hi₀ ▸ hHerm.mulVec_eigenvectorBasis i₀)
    let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
      (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
    let vecs : Fin 2 → eigenspace M φ₀ :=
      ![⟨(b i).ofLp, hmem_i⟩, ⟨(b i₀).ofLp, hmem_i₀⟩]
    have hli : LinearIndependent ℝ vecs := by
      have hli0 : LinearIndependent ℝ ![b i, b i₀] := by
        have hcomp := b.orthonormal.linearIndependent.comp (![i, i₀]) (fun a c hac ↦ by
          fin_cases a <;> fin_cases c <;>
            first | rfl | exact absurd hac hne | exact absurd hac.symm hne)
        convert hcomp using 1
        ext idx
        fin_cases idx <;> rfl
      have hli1 : LinearIndependent ℝ (e ∘ ![b i, b i₀]) :=
        hli0.map' e.toLinearMap e.ker
      refine LinearIndependent.of_comp (eigenspace M φ₀).subtype ?_
      convert hli1 using 1
      ext idx
      fin_cases idx <;> rfl
    have hle2 : 2 ≤ Module.finrank ℝ (eigenspace M φ₀) := by
      simpa [vecs] using hli.fintype_card_le_finrank
    have h1 := isSimpleEigenvalue_iff.mp hsimp
    linarith
  have hspan_u : eigenspace M φ₀ = Submodule.span ℝ {u} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_eigenspace_iff.mpr hu_eig
    · rw [finrank_span_singleton hu_ne, isSimpleEigenvalue_iff.mp hsimp]
  have hbi₀_orth : ∀ w : Fin d → ℝ, u ⬝ᵥ w = 0 → (b i₀).ofLp ⬝ᵥ w = 0 := by
    intro w hw
    have hmem : (b i₀).ofLp ∈ Submodule.span ℝ {u} :=
      hspan_u ▸ mem_eigenspace_iff.mpr (hi₀ ▸ hHerm.mulVec_eigenvectorBasis i₀)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← hc, smul_dotProduct, smul_eq_mul, hw, mul_zero]
  let S_rest : Finset (Fin d) := Finset.univ.erase i₀
  let δ : ℝ := if h : S_rest.Nonempty then S_rest.inf' h (fun i ↦ φ₀ - ev i) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro i hi
      exact sub_pos.mpr (hev_unique i (Finset.mem_erase.mp hi).1)
    · exact zero_lt_one
  have hδ_le : ∀ i : Fin d, i ≠ i₀ → ev i ≤ φ₀ - δ := by
    intro i hne
    have hmem : i ∈ S_rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    have hne_set : S_rest.Nonempty := ⟨i, hmem⟩
    have hinf : δ ≤ φ₀ - ev i := by
      simp only [δ, hne_set, ↓reduceDIte]
      exact Finset.inf'_le _ hmem
    linarith
  refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
  let α : ℝ := u ⬝ᵥ v
  let w : Fin d → ℝ := v - α • u
  have huw : u ⬝ᵥ w = 0 := by
    simp only [w, α, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, sub_self]
  have hvw_norm : α ^ 2 + w ⬝ᵥ w = 1 := by
    have hv_eq : v = α • u + w := by simp [w]
    calc
      α ^ 2 + w ⬝ᵥ w = (α • u + w) ⬝ᵥ (α • u + w) := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hu_dot, huw, dotProduct_comm w u]
            ring
      _ = v ⬝ᵥ v := by rw [← hv_eq]
      _ = 1 := hv
  have hMu_w : (M *ᵥ u) ⬝ᵥ w = 0 := by
    rw [hu_eig, smul_dotProduct, smul_eq_mul, huw, mul_zero]
  have hw_Mu : w ⬝ᵥ (M *ᵥ u) = 0 := by
    rw [dotProduct_comm, hMu_w]
  have hw_bound : w ⬝ᵥ (M *ᵥ w) ≤ (φ₀ - δ) * (w ⬝ᵥ w) := by
    let wE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hrepr_i₀ : b.repr wE i₀ = 0 := by
      rw [b.repr_apply_apply, PiLp.inner_apply]
      have h0 := hbi₀_orth w huw
      rw [dotProduct_comm] at h0
      simpa [dotProduct, RCLike.inner_apply, conj_trivial] using h0
    have hw_sum : w ⬝ᵥ w = ∑ i ∈ S_rest, (b.repr wE i) ^ 2 := by
      have h1 : w ⬝ᵥ w = ‖wE‖ ^ 2 := by rw [← euclidNorm_sq, euclidNorm_def]
      rw [h1, ← b.repr.norm_map wE, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hrepr_i₀, sq, mul_zero,
        zero_add]
    have hwMw_sum : w ⬝ᵥ (M *ᵥ w) = ∑ i ∈ S_rest, ev i * (b.repr wE i) ^ 2 := by
      have hwE_decomp : wE = ∑ i : Fin d, b.repr wE i • b i := (b.sum_repr wE).symm
      have hMw_eq : M *ᵥ w = ∑ i : Fin d, (ev i * b.repr wE i) • (b i).ofLp := by
        have hw_ofLp : w = ∑ i : Fin d, b.repr wE i • (b i).ofLp := by
          simpa using congrArg WithLp.ofLp hwE_decomp
        conv_lhs => rw [hw_ofLp]
        rw [mulVec_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mulVec_smul, hHerm.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
      have hinner : w ⬝ᵥ (M *ᵥ w) = ⟪wE, ∑ i : Fin d, (ev i * b.repr wE i) • b i⟫_ℝ := by
        rw [hMw_eq]
        simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hinner, inner_sum]
      have hterm : ∀ i : Fin d,
          ⟪wE, (ev i * b.repr wE i) • b i⟫_ℝ = ev i * (b.repr wE i) ^ 2 := fun i ↦ by
        rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply]
        ring
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hrepr_i₀, sq, mul_zero,
        mul_zero, zero_add]
    rw [hwMw_sum, hw_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_right (hδ_le i (Finset.mem_erase.mp hi).1) (sq_nonneg _)
  have hu_Mw : u ⬝ᵥ (M *ᵥ w) = 0 := by
    calc u ⬝ᵥ (M *ᵥ w)
        = (u ᵥ* M) ⬝ᵥ w := dotProduct_mulVec u M w
      _ = (Mᵀ *ᵥ u) ⬝ᵥ w := by rw [mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ w := by rw [hM.eq]
      _ = 0 := hMu_w
  have hv_expand : v ⬝ᵥ (M *ᵥ v) = α ^ 2 * φ₀ + w ⬝ᵥ (M *ᵥ w) := by
    have hv_eq : v = α • u + w := by simp [w]
    conv_lhs => rw [hv_eq]
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, hu_Mw, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w u, huw]
    dsimp only [φ₀]
    ring
  rw [hv_expand]
  calc α ^ 2 * φ₀ + w ⬝ᵥ (M *ᵥ w)
      ≤ α ^ 2 * φ₀ + (φ₀ - δ) * (w ⬝ᵥ w) := add_le_add_right hw_bound _
    _ = (α ^ 2 + w ⬝ᵥ w) * φ₀ - δ * (w ⬝ᵥ w) := by ring
    _ = φ₀ - δ * (w ⬝ᵥ w) := by rw [hvw_norm, one_mul]

/-- **Hellmann--Feynman Sensitivity Formula (`prop:hf_sensitivity`)**:
at any parameter `ρ` where `φ_X(ρ) = λ_max(M_ρ^(X))` is a simple eigenvalue with normalized
eigenvector `u`, `φ_X` is differentiable at `ρ` with derivative `-𝒱_X(u)`. -/
theorem prop_hf_sensitivity
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin s) ℝ} {ρ : ℝ}
    (hsimp : IsSimpleEigenvalue (deflatedPenaltyMatrix H A X ρ) (phiPath H A X ρ))
    {u : Fin n → ℝ} (hu_norm : euclidNorm u = 1)
    (hu_eig : deflatedPenaltyMatrix H A X ρ *ᵥ u = phiPath H A X ρ • u) :
    HasDerivAt (phiPath H A X) (-constraintViolation A X u) ρ ∧
      deriv (phiPath H A X) ρ = -constraintViolation A X u := by
  have hu_dot : u ⬝ᵥ u = 1 := euclidNorm_eq_one_iff_dotProduct.mp hu_norm
  have hn_ne : n ≠ 0 := by
    rintro rfl
    simp at hu_dot
  have : NeZero n := ⟨hn_ne⟩
  let M₀ := deflatedPenaltyMatrix H A X ρ
  let φ₀ := phiPath H A X ρ
  let G := Aᵀ * A + X * Xᵀ
  let B := constraintViolation A X
  have hG_symm : G.IsSymm :=
    (posSemidef_transpose_mul_self_sm A).isHermitian.isSymm.add
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])
  have hM₀_symm : M₀.IsSymm := hH.sub (isSymm_smul_sm hG_symm ρ)
  obtain ⟨δ, hδ_pos, hgap⟩ := simple_top_eigenvector_spectral_gap hM₀_symm hsimp hu_norm hu_eig
  have hB_quad : ∀ x : Fin n → ℝ, B x = x ⬝ᵥ (G *ᵥ x) := fun x ↦ by
    simp only [B, G, constraintViolation_def, euclidNorm_sq, add_mulVec, dotProduct_add]
    have hA : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) :=
      mulVec_dotProduct_mulVec_one_sm A A x x
    have hX : (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) = x ⬝ᵥ ((X * Xᵀ) *ᵥ x) := by
      calc (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x)
          = x ⬝ᵥ ((Xᵀᵀ * Xᵀ) *ᵥ x) := mulVec_dotProduct_mulVec_one_sm Xᵀ Xᵀ x x
        _ = x ⬝ᵥ ((X * Xᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose]
    rw [hA, hX]
  have hM_shift : ∀ (h : ℝ) (x : Fin n → ℝ),
      x ⬝ᵥ (deflatedPenaltyMatrix H A X (ρ + h) *ᵥ x) = x ⬝ᵥ (M₀ *ᵥ x) - h * B x := by
    intro h x
    rw [deflatedPenaltyMatrix_quad_eq, deflatedPenaltyMatrix_quad_eq]
    ring
  have hlow : ∀ h : ℝ, φ₀ - h * B u ≤ phiPath H A X (ρ + h) := by
    intro h
    have hle := dotProduct_le_maxEigenvalue (deflatedPenaltyMatrix H A X (ρ + h)) hu_dot
    rw [← phiPath_def, hM_shift, hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one] at hle
    exact hle
  let C_G : ℝ := Matrix.spectralNorm G
  have hC_G_nn : 0 ≤ C_G := Matrix.spectralNorm_nonneg G
  have hB_bound : ∀ x : Fin n → ℝ, x ⬝ᵥ x = 1 → |B x| ≤ C_G := by
    intro x hx
    rw [hB_quad]
    have hnn : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by
      rw [← hB_quad]
      exact constraintViolation_nonneg A X x
    rw [abs_of_nonneg hnn]
    have hle := dotProduct_le_maxEigenvalue G hx
    have hG_eq : G = (stackedDeflation A X)ᵀ * stackedDeflation A X :=
      (stackedDeflation_transpose_mul_self A X).symm
    have hpsd : G.PosSemidef := hG_eq ▸ posSemidef_transpose_mul_self_sm (stackedDeflation A X)
    have hnorm_eq : C_G = hpsd.isHermitian.maxEigenvalue := by
      rw [show C_G = Matrix.spectralNorm G from rfl, Matrix.spectralNorm_eq_l2OpNorm]
      exact hpsd.l2_opNorm_eq_maxEigenvalue
    rw [maxEigenvalue_eq_isHermitian_maxEigenvalue
      (Matrix.isHermitian_iff_isSymm.mpr hG_symm)] at hle
    convert hle using 1
  have hdiff_bound : ∀ h : ℝ, ∃ w : Fin n → ℝ,
      δ * (w ⬝ᵥ w) ≤ |h| * (2 * C_G) ∧
      phiPath H A X (ρ + h) - φ₀ + h * B u ≤
        |h| * ((w ⬝ᵥ w) * |B u| + 2 * euclidNorm (G *ᵥ u) * euclidNorm w + C_G * (w ⬝ᵥ w)) := by
    intro h
    obtain ⟨v, hv_dot, hv_max⟩ :=
      exists_unit_dotProduct_eq_maxEigenvalue (deflatedPenaltyMatrix H A X (ρ + h))
    rw [← phiPath_def] at hv_max
    let α : ℝ := u ⬝ᵥ v
    let w : Fin n → ℝ := v - α • u
    have huw : u ⬝ᵥ w = 0 := by
      simp only [w, α, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, sub_self]
    have hα_w : α ^ 2 + w ⬝ᵥ w = 1 := by
      have hv_eq : v = α • u + w := by simp [w]
      calc
        α ^ 2 + w ⬝ᵥ w = (α • u + w) ⬝ᵥ (α • u + w) := by
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, hu_dot, huw, dotProduct_comm w u]
              ring
        _ = v ⬝ᵥ v := by rw [← hv_eq]
        _ = 1 := hv_dot
    have hup : phiPath H A X (ρ + h) ≤ φ₀ - δ * (w ⬝ᵥ w) - h * B v := by
      have hgap' : v ⬝ᵥ (M₀ *ᵥ v) ≤ φ₀ - δ * (w ⬝ᵥ w) := hgap v hv_dot
      rw [← hv_max, hM_shift]
      linarith
    have hBu_Bv_abs : |B u - B v| ≤ 2 * C_G := by
      calc |B u - B v| ≤ |B u| + |B v| := abs_sub _ _
        _ ≤ C_G + C_G := add_le_add (hB_bound u hu_dot) (hB_bound v hv_dot)
        _ = 2 * C_G := by ring
    have hw_sq_le : δ * (w ⬝ᵥ w) ≤ |h| * (2 * C_G) := by
      have h1 : δ * (w ⬝ᵥ w) ≤ h * (B u - B v) := by linarith [hlow h, hup]
      have h2 : h * (B u - B v) ≤ |h| * |B u - B v| := by
        rw [← abs_mul]
        exact le_abs_self _
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hBu_Bv_abs (abs_nonneg h)))
    have hGv_expand : B v = α ^ 2 * B u + 2 * α * ((G *ᵥ u) ⬝ᵥ w) + B w := by
      have hv_eq : v = α • u + w := by simp [w]
      have hsym_cross : w ⬝ᵥ (G *ᵥ u) = (G *ᵥ u) ⬝ᵥ w := dotProduct_comm _ _
      have hsym_cross2 : u ⬝ᵥ (G *ᵥ w) = (G *ᵥ u) ⬝ᵥ w := by
        calc u ⬝ᵥ (G *ᵥ w)
            = (u ᵥ* G) ⬝ᵥ w := dotProduct_mulVec u G w
          _ = (Gᵀ *ᵥ u) ⬝ᵥ w := by rw [mulVec_transpose]
          _ = (G *ᵥ u) ⬝ᵥ w := by rw [hG_symm.eq]
      rw [hB_quad v]
      conv_lhs => rw [hv_eq]
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        hsym_cross, hsym_cross2, hB_quad u, hB_quad w]
      simp only [smul_eq_mul]
      ring
    have hα_abs_le : |α| ≤ 1 := by
      have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hα_sq : α ^ 2 ≤ 1 := by linarith
      exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hα_sq)
    have hcs : |(G *ᵥ u) ⬝ᵥ w| ≤ euclidNorm (G *ᵥ u) * euclidNorm w := by
      have hinner : |(G *ᵥ u) ⬝ᵥ w| =
          |⟪(WithLp.toLp 2 (G *ᵥ u) : EuclideanSpace ℝ (Fin n)),
            (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by
        simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner, euclidNorm_def, euclidNorm_def]
      exact abs_real_inner_le_norm _ _
    have hBw_le : |B w| ≤ C_G * (w ⬝ᵥ w) := by
      have hnn : 0 ≤ B w := constraintViolation_nonneg A X w
      rw [abs_of_nonneg hnn]
      by_cases hw0 : w = 0
      · simp [B, hw0, constraintViolation_def]
      · have hw_pos : 0 < w ⬝ᵥ w := by
          rw [← euclidNorm_sq]
          exact sq_pos_of_ne_zero (mt euclidNorm_eq_zero.mp hw0)
        let r := euclidNorm w
        have hr_pos : 0 < r := by
          rw [show r = euclidNorm w from rfl, euclidNorm_eq_sqrt_dotProduct]
          exact Real.sqrt_pos.mpr hw_pos
        let w₁ := r⁻¹ • w
        have hw₁_dot : w₁ ⬝ᵥ w₁ = 1 := by
          rw [← euclidNorm_sq, euclidNorm_smul, abs_of_pos (inv_pos.mpr hr_pos),
            inv_mul_cancel₀ hr_pos.ne', one_pow]
        have hBw₁ : B w = r ^ 2 * B w₁ := by
          rw [hB_quad w, hB_quad w₁]
          simp only [w₁, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          calc w ⬝ᵥ (G *ᵥ w)
              = (r * r⁻¹) * ((r * r⁻¹) * (w ⬝ᵥ (G *ᵥ w))) := by
                  rw [mul_inv_cancel₀ hr_pos.ne', one_mul, one_mul]
            _ = r ^ 2 * (r⁻¹ * (r⁻¹ * (w ⬝ᵥ (G *ᵥ w)))) := by ring
        rw [hBw₁, euclidNorm_sq]
        have h1 : B w₁ ≤ C_G := (le_abs_self _).trans (hB_bound w₁ hw₁_dot)
        exact (mul_le_mul_of_nonneg_left h1 hw_pos.le).trans_eq (mul_comm _ _)
    have hBu_Bv_fine : |B u - B v| ≤
        (w ⬝ᵥ w) * |B u| + 2 * euclidNorm (G *ᵥ u) * euclidNorm w + C_G * (w ⬝ᵥ w) := by
      have hdiff_eq : B u - B v = (w ⬝ᵥ w) * B u - 2 * α * ((G *ᵥ u) ⬝ᵥ w) - B w := by
        rw [hGv_expand]
        have h1 : 1 - α ^ 2 = w ⬝ᵥ w := by linarith
        calc B u - (α ^ 2 * B u + 2 * α * ((G *ᵥ u) ⬝ᵥ w) + B w)
            = (1 - α ^ 2) * B u - 2 * α * ((G *ᵥ u) ⬝ᵥ w) - B w := by ring
          _ = (w ⬝ᵥ w) * B u - 2 * α * ((G *ᵥ u) ⬝ᵥ w) - B w := by rw [h1]
      rw [hdiff_eq]
      have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hterm1 : |(w ⬝ᵥ w) * B u| = (w ⬝ᵥ w) * |B u| := by
        rw [abs_mul, abs_of_nonneg hw_nn]
      have hterm2 : |2 * α * ((G *ᵥ u) ⬝ᵥ w)| ≤ 2 * euclidNorm (G *ᵥ u) * euclidNorm w := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |α| * |(G *ᵥ u) ⬝ᵥ w|
            ≤ 2 * 1 * (euclidNorm (G *ᵥ u) * euclidNorm w) := by gcongr
          _ = 2 * euclidNorm (G *ᵥ u) * euclidNorm w := by ring
      calc |(w ⬝ᵥ w) * B u - 2 * α * ((G *ᵥ u) ⬝ᵥ w) - B w|
          ≤ |(w ⬝ᵥ w) * B u - 2 * α * ((G *ᵥ u) ⬝ᵥ w)| + |B w| := abs_sub _ _
        _ ≤ |(w ⬝ᵥ w) * B u| + |2 * α * ((G *ᵥ u) ⬝ᵥ w)| + |B w| :=
            add_le_add_left (abs_sub _ _) _
        _ ≤ (w ⬝ᵥ w) * |B u| + 2 * euclidNorm (G *ᵥ u) * euclidNorm w + C_G * (w ⬝ᵥ w) := by
            linarith [hterm1, hterm2, hBw_le]
    refine ⟨w, hw_sq_le, ?_⟩
    have hw_nn : 0 ≤ δ * (w ⬝ᵥ w) :=
      mul_nonneg hδ_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hdiff_le : phiPath H A X (ρ + h) - φ₀ + h * B u ≤ |h| * |B u - B v| := by
      have h1 : phiPath H A X (ρ + h) - φ₀ + h * B u ≤ h * (B u - B v) := by linarith [hup]
      have h2 : h * (B u - B v) ≤ |h| * |B u - B v| := by
        rw [← abs_mul]
        exact le_abs_self _
      exact h1.trans h2
    exact hdiff_le.trans (mul_le_mul_of_nonneg_left hBu_Bv_fine (abs_nonneg h))
  choose w hw_sq hw_diff using hdiff_bound
  have hw_sq_tend : Tendsto (fun h : ℝ ↦ w h ⬝ᵥ w h) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (g := fun h : ℝ ↦ |h| * (2 * C_G) / δ)
      (Eventually.of_forall fun h ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Eventually.of_forall fun h ↦ ?_) ?_
    · rw [le_div_iff₀ hδ_pos, mul_comm]
      exact hw_sq h
    · have hcont : Continuous (fun h : ℝ ↦ |h| * (2 * C_G) / δ) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw_norm_tend : Tendsto (fun h : ℝ ↦ euclidNorm (w h)) (𝓝[≠] 0) (𝓝 0) := by
    have hsqrt : (fun h : ℝ ↦ euclidNorm (w h)) = fun h : ℝ ↦ Real.sqrt (w h ⬝ᵥ w h) :=
      funext fun h ↦ euclidNorm_eq_sqrt_dotProduct (w h)
    rw [hsqrt]
    simpa only [Real.sqrt_zero] using hw_sq_tend.sqrt
  have hhasDeriv : HasDerivAt (phiPath H A X) (-B u) ρ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have herr_tend : Tendsto (fun h : ℝ ↦ (w h ⬝ᵥ w h) * |B u| +
          2 * euclidNorm (G *ᵥ u) * euclidNorm (w h) + C_G * (w h ⬝ᵥ w h))
          (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hw_sq_tend.mul_const |B u|).add
        (hw_norm_tend.const_mul (2 * euclidNorm (G *ᵥ u)))).add
        (hw_sq_tend.const_mul C_G)
    obtain ⟨r, hr_pos, hr_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp herr_tend c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨r, hr_pos, fun {h} hh ↦ ?_⟩
    by_cases hh0 : h = 0
    · subst hh0
      simp
    · have hh_mem : h ∈ ({0} : Set ℝ)ᶜ := hh0
      have herr_lt := hr_bound hh_mem hh
      have herr_nn : 0 ≤ (w h ⬝ᵥ w h) * |B u| +
          2 * euclidNorm (G *ᵥ u) * euclidNorm (w h) + C_G * (w h ⬝ᵥ w h) := by
        have hw_nn : 0 ≤ w h ⬝ᵥ w h := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have h1 : 0 ≤ (w h ⬝ᵥ w h) * |B u| := mul_nonneg hw_nn (abs_nonneg _)
        have h2 : 0 ≤ 2 * euclidNorm (G *ᵥ u) * euclidNorm (w h) :=
          mul_nonneg (mul_nonneg zero_le_two (euclidNorm_nonneg _)) (euclidNorm_nonneg _)
        have h3 : 0 ≤ C_G * (w h ⬝ᵥ w h) := mul_nonneg hC_G_nn hw_nn
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at herr_lt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
      have hnum_nn : 0 ≤ phiPath H A X (ρ + h) - φ₀ - h * (-B u) := by
        linarith [hlow h]
      have hnum_eq : phiPath H A X (ρ + h) - φ₀ - h * (-B u) =
          phiPath H A X (ρ + h) - φ₀ + h * B u := by ring
      rw [abs_of_nonneg hnum_nn, hnum_eq]
      calc phiPath H A X (ρ + h) - φ₀ + h * B u
          ≤ |h| * ((w h ⬝ᵥ w h) * |B u| +
              2 * euclidNorm (G *ᵥ u) * euclidNorm (w h) + C_G * (w h ⬝ᵥ w h)) := hw_diff h
        _ ≤ |h| * c := mul_le_mul_of_nonneg_left herr_lt.le (abs_nonneg h)
        _ = c * |h| := mul_comm _ _
  exact ⟨hhasDeriv, hhasDeriv.deriv⟩

/-- **Exact-Branch Second-Order Asymptotics (`subsec:hf_prediction`)**:
if `φ_X(ρ) = λ_X^c + c_X / ρ + O(ρ⁻²)` and `g(ρ) = c_X / ρ² + O(ρ⁻³)` as `ρ → +∞`, then
`ĉ^HF(ρ) = ρ² g(ρ) = c_X + O(ρ⁻¹)` and `θ^HF(ρ) = φ_X(ρ) - ρ g(ρ) = λ_X^c + O(ρ⁻²)`. -/
theorem hf_exact_branch_asymptotics
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) {lamXc cX : ℝ} {g : ℝ → ℝ}
    (hphi : Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ phiPath H A X ρ - (lamXc + cX / ρ)) (fun ρ : ℝ ↦ (1 / ρ) ^ 2))
    (hg : Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ g ρ - cX / ρ ^ 2) (fun ρ : ℝ ↦ (1 / ρ) ^ 3)) :
    Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ hfResidual ρ (g ρ) - cX) (fun ρ : ℝ ↦ 1 / ρ) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ hfCorrected (phiPath H A X ρ) ρ (g ρ) - lamXc) (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
  rw [Asymptotics.isBigO_iff] at hg ⊢
  obtain ⟨C, hC⟩ := hg
  have h1 : ∃ C₁ : ℝ, ∀ᶠ ρ : ℝ in atTop,
      ‖hfResidual ρ (g ρ) - cX‖ ≤ C₁ * ‖1 / ρ‖ := by
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with ρ hρC hρ1
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have heq : hfResidual ρ (g ρ) - cX = ρ ^ 2 * (g ρ - cX / ρ ^ 2) := by
      rw [hfResidual_def]
      field_simp
    rw [heq, norm_mul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hρ_pos)]
    calc ρ ^ 2 * ‖g ρ - cX / ρ ^ 2‖
        ≤ ρ ^ 2 * (C * ‖(1 / ρ) ^ 3‖) :=
            mul_le_mul_of_nonneg_left hρC (sq_nonneg ρ)
      _ = C * ‖1 / ρ‖ := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (one_div_pos.mpr hρ_pos) 3),
              abs_of_pos (one_div_pos.mpr hρ_pos)]
            field_simp
  have h2 : Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ hfCorrected (phiPath H A X ρ) ρ (g ρ) - lamXc) (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
    have hrem : Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ ρ * (g ρ - cX / ρ ^ 2)) (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C, ?_⟩
      filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with ρ hρC hρ1
      have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      calc ρ * ‖g ρ - cX / ρ ^ 2‖
          ≤ ρ * (C * ‖(1 / ρ) ^ 3‖) :=
              mul_le_mul_of_nonneg_left hρC hρ_pos.le
        _ = C * ‖(1 / ρ) ^ 2‖ := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (pow_pos (one_div_pos.mpr hρ_pos) 3),
                abs_of_pos (pow_pos (one_div_pos.mpr hρ_pos) 2)]
              field_simp
    have hcongr : (fun ρ : ℝ ↦ hfCorrected (phiPath H A X ρ) ρ (g ρ) - lamXc) =ᶠ[atTop]
        fun ρ : ℝ ↦ (phiPath H A X ρ - (lamXc + cX / ρ)) - ρ * (g ρ - cX / ρ ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ1
      have hρ_ne : ρ ≠ 0 := (lt_of_lt_of_le zero_lt_one hρ1).ne'
      rw [hfCorrected_def]
      field_simp
      ring
    exact (hphi.sub hrem).congr' hcongr.symm EventuallyEq.rfl
  exact ⟨h1, h2⟩

end SubsecHFPrediction

/-! ### 3. Projected Certification (`subsec:projected_certification`) -/

section SubsecProjectedCertification

variable {m n s : ℕ}

/-- Symmetry of the explicit deflated projector `P_X = I - Aᵀ (A Aᵀ)⁻¹ A - X Xᵀ`
(`eq:projector`). -/
theorem deflatedProjector_isSymm
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) :
    (deflatedProjector A X).IsSymm := by
  have hAAT_symm : (A * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAAT_inv_symm : (A * Aᵀ)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hAAT_symm.eq]
  have hPA_symm : (Aᵀ * (A * Aᵀ)⁻¹ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hAAT_inv_symm.eq, Matrix.mul_assoc]
  have hPX_symm : (X * Xᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [deflatedProjector_def]
  exact (Matrix.isSymm_one.sub hPA_symm).sub hPX_symm

private lemma a_mul_transpose_isUnit {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) :
    IsUnit (A * Aᵀ) := by
  have hinj : Function.Injective Aᵀ.mulVec :=
    Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hA
  have hpd : (A * Aᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.PosDef.conjTranspose_mul_self Aᵀ hinj
  exact hpd.isUnit

/-- Idempotence `P_X² = P_X` of the orthogonal projector onto `𝒮_X`
(`subsec:projected_certification`). -/
theorem deflatedProjector_idempotent
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (hAX : A * X = 0) :
    deflatedProjector A X * deflatedProjector A X = deflatedProjector A X := by
  have hunit := a_mul_transpose_isUnit hA
  have hmul_inv : (A * Aᵀ) * (A * Aᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp hX
  have hXtAt : Xᵀ * Aᵀ = 0 := by
    rw [← Matrix.transpose_mul, hAX, Matrix.transpose_zero]
  let PA := Aᵀ * (A * Aᵀ)⁻¹ * A
  let PX := X * Xᵀ
  have hPA2 : PA * PA = PA := by
    calc PA * PA
        = Aᵀ * (A * Aᵀ)⁻¹ * ((A * Aᵀ) * (A * Aᵀ)⁻¹) * A := by simp only [PA, Matrix.mul_assoc]
      _ = PA := by rw [hmul_inv, Matrix.mul_one]
  have hPX2 : PX * PX = PX := by
    calc PX * PX
        = X * (Xᵀ * X) * Xᵀ := by simp only [PX, Matrix.mul_assoc]
      _ = PX := by rw [hXtX, Matrix.mul_one]
  have hPAPX : PA * PX = 0 := by
    calc PA * PX
        = Aᵀ * (A * Aᵀ)⁻¹ * (A * X) * Xᵀ := by simp only [PA, PX, Matrix.mul_assoc]
      _ = 0 := by rw [hAX, Matrix.mul_zero, Matrix.zero_mul]
  have hPXPA : PX * PA = 0 := by
    calc PX * PA
        = X * (Xᵀ * Aᵀ) * (A * Aᵀ)⁻¹ * A := by simp only [PA, PX, Matrix.mul_assoc]
      _ = 0 := by rw [hXtAt, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [deflatedProjector_def]
  change (1 - PA - PX) * (1 - PA - PX) = 1 - PA - PX
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hPA2, hPX2, hPAPX, hPXPA]
  abel

/-- Range and fixed-point characterization `range P_X = 𝒮_X` and `P_X v = v ↔ v ∈ 𝒮_X`
(`subsec:projected_certification`). -/
theorem deflatedProjector_range_eq
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (hAX : A * X = 0) :
    LinearMap.range (deflatedProjector A X).mulVecLin = deflationSubspace A X ∧
      ∀ v : Fin n → ℝ, deflatedProjector A X *ᵥ v = v ↔ v ∈ deflationSubspace A X := by
  have hunit := a_mul_transpose_isUnit hA
  have hmul_inv : (A * Aᵀ) * (A * Aᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp hX
  have hXtAt : Xᵀ * Aᵀ = 0 := by
    rw [← Matrix.transpose_mul, hAX, Matrix.transpose_zero]
  have hAP : A * deflatedProjector A X = 0 := by
    rw [deflatedProjector_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
    have h1 : A * (Aᵀ * (A * Aᵀ)⁻¹ * A) = A := by
      calc A * (Aᵀ * (A * Aᵀ)⁻¹ * A)
          = (A * Aᵀ) * (A * Aᵀ)⁻¹ * A := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hmul_inv, Matrix.one_mul]
    have h2 : A * (X * Xᵀ) = 0 := by
      rw [← Matrix.mul_assoc, hAX, Matrix.zero_mul]
    rw [h1, h2, sub_self, sub_zero]
  have hXtP : Xᵀ * deflatedProjector A X = 0 := by
    rw [deflatedProjector_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
    have h1 : Xᵀ * (Aᵀ * (A * Aᵀ)⁻¹ * A) = 0 := by
      calc Xᵀ * (Aᵀ * (A * Aᵀ)⁻¹ * A)
          = (Xᵀ * Aᵀ) * (A * Aᵀ)⁻¹ * A := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hXtAt, Matrix.zero_mul, Matrix.zero_mul]
    have h2 : Xᵀ * (X * Xᵀ) = Xᵀ := by
      rw [← Matrix.mul_assoc, hXtX, Matrix.one_mul]
    rw [h1, h2, sub_zero, sub_self]
  have hfix : ∀ v : Fin n → ℝ, deflatedProjector A X *ᵥ v = v ↔ v ∈ deflationSubspace A X := by
    intro v
    rw [mem_deflationSubspace_iff]
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · rw [← hp, mulVec_mulVec, hAP, zero_mulVec]
      · rw [← hp, mulVec_mulVec, hXtP, zero_mulVec]
    · rintro ⟨hAv, hXtv⟩
      rw [deflatedProjector_def, sub_mulVec, sub_mulVec, one_mulVec,
        ← mulVec_mulVec v (Aᵀ * (A * Aᵀ)⁻¹) A, hAv, mulVec_zero,
        ← mulVec_mulVec v X Xᵀ, hXtv, mulVec_zero, sub_zero, sub_zero]
  refine ⟨?_, hfix⟩
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rw [← hfix, mulVec_mulVec, deflatedProjector_idempotent hA hX hAX]
  · intro hv
    exact ⟨v, (hfix v).mpr hv⟩

/-- Normalization of a nonzero projected vector produces a unit feasible vector in `𝒮_X` with
zero exact-arithmetic feasibility residual (`eq:projected_residuals`). -/
theorem projected_unit_feasible
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : X.IsOrthonormalCols) (hAX : A * X = 0)
    {u : Fin n → ℝ} (hu : 0 < euclidNorm (deflatedProjector A X *ᵥ u)) :
    let uHat := (euclidNorm (deflatedProjector A X *ᵥ u))⁻¹ • (deflatedProjector A X *ᵥ u)
    uHat ∈ deflationSubspace A X ∧
      euclidNorm uHat = 1 ∧
      feasResidual A X uHat = 0 := by
  intro uHat
  have hmem_range : deflatedProjector A X *ᵥ u ∈
      LinearMap.range (deflatedProjector A X).mulVecLin :=
    ⟨u, rfl⟩
  rw [(deflatedProjector_range_eq hA hX hAX).1] at hmem_range
  have huHat_sub : uHat ∈ deflationSubspace A X :=
    Submodule.smul_mem _ _ hmem_range
  have huHat_norm : euclidNorm uHat = 1 := by
    rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  obtain ⟨hAu, hXtu⟩ := mem_deflationSubspace_iff.mp huHat_sub
  have hfeas : feasResidual A X uHat = 0 := by
    rw [feasResidual_def, constraintViolation_def, hAu, hXtu, euclidNorm_zero]
    norm_num
  exact ⟨huHat_sub, huHat_norm, hfeas⟩

end SubsecProjectedCertification

/-! ### 4. Penalty--Split--Merge Algorithm Certification (`subsec:psm_algorithm`) -/

section SubsecPSMAlgorithm

variable {m n s : ℕ}

/-- Single-step certification specification for Algorithm 1 (`alg:penalty_sm`, `eq:outer_stop`). -/
theorem psmStep_certified_spec
    {H : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {p : PSMParams} {st : PSMState n}
    {innerOut : ℝ × (Fin n → ℝ)} {θHat : ℝ} {uHat : Fin n → ℝ} {ρ : ℝ} {j : ℕ}
    (hcert : psmStep H A X p st innerOut = .certified θHat uHat ρ j) :
    ρ = st.penalty ∧
      j = st.iter ∧
      θHat = uHat ⬝ᵥ (H *ᵥ uHat) ∧
      innerResidual (deflatedPenaltyMatrix H A X st.penalty) innerOut.2
          (scaleParam (nuBound s p.nuBarA) p.lamMinLB p.lamMaxUB st.penalty * innerOut.1 -
            shiftParam (nuBound s p.nuBarA) p.lamMinLB st.penalty) ≤ p.epsIn ∧
      feasResidual A X uHat ≤ p.epsFeas ∧
      kktResidual H (deflatedProjector A X) uHat θHat ≤ p.epsKKT ∧
      (∃ θPrev : ℝ, outerResidual θHat θPrev ≤ p.epsOut) ∧
      (0 ≤ p.tauProj → euclidNorm uHat = 1) := by
  rw [psmStep_def] at hcert
  dsimp only at hcert
  by_cases hrM : innerResidual (deflatedPenaltyMatrix H A X st.penalty) innerOut.2
      (scaleParam (nuBound s p.nuBarA) p.lamMinLB p.lamMaxUB st.penalty * innerOut.1 -
        shiftParam (nuBound s p.nuBarA) p.lamMinLB st.penalty) > p.epsIn
  · simp [hrM] at hcert
  · simp only [hrM, ↓reduceIte] at hcert
    by_cases hproj : euclidNorm (deflatedProjector A X *ᵥ innerOut.2) > p.tauProj
    · simp only [hproj, ↓reduceIte] at hcert
      cases hprev : st.prevProjTheta with
      | none =>
          simp only [hprev] at hcert
          split_ifs at hcert
      | some θPrev =>
          simp only [hprev] at hcert
          by_cases hstop :
              innerResidual (deflatedPenaltyMatrix H A X st.penalty) innerOut.2
                (scaleParam (nuBound s p.nuBarA) p.lamMinLB p.lamMaxUB st.penalty * innerOut.1 -
                  shiftParam (nuBound s p.nuBarA) p.lamMinLB st.penalty) ≤ p.epsIn ∧
              feasResidual A X
                ((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                  (deflatedProjector A X *ᵥ innerOut.2)) ≤ p.epsFeas ∧
              kktResidual H (deflatedProjector A X)
                ((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                  (deflatedProjector A X *ᵥ innerOut.2))
                (((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                  (deflatedProjector A X *ᵥ innerOut.2)) ⬝ᵥ
                  (H *ᵥ ((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                    (deflatedProjector A X *ᵥ innerOut.2)))) ≤ p.epsKKT ∧
              outerResidual
                (((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                  (deflatedProjector A X *ᵥ innerOut.2)) ⬝ᵥ
                  (H *ᵥ ((euclidNorm (deflatedProjector A X *ᵥ innerOut.2))⁻¹ •
                    (deflatedProjector A X *ᵥ innerOut.2)))) θPrev ≤ p.epsOut
          · simp only [hstop] at hcert
            injection hcert with hθ_eq hu_eq hρ_eq hj_eq
            obtain ⟨hrM_le, hfeas_le, hkkt_le, hout_le⟩ := hstop
            subst hθ_eq hu_eq hρ_eq hj_eq
            refine ⟨rfl, rfl, rfl, hrM_le, hfeas_le, hkkt_le, ⟨θPrev, hout_le⟩, fun hτ ↦ ?_⟩
            have hnorm_pos : 0 < euclidNorm (deflatedProjector A X *ᵥ innerOut.2) :=
              lt_of_le_of_lt hτ hproj
            rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hnorm_pos),
              inv_mul_cancel₀ hnorm_pos.ne']
          · simp only [hstop, ↓reduceIte] at hcert
            split_ifs at hcert
    · simp only [hproj, ↓reduceIte] at hcert
      split_ifs at hcert

/-- Multi-step run certification specification for Algorithm 1 (`alg:penalty_sm`,
`eq:outer_stop`). -/
theorem psmRun_certified_spec
    {H : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {p : PSMParams}
    {innerSolve : ℝ → (Fin n → ℝ) → ℝ × (Fin n → ℝ)}
    {steps : ℕ} {st : PSMState n} {θHat : ℝ} {uHat : Fin n → ℝ} {ρ : ℝ} {j : ℕ}
    (hcert : psmRun H A X p innerSolve steps st = .certified θHat uHat ρ j) :
    θHat = uHat ⬝ᵥ (H *ᵥ uHat) ∧
      (∃ u : Fin n → ℝ, ∃ θPen : ℝ,
        innerResidual (deflatedPenaltyMatrix H A X ρ) u θPen ≤ p.epsIn) ∧
      feasResidual A X uHat ≤ p.epsFeas ∧
      kktResidual H (deflatedProjector A X) uHat θHat ≤ p.epsKKT ∧
      (∃ θPrev : ℝ, outerResidual θHat θPrev ≤ p.epsOut) ∧
      (0 ≤ p.tauProj → euclidNorm uHat = 1) := by
  induction steps generalizing st with
  | zero =>
      rw [psmRun_zero] at hcert
      cases hcert
  | succ k ih =>
      rw [psmRun_succ] at hcert
      cases hstep : psmStep H A X p st (innerSolve st.penalty st.warmStart) with
      | «continue» next =>
          rw [hstep] at hcert
          exact ih hcert
      | certified θ' u' ρ' j' =>
          rw [hstep] at hcert
          injection hcert with hθ_eq hu_eq hρ_eq hj_eq
          subst hθ_eq hu_eq hρ_eq hj_eq
          obtain ⟨hρ, _, hθ, hrM, hfeas, hkkt, hout, hunit⟩ := psmStep_certified_spec hstep
          subst hρ
          exact ⟨hθ, ⟨_, _, hrM⟩, hfeas, hkkt, hout, hunit⟩
      | failure =>
          rw [hstep] at hcert
          cases hcert

end SubsecPSMAlgorithm

end Papers.arxiv_2609_18538
