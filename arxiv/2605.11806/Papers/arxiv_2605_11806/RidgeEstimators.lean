module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Papers.arxiv_2605_11806.Estimators

import Mathlib.Tactic.Positivity

/-!
# Ridge-Regularized Adaptive Kernel Ridge Regression Estimators (`arXiv:2605.11806`)

Formalizes Section 4 (`sec_ridge`) and Appendix C.1 (`app_pf_closed_form_ridge`) of Bing and
Wang (`arXiv:2605.11806`), replacing OLS with ridge regularization on the linear component:

* `akrrRidgeObjective` (`\eqref{def_method_ridge}`), `akrrRidgeProfileAlpha`
  (`\eqref{def_alpha_r_g}`), `akrrRidgeReducedObjective` (`lem_ridge`), and
  `akrrRidgeBetaObj`: joint and profiled ridge-AKRR variational objectives.
* `isUnit_ridgeCompMatrix_mul_kernelMatrix_add_smul`, `akrrRidgeBeta`, `akrrRidgeG`,
  `akrrRidgeAlpha`, `akrrRidgePred`, `akrrRidgeG_apply_sample`, and
  `akrrRidgePred_apply_sample` (`\eqref{closed_form_ridge}`, `\eqref{fit_ridge}`).
* `isMinOn_akrrRidgeBetaObj`, `isMinOn_akrrRidgeReducedObjective` (`lem_ridge`), and
  `isMinOn_akrrRidgeObjective`: global optimality without any rank assumption on $\mathbb{X}$, plus
  `μ = 0` specialization (`akrrRidgePred_zero`). Asymptotic limits (`μ → ∞`, `λ → ∞`) are proved
  in `Papers.arxiv_2605_11806.RidgeLimits`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix ProbabilityTheory RKHS
open scoped BigOperators InnerProductSpace

section RidgeAKRR

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- Ridge-regularized Adaptive KRR objective (`\eqref{def_method_ridge}`):
`n⁻¹ ∑ i, (y i - ⟪(X i).1, α⟫_ℝ - g (X i)) ^ 2 + mu * ‖α‖ ^ 2 + lam * ‖g‖ ^ 2`. -/
noncomputable def akrrRidgeObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2) +
    mu * ‖α‖ ^ 2 + lam * ‖g‖ ^ 2

theorem akrrRidgeObjective_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrRidgeObjective H X y mu lam α g =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2) +
        mu * ‖α‖ ^ 2 + lam * ‖g‖ ^ 2 :=
  rfl

@[simp]
theorem akrrRidgeObjective_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrRidgeObjective H X y 0 lam α g = akrrObjective H X y lam α g := by
  simp [akrrRidgeObjective_def, akrrObjective_def]

/-- Profiled ridge linear parameter (`\eqref{def_alpha_r_g}`):
$\wh\alpha_{r,g} = (\mathbb{X}^\top \mathbb{X} + n\mu\mathbb{I}_d)^{-1}\mathbb{X}^\top
(\mathbb{Y} - g(\mathbb{X}))$. -/
noncomputable def akrrRidgeProfileAlpha (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu : ℝ)
    (g : ↥𝒳 → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    ((ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * mu) • 1)⁻¹ *ᵥ
      ((designMatrix X)ᵀ *ᵥ (y - fun i ↦ g (X i))))

theorem akrrRidgeProfileAlpha_def (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu : ℝ) (g : ↥𝒳 → ℝ) :
    akrrRidgeProfileAlpha X y mu g =
      WithLp.toLp 2
        ((ProbabilityTheory.gramMatrix (designMatrix X) + ((n : ℝ) * mu) • 1)⁻¹ *ᵥ
          ((designMatrix X)ᵀ *ᵥ (y - fun i ↦ g (X i)))) :=
  rfl

@[simp]
theorem akrrRidgeProfileAlpha_zero (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (g : ↥𝒳 → ℝ) :
    akrrRidgeProfileAlpha X y 0 g = akrrProfileAlpha X y g := by
  simp [akrrRidgeProfileAlpha_def, akrrProfileAlpha_def, multipleOlsEstimate_def]

/-- Profiled ridge objective from Lemma `lem_ridge`:
`n⁻¹ * ∑ i, ((Q_μ^{1/2}) *ᵥ (y - g(X))) i ^ 2 + lam * ‖g‖ ^ 2`. -/
noncomputable def akrrRidgeReducedObjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (g : H) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ (y - fun j ↦ g (X j))) i ^ 2) +
    lam * ‖g‖ ^ 2

theorem akrrRidgeReducedObjective_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (g : H) :
    akrrRidgeReducedObjective H X y mu lam g =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ
          (y - fun j ↦ g (X j))) i ^ 2) +
        lam * ‖g‖ ^ 2 :=
  rfl

private lemma rpow_half_sq_mulVec_dotProduct {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (v : Fin n → ℝ) :
    ∑ i : Fin n, (Matrix.posSemidefRpow (1 / 2) Q *ᵥ v) i ^ 2 = v ⬝ᵥ (Q *ᵥ v) := by
  let S := Matrix.posSemidefRpow (1 / 2) Q
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) Q).eq
  have hSS : S * S = Q := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) Q :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hQ (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 Q := by norm_num
      _ = Q := Matrix.posSemidefRpow_one hQ.isHermitian
  calc ∑ i : Fin n, (S *ᵥ v) i ^ 2
      = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by simp only [dotProduct, sq]
    _ = (Sᵀ *ᵥ (S *ᵥ v)) ⬝ᵥ v := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ((S * S) *ᵥ v) ⬝ᵥ v := by rw [hST, Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (Q *ᵥ v) := by rw [hSS, dotProduct_comm]

/-- Quadratic excess identity for profiling out `α` in `akrrRidgeObjective` (`lem_ridge`). -/
theorem akrrRidgeObjective_eq_reduced_add (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (lam : ℝ) (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrRidgeObjective H X y mu lam α g =
      akrrRidgeReducedObjective H X y mu lam g +
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (designMatrix X *ᵥ (α - akrrRidgeProfileAlpha X y mu g).ofLp) i ^ 2 +
          mu * ‖α - akrrRidgeProfileAlpha X y mu g‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Xm := designMatrix X
  let G := ProbabilityTheory.gramMatrix Xm + ((n : ℝ) * mu) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let _ : Invertible G := (gramMatrix_add_smul_posDef X hn hmu).isUnit.invertible
  let r : Fin n → ℝ := fun i ↦ y i - g (X i)
  let α₀ := akrrRidgeProfileAlpha X y mu g
  let δ := α - α₀
  have hnorm : G *ᵥ α₀.ofLp = Xmᵀ *ᵥ r := by
    rw [show α₀ = akrrRidgeProfileAlpha X y mu g from rfl, akrrRidgeProfileAlpha_def,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    rfl
  have hnorm_inner : α₀.ofLp ⬝ᵥ (G *ᵥ δ.ofLp) = r ⬝ᵥ (Xm *ᵥ δ.ofLp) := by
    have hGT : Gᵀ = G := by
      simp only [G, Matrix.transpose_add, gramMatrix_transpose, Matrix.transpose_smul,
        Matrix.transpose_one]
    calc α₀.ofLp ⬝ᵥ (G *ᵥ δ.ofLp)
        = (Gᵀ *ᵥ α₀.ofLp) ⬝ᵥ δ.ofLp := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (Xmᵀ *ᵥ r) ⬝ᵥ δ.ofLp := by rw [hGT, hnorm]
      _ = r ⬝ᵥ (Xm *ᵥ δ.ofLp) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hα_split : α = α₀ + δ := (add_sub_cancel α₀ α).symm
  have hfit_split : ∀ i : Fin n, y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i) =
      (r i - (Xm *ᵥ α₀.ofLp) i) - (Xm *ᵥ δ.ofLp) i := fun i ↦ by
    rw [hα_split]
    have hadd : ⟪(X i : EuclideanSpace ℝ (Fin d)), α₀ + δ⟫_ℝ =
        ⟪(X i : EuclideanSpace ℝ (Fin d)), α₀⟫_ℝ +
          ⟪(X i : EuclideanSpace ℝ (Fin d)), δ⟫_ℝ := inner_add_right _ _ _
    rw [hadd, ← designMatrix_mulVec_apply, ← designMatrix_mulVec_apply]
    simp only [r]
    ring
  have hsq_sum : ∑ i : Fin n, ((r i - (Xm *ᵥ α₀.ofLp) i) - (Xm *ᵥ δ.ofLp) i) ^ 2 =
      ∑ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2 + ∑ i : Fin n, (Xm *ᵥ δ.ofLp) i ^ 2 -
        2 * ((r - Xm *ᵥ α₀.ofLp) ⬝ᵥ (Xm *ᵥ δ.ofLp)) := by
    have hpt : ∀ i : Fin n, ((r i - (Xm *ᵥ α₀.ofLp) i) - (Xm *ᵥ δ.ofLp) i) ^ 2 =
        (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2 + (Xm *ᵥ δ.ofLp) i ^ 2 -
          2 * ((r i - (Xm *ᵥ α₀.ofLp) i) * (Xm *ᵥ δ.ofLp) i) := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct,
      Pi.sub_apply]
  have hnorm_sq : ‖α‖ ^ 2 = ‖α₀‖ ^ 2 + 2 * (α₀.ofLp ⬝ᵥ δ.ofLp) + ‖δ‖ ^ 2 := by
    rw [hα_split, norm_add_sq_real]
    have hin : ⟪α₀, δ⟫_ℝ = α₀.ofLp ⬝ᵥ δ.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hin]
  have hcross_zero : (n : ℝ)⁻¹ * ((r - Xm *ᵥ α₀.ofLp) ⬝ᵥ (Xm *ᵥ δ.ofLp)) =
      mu * (α₀.ofLp ⬝ᵥ δ.ofLp) := by
    have hX : (Xm *ᵥ α₀.ofLp) ⬝ᵥ (Xm *ᵥ δ.ofLp) =
        α₀.ofLp ⬝ᵥ (ProbabilityTheory.gramMatrix Xm *ᵥ δ.ofLp) := by
      rw [dotProduct_comm (Xm *ᵥ α₀.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm, Matrix.mulVec_mulVec, ← gramMatrix_def]
    have hsub : (r - Xm *ᵥ α₀.ofLp) ⬝ᵥ (Xm *ᵥ δ.ofLp) =
        ((n : ℝ) * mu) * (α₀.ofLp ⬝ᵥ δ.ofLp) := by
      rw [sub_dotProduct, hX, ← hnorm_inner]
      have hG_expand : G *ᵥ δ.ofLp =
          ProbabilityTheory.gramMatrix Xm *ᵥ δ.ofLp + ((n : ℝ) * mu) • δ.ofLp := by
        simp [G, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hG_expand, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hsub]
    field_simp [hn_pos.ne']
  have hprof_val : ((n : ℝ)⁻¹ * ∑ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2) + mu * ‖α₀‖ ^ 2 =
      (n : ℝ)⁻¹ * (r ⬝ᵥ (ridgeCompMatrix X mu *ᵥ r)) := by
    have hrX : r ⬝ᵥ (Xm *ᵥ α₀.ofLp) = r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r) := by
      dsimp only [α₀, Xm, r]
      rw [akrrRidgeProfileAlpha_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← ridgeProjMatrix_def]
      rfl
    have hα_quad : α₀.ofLp ⬝ᵥ (G *ᵥ α₀.ofLp) = r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r) := by
      have hGT : Gᵀ = G := by
        simp only [G, Matrix.transpose_add, gramMatrix_transpose, Matrix.transpose_smul,
          Matrix.transpose_one]
      calc α₀.ofLp ⬝ᵥ (G *ᵥ α₀.ofLp)
          = (Gᵀ *ᵥ α₀.ofLp) ⬝ᵥ α₀.ofLp := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (Xmᵀ *ᵥ r) ⬝ᵥ α₀.ofLp := by rw [hGT, hnorm]
        _ = r ⬝ᵥ (Xm *ᵥ α₀.ofLp) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        _ = r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r) := hrX
    have hG_quad : α₀.ofLp ⬝ᵥ (G *ᵥ α₀.ofLp) =
        ∑ i : Fin n, (Xm *ᵥ α₀.ofLp) i ^ 2 + ((n : ℝ) * mu) * ‖α₀‖ ^ 2 := by
      have hG_expand : G *ᵥ α₀.ofLp =
          ProbabilityTheory.gramMatrix Xm *ᵥ α₀.ofLp + ((n : ℝ) * mu) • α₀.ofLp := by
        simp [G, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h1 : α₀.ofLp ⬝ᵥ (ProbabilityTheory.gramMatrix Xm *ᵥ α₀.ofLp) =
          ∑ i : Fin n, (Xm *ᵥ α₀.ofLp) i ^ 2 :=
        ProbabilityTheory.dotProduct_gramMatrix_mulVec Xm α₀.ofLp
      have h2 : α₀.ofLp ⬝ᵥ α₀.ofLp = ‖α₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hG_expand, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2]
    have hsum_expand : ∑ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2 =
        (r ⬝ᵥ r) - 2 * (r ⬝ᵥ (Xm *ᵥ α₀.ofLp)) + ∑ i : Fin n, (Xm *ᵥ α₀.ofLp) i ^ 2 := by
      have hpt : ∀ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2 =
          r i ^ 2 - 2 * (r i * (Xm *ᵥ α₀.ofLp) i) + (Xm *ᵥ α₀.ofLp) i ^ 2 := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct,
        sq]
    have hQ : r ⬝ᵥ (ridgeCompMatrix X mu *ᵥ r) = r ⬝ᵥ r - r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r) := by
      rw [ridgeCompMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2) + mu * ‖α₀‖ ^ 2
        = (n : ℝ)⁻¹ * ((r ⬝ᵥ r) - 2 * (r ⬝ᵥ (Xm *ᵥ α₀.ofLp)) +
            (∑ i : Fin n, (Xm *ᵥ α₀.ofLp) i ^ 2 + ((n : ℝ) * mu) * ‖α₀‖ ^ 2)) := by
          rw [hsum_expand]
          field_simp [hn_pos.ne']
          ring
      _ = (n : ℝ)⁻¹ * ((r ⬝ᵥ r) - 2 * (r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r)) +
            r ⬝ᵥ (ridgeProjMatrix X mu *ᵥ r)) := by
          rw [hrX, ← hG_quad, hα_quad]
      _ = (n : ℝ)⁻¹ * (r ⬝ᵥ (ridgeCompMatrix X mu *ᵥ r)) := by rw [hQ]; ring_nf
  have hrpow := rpow_half_sq_mulVec_dotProduct (ridgeCompMatrix_posSemidef X hn hmu) r
  have hr_eq : (y - fun j ↦ g (X j)) = r := rfl
  have hfit_sq : ∑ i : Fin n, (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2 =
      ∑ i : Fin n, ((r i - (Xm *ᵥ α₀.ofLp) i) - (Xm *ᵥ δ.ofLp) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hfit_split i]
  rw [akrrRidgeObjective_def, akrrRidgeReducedObjective_def, hfit_sq, hsq_sum, hnorm_sq, hr_eq,
    hrpow]
  change (n : ℝ)⁻¹ * (∑ i : Fin n, (r i - (Xm *ᵥ α₀.ofLp) i) ^ 2 +
        ∑ i : Fin n, (Xm *ᵥ δ.ofLp) i ^ 2 -
        2 * ((r - Xm *ᵥ α₀.ofLp) ⬝ᵥ (Xm *ᵥ δ.ofLp))) +
      mu * (‖α₀‖ ^ 2 + 2 * (α₀.ofLp ⬝ᵥ δ.ofLp) + ‖δ‖ ^ 2) + lam * ‖g‖ ^ 2 =
    ((n : ℝ)⁻¹ * (r ⬝ᵥ (ridgeCompMatrix X mu *ᵥ r)) + lam * ‖g‖ ^ 2) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (Xm *ᵥ δ.ofLp) i ^ 2 + mu * ‖δ‖ ^ 2)
  linarith [hcross_zero, hprof_val]

theorem akrrRidgeReducedObjective_le_akrrRidgeObjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (lam : ℝ) (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrRidgeReducedObjective H X y mu lam g ≤ akrrRidgeObjective H X y mu lam α g := by
  rw [akrrRidgeObjective_eq_reduced_add H hn X y hmu lam α g]
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (designMatrix X *ᵥ (α - akrrRidgeProfileAlpha X y mu g).ofLp) i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ mu * ‖α - akrrRidgeProfileAlpha X y mu g‖ ^ 2 :=
    mul_nonneg hmu.le (sq_nonneg _)
  linarith

theorem akrrRidgeObjective_akrrRidgeProfileAlpha (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu : ℝ} (hmu : 0 < mu) (lam : ℝ) (g : H) :
    akrrRidgeObjective H X y mu lam (akrrRidgeProfileAlpha X y mu g) g =
      akrrRidgeReducedObjective H X y mu lam g := by
  rw [akrrRidgeObjective_eq_reduced_add H hn X y hmu lam (akrrRidgeProfileAlpha X y mu g) g]
  simp

/-- Invertibility of $Q_\mu \mathbb{K} + \lambda \mathbb{I}_n$ (`app_pf_closed_form_ridge`). -/
theorem isUnit_ridgeCompMatrix_mul_kernelMatrix_add_smul
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) {mu : ℝ} (hmu : 0 < mu)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (ridgeCompMatrix X mu * kernelMatrix H X + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isUnit_mul_add_smul_of_posSemidef (ridgeCompMatrix_posSemidef X hn hmu)
    (kernelMatrix_posSemidef H X) hlam

/-- Gram-coefficient objective for `akrrRidgeReducedObjective`:
`n⁻¹ * ∑ i, (Q_μ^{1/2} *ᵥ (y - √n • (K *ᵥ w))) i ^ 2 + lam * (w ⬝ᵥ (K *ᵥ w))`. -/
noncomputable def akrrRidgeBetaObj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (w : Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ
      (y - Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ w))) i ^ 2) +
    lam * (w ⬝ᵥ (kernelMatrix H X *ᵥ w))

theorem akrrRidgeBetaObj_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (w : Fin n → ℝ) :
    akrrRidgeBetaObj H X y mu lam w =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ
          (y - Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ w))) i ^ 2) +
        lam * (w ⬝ᵥ (kernelMatrix H X *ᵥ w)) :=
  rfl

/-- Explicit ridge representer coefficients (`\eqref{closed_form_ridge}`):
$\wh \beta = n^{-1/2}(Q_\mu \mathbb{K} + \lambda \mathbb{I}_n)^{-1} Q_\mu \mathbb{Y}$. -/
noncomputable def akrrRidgeBeta (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) : Fin n → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ((ridgeCompMatrix X mu * kernelMatrix H X + lam • 1)⁻¹ *ᵥ (ridgeCompMatrix X mu *ᵥ y))

theorem akrrRidgeBeta_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) :
    akrrRidgeBeta H X y mu lam = (Real.sqrt (n : ℝ))⁻¹ •
      ((ridgeCompMatrix X mu * kernelMatrix H X + lam • 1)⁻¹ *ᵥ
        (ridgeCompMatrix X mu *ᵥ y)) :=
  rfl

@[simp]
theorem akrrRidgeBeta_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrRidgeBeta H X y 0 lam = akrrW H X y lam := by
  simp [akrrRidgeBeta_def, akrrW_def]

/-- Explicit ridge RKHS component (`\eqref{closed_form_ridge}`):
$\wh g_r = n^{-1/2} \sum_{i=1}^n \wh\beta_i K(X_i, \cdot)$. -/
noncomputable def akrrRidgeG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) : H :=
  RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • akrrRidgeBeta H X y mu lam)

theorem akrrRidgeG_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) :
    akrrRidgeG H X y mu lam =
      RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • akrrRidgeBeta H X y mu lam) :=
  rfl

@[simp]
theorem akrrRidgeG_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrRidgeG H X y 0 lam = akrrG H X y lam := by
  simp [akrrRidgeG_def, akrrG_def]

/-- Explicit ridge linear coefficient estimator (`\eqref{closed_form_ridge}`):
$\wh\alpha_r = (\mathbb{X}^\top \mathbb{X} + n\mu\mathbb{I}_d)^{-1}\mathbb{X}^\top
(\mathbb{Y} - \wh g_r(\mathbb{X}))$. -/
noncomputable def akrrRidgeAlpha (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  akrrRidgeProfileAlpha X y mu (akrrRidgeG H X y mu lam)

theorem akrrRidgeAlpha_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) :
    akrrRidgeAlpha H X y mu lam = akrrRidgeProfileAlpha X y mu (akrrRidgeG H X y mu lam) :=
  rfl

@[simp]
theorem akrrRidgeAlpha_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrRidgeAlpha H X y 0 lam = akrrAlpha H X y lam := by
  simp [akrrRidgeAlpha_def, akrrAlpha_def]

/-- Ridge-regularized Adaptive KRR predictor:
$\wh f_r(x) = \langle x, \wh\alpha_r \rangle + \wh g_r(x)$. -/
noncomputable def akrrRidgePred (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (x : ↥𝒳) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ +
    akrrRidgeG H X y mu lam x

theorem akrrRidgePred_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (mu lam : ℝ) (x : ↥𝒳) :
    akrrRidgePred H X y mu lam x =
      ⟪(x : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ +
        akrrRidgeG H X y mu lam x :=
  rfl

@[simp]
theorem akrrRidgePred_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    (lam : ℝ) (x : ↥𝒳) :
    akrrRidgePred H X y 0 lam x = akrrPred H X y lam x := by
  simp [akrrRidgePred_def, akrrPred_def]

theorem akrrRidgeG_apply_sample_eq_sqrt_mulVec (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ) :
    (fun i : Fin n ↦ akrrRidgeG H X y mu lam (X i)) =
      Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ akrrRidgeBeta H X y mu lam) :=
  kernelLinComb_scaled_apply_sample H hn X (akrrRidgeBeta H X y mu lam)

/-- Closed-form ridge sample vector (`app_pf_closed_form_ridge`):
$\wh g_r(\mathbb{X}) = \mathbb{K}(Q_\mu\mathbb{K} + \lambda\mathbb{I}_n)^{-1}Q_\mu\mathbb{Y}$. -/
theorem akrrRidgeG_apply_sample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ) :
    (fun i : Fin n ↦ akrrRidgeG H X y mu lam (X i)) =
      (kernelMatrix H X * (ridgeCompMatrix X mu * kernelMatrix H X + lam • 1)⁻¹ *
        ridgeCompMatrix X mu) *ᵥ y := by
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [akrrRidgeG_apply_sample_eq_sqrt_mulVec H hn X y mu lam, akrrRidgeBeta_def,
    Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hsr, one_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact ridge sample fit vector (`\eqref{fit_ridge}`):
$\wh f_r(\mathbb{X}) = (P_\mu + Q_\mu\mathbb{K}(Q_\mu\mathbb{K} +
\lambda\mathbb{I}_n)^{-1} Q_\mu)\mathbb{Y}$. -/
theorem akrrRidgePred_apply_sample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ) :
    (fun i : Fin n ↦ akrrRidgePred H X y mu lam (X i)) =
      (ridgeProjMatrix X mu + ridgeCompMatrix X mu * kernelMatrix H X *
        (ridgeCompMatrix X mu * kernelMatrix H X + lam • 1)⁻¹ * ridgeCompMatrix X mu) *ᵥ y := by
  let gX : Fin n → ℝ := fun i ↦ akrrRidgeG H X y mu lam (X i)
  have hlin : (fun i : Fin n ↦
      ⟪(X i : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ) =
      ridgeProjMatrix X mu *ᵥ (y - gX) := by
    ext i
    rw [akrrRidgeAlpha_def, akrrRidgeProfileAlpha_def, ← designMatrix_mulVec_apply,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ridgeProjMatrix_def]
  ext i
  rw [akrrRidgePred_def]
  change (fun j ↦ ⟪(X j : EuclideanSpace ℝ (Fin d)), akrrRidgeAlpha H X y mu lam⟫_ℝ) i + gX i = _
  rw [hlin]
  have hfit : ridgeProjMatrix X mu *ᵥ (y - gX) + gX =
      ridgeProjMatrix X mu *ᵥ y + ridgeCompMatrix X mu *ᵥ gX := by
    rw [Matrix.mulVec_sub, ridgeCompMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hfit_i := congrFun hfit i
  change (ridgeProjMatrix X mu *ᵥ (y - gX)) i + gX i = _ at hfit_i
  rw [hfit_i]
  have hgX : gX = (kernelMatrix H X * (ridgeCompMatrix X mu * kernelMatrix H X + lam • 1)⁻¹ *
      ridgeCompMatrix X mu) *ᵥ y := akrrRidgeG_apply_sample H hn X y mu lam
  rw [Matrix.add_mulVec, hgX, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem norm_sq_akrrRidgeG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ) :
    ‖akrrRidgeG H X y mu lam‖ ^ 2 =
      akrrRidgeBeta H X y mu lam ⬝ᵥ (kernelMatrix H X *ᵥ akrrRidgeBeta H X y mu lam) :=
  norm_sq_kernelLinComb_scaled H hn X (akrrRidgeBeta H X y mu lam)

/-- Exact quadratic excess identity for `akrrRidgeBetaObj`. -/
theorem akrrRidgeBetaObj_add_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) (δ : Fin n → ℝ) :
    akrrRidgeBetaObj H X y mu lam (akrrRidgeBeta H X y mu lam + δ) =
      akrrRidgeBetaObj H X y mu lam (akrrRidgeBeta H X y mu lam) +
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ
            (Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ δ))) i ^ 2 +
          lam * (δ ⬝ᵥ (kernelMatrix H X *ᵥ δ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  set w₀ := akrrRidgeBeta H X y mu lam
  set K := kernelMatrix H X
  set Q := ridgeCompMatrix X mu
  set S := Matrix.posSemidefRpow (1 / 2) Q
  have hQ_psd : Q.PosSemidef := ridgeCompMatrix_posSemidef X hn hmu
  have hST : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (1 / 2) Q).eq
  have hSS : S * S = Q := by
    calc S * S = Matrix.posSemidefRpow (1 / 2 + 1 / 2) Q :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hQ_psd (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 Q := by norm_num
      _ = Q := Matrix.posSemidefRpow_one hQ_psd.isHermitian
  let A := Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  let _ : Invertible A :=
    (isUnit_ridgeCompMatrix_mul_kernelMatrix_add_smul H hn X hmu hlam).invertible
  have hsys : A *ᵥ (Real.sqrt (n : ℝ) • w₀) = Q *ᵥ y := by
    rw [show w₀ = akrrRidgeBeta H X y mu lam from rfl, akrrRidgeBeta_def, smul_smul,
      mul_inv_cancel₀ hsr, one_smul, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
  let r₀ := S *ᵥ (y - Real.sqrt (n : ℝ) • (K *ᵥ w₀))
  let u := S *ᵥ (Real.sqrt (n : ℝ) • (K *ᵥ δ))
  have hSr₀ : S *ᵥ r₀ = (lam * Real.sqrt (n : ℝ)) • w₀ := by
    dsimp only [r₀]
    rw [Matrix.mulVec_mulVec, hSS]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsys
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
      mul_smul]
    exact (eq_sub_of_add_eq' hsys).symm
  have hdiff : S *ᵥ (y - Real.sqrt (n : ℝ) • (K *ᵥ (w₀ + δ))) = r₀ - u := by
    dsimp only [r₀, u]
    rw [Matrix.mulVec_add, smul_add, sub_add_eq_sub_sub, Matrix.mulVec_sub]
  have hsum_sq : ∑ i : Fin n, (r₀ i - u i) ^ 2 =
      (∑ i : Fin n, r₀ i ^ 2) + (∑ i : Fin n, u i ^ 2) - 2 * (r₀ ⬝ᵥ u) := by
    have hpt : ∀ i : Fin n, (r₀ i - u i) ^ 2 = r₀ i ^ 2 + u i ^ 2 - 2 * (r₀ i * u i) :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
  have hcross : (n : ℝ)⁻¹ * (r₀ ⬝ᵥ u) = lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by
    calc (n : ℝ)⁻¹ * (r₀ ⬝ᵥ u)
        = (n : ℝ)⁻¹ * (r₀ ⬝ᵥ (S *ᵥ (Real.sqrt (n : ℝ) • (K *ᵥ δ)))) := rfl
      _ = (n : ℝ)⁻¹ * ((Sᵀ *ᵥ r₀) ⬝ᵥ (Real.sqrt (n : ℝ) • (K *ᵥ δ))) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (n : ℝ)⁻¹ * (((lam * Real.sqrt (n : ℝ)) • w₀) ⬝ᵥ
            (Real.sqrt (n : ℝ) • (K *ᵥ δ))) := by rw [hST, hSr₀]
      _ = ((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * lam) *
            (w₀ ⬝ᵥ (K *ᵥ δ)) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
      _ = lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by
          rw [Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hcross2 : (n : ℝ)⁻¹ * (2 * (r₀ ⬝ᵥ u)) = 2 * lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by
    linarith [hcross]
  have hKsym : δ ⬝ᵥ (K *ᵥ w₀) = w₀ ⬝ᵥ (K *ᵥ δ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (kernelMatrix_isSymm H X).eq,
      dotProduct_comm]
  have hquadK : (w₀ + δ) ⬝ᵥ (K *ᵥ (w₀ + δ)) =
      w₀ ⬝ᵥ (K *ᵥ w₀) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) + δ ⬝ᵥ (K *ᵥ δ) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hKsym]
    ring
  rw [akrrRidgeBetaObj_def, akrrRidgeBetaObj_def, hdiff]
  change ((n : ℝ)⁻¹ * ∑ i : Fin n, (r₀ i - u i) ^ 2) +
      lam * ((w₀ + δ) ⬝ᵥ (K *ᵥ (w₀ + δ))) = _
  rw [hsum_sq, hquadK, mul_sub, mul_add, hcross2]
  ring

/-- Global optimality of `akrrRidgeBeta` for `akrrRidgeBetaObj`. -/
theorem isMinOn_akrrRidgeBetaObj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    IsMinOn (akrrRidgeBetaObj H X y mu lam) Set.univ (akrrRidgeBeta H X y mu lam) := by
  intro w _
  have heq : w = akrrRidgeBeta H X y mu lam + (w - akrrRidgeBeta H X y mu lam) :=
    (add_sub_cancel _ _).symm
  change akrrRidgeBetaObj H X y mu lam (akrrRidgeBeta H X y mu lam) ≤
    akrrRidgeBetaObj H X y mu lam w
  rw [heq, akrrRidgeBetaObj_add_eq H hn X y hmu hlam (w - akrrRidgeBeta H X y mu lam)]
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (Matrix.posSemidefRpow (1 / 2) (ridgeCompMatrix X mu) *ᵥ
        (Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ (w - akrrRidgeBeta H X y mu lam)))) i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * ((w - akrrRidgeBeta H X y mu lam) ⬝ᵥ
      (kernelMatrix H X *ᵥ (w - akrrRidgeBeta H X y mu lam))) := by
    refine mul_nonneg hlam.le ?_
    simpa only [star_trivial] using
      (kernelMatrix_posSemidef H X).dotProduct_mulVec_nonneg (w - akrrRidgeBeta H X y mu lam)
  linarith

theorem akrrRidgeReducedObjective_kernelLinComb_scaled (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (mu lam : ℝ) (w : Fin n → ℝ) :
    akrrRidgeReducedObjective H X y mu lam
        (RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • w)) =
      akrrRidgeBetaObj H X y mu lam w := by
  rw [akrrRidgeReducedObjective_def, akrrRidgeBetaObj_def,
    kernelLinComb_scaled_apply_sample H hn X w, norm_sq_kernelLinComb_scaled H hn X w]

/-- **Lemma (`lem_ridge`)**: `akrrRidgeG H X y mu lam` globally minimizes
`akrrRidgeReducedObjective H X y mu lam` over `H`. -/
theorem isMinOn_akrrRidgeReducedObjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳)
    (y : Fin n → ℝ) {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    IsMinOn (akrrRidgeReducedObjective H X y mu lam) Set.univ (akrrRidgeG H X y mu lam) := by
  intro g _
  change akrrRidgeReducedObjective H X y mu lam (akrrRidgeG H X y mu lam) ≤
    akrrRidgeReducedObjective H X y mu lam g
  obtain ⟨c, hc⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp (RKHS.sampleProj_mem X g)
  let w : Fin n → ℝ := Real.sqrt (n : ℝ) • c
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hc_eq : (Real.sqrt (n : ℝ))⁻¹ • w = c := by
    simp only [w, smul_smul, inv_mul_cancel₀ hsr, one_smul]
  have hgp_val : akrrRidgeReducedObjective H X y mu lam (RKHS.sampleProj H X g) =
      akrrRidgeBetaObj H X y mu lam w := by
    rw [← hc, ← hc_eq, akrrRidgeReducedObjective_kernelLinComb_scaled H hn X y mu lam w]
  have hgp_le : akrrRidgeReducedObjective H X y mu lam (RKHS.sampleProj H X g) ≤
      akrrRidgeReducedObjective H X y mu lam g := by
    rw [akrrRidgeReducedObjective_def, akrrRidgeReducedObjective_def]
    have hsam : (fun j : Fin n ↦ RKHS.sampleProj H X g (X j)) = fun j : Fin n ↦ g (X j) := by
      ext j; exact RKHS.sampleProj_apply_sample X g j
    rw [hsam]
    have hnorm : ‖RKHS.sampleProj H X g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le X g) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hlam.le)
  calc akrrRidgeReducedObjective H X y mu lam (akrrRidgeG H X y mu lam)
      = akrrRidgeBetaObj H X y mu lam (akrrRidgeBeta H X y mu lam) :=
        akrrRidgeReducedObjective_kernelLinComb_scaled H hn X y mu lam
          (akrrRidgeBeta H X y mu lam)
    _ ≤ akrrRidgeBetaObj H X y mu lam w :=
        isMinOn_akrrRidgeBetaObj H hn X y hmu hlam (Set.mem_univ w)
    _ = akrrRidgeReducedObjective H X y mu lam (RKHS.sampleProj H X g) := hgp_val.symm
    _ ≤ akrrRidgeReducedObjective H X y mu lam g := hgp_le

/-- Joint global optimality (`\eqref{def_method_ridge}`): `(akrrRidgeAlpha, akrrRidgeG)` globally
minimizes `akrrRidgeObjective H X y mu lam` over `(α, g) : EuclideanSpace ℝ (Fin d) × H`
without any rank assumption on `X`. -/
theorem isMinOn_akrrRidgeObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ)
    {mu lam : ℝ} (hmu : 0 < mu) (hlam : 0 < lam) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × H ↦ akrrRidgeObjective H X y mu lam p.1 p.2)
      Set.univ (akrrRidgeAlpha H X y mu lam, akrrRidgeG H X y mu lam) := by
  rintro ⟨α, g⟩ _
  change akrrRidgeObjective H X y mu lam (akrrRidgeAlpha H X y mu lam)
      (akrrRidgeG H X y mu lam) ≤
    akrrRidgeObjective H X y mu lam α g
  calc akrrRidgeObjective H X y mu lam (akrrRidgeAlpha H X y mu lam) (akrrRidgeG H X y mu lam)
      = akrrRidgeReducedObjective H X y mu lam (akrrRidgeG H X y mu lam) :=
        akrrRidgeObjective_akrrRidgeProfileAlpha H hn X y hmu lam (akrrRidgeG H X y mu lam)
    _ ≤ akrrRidgeReducedObjective H X y mu lam g :=
        isMinOn_akrrRidgeReducedObjective H hn X y hmu hlam (Set.mem_univ g)
    _ ≤ akrrRidgeObjective H X y mu lam α g :=
        akrrRidgeReducedObjective_le_akrrRidgeObjective H hn X y hmu lam α g

end RidgeAKRR

end Papers.arxiv_2605_11806
