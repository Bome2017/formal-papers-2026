module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.Algorithm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# DASSP Convergence Assumptions, Weyl Eigengap Persistence, and Descent Lemmas

Formalization in Lean 4 under standard Lean axioms of the convergence assumptions, Weyl
perturbation eigengap persistence, $X$-step and $Y$-step descent inequalities, pre-surrogate
sequence, and dual compensation inequality from `arXiv:2608.05682`.

## Main declarations

- **Convergence assumptions & Weyl perturbation**: `HasDASSPAssumptions`,
  `eigengap_symmProjector_eq_one`, `eigengap_ge_one_sub_two_mul_spectralNorm`,
  `eigengap_spectralTargetMatrix_ge`, `eigengap_spectralTargetMatrix_pos`,
  `exists_eigengap_pos_near_projector`.
- **Descent & pre-surrogate inequalities**: `dampedAugLagrangian_xStep_sub_le_of_isDASSPSequence`,
  `dampedAugLagrangian_yStep_sub_le`, `dampedAugLagrangian_yStep_sub_le_of_isDASSPSequence`,
  `preSurrogate`, `preSurrogate_succ_sub_le`, `dual_diff_compensation_le`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`), Section `\label{sec:convergence
analysis}`: `\label{assumption}`, `\label{lemma:decrease in X step}`,
`\label{lemma:decrease in Y step}`, `\label{eqn:pre-surrogate sequence}`,
`\label{lemma:warm-up Lyapunov}`, `\label{lemma:compensation inequality}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2608_05682

/-! ### 1. Convergence Assumptions and Weyl Eigengap Perturbation -/

section AssumptionsAndWeyl

variable {n p : ℕ}

/-- Standing convergence assumptions for the DASSP algorithm:
damping `δ ∈ (0, 1)`, Lyapunov weight `c > 2 (1 - δ) (2 - δ) / δ`, `L`-smoothness of `f` (`L > 0`),
uniform eigengap `γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))` (`γ > 0`), penalty
`β > 2 (L + 1)`, constant stepsize `η ∈ (0, 2 / (β + L))`, and under-relaxation
`τ ∈ (0, (δ / (2 c)) min ((1 / η - (β + L) / 2) / β, γ / n))`. -/
def HasDASSPAssumptions (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ η L γ c : ℝ)
    (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) : Prop :=
  0 < δ ∧ δ < 1 ∧ 2 * (1 - δ) * (2 - δ) / δ < c ∧
    0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
    0 < γ ∧ (∀ k : ℕ, γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))) ∧
    2 * (L + 1) < β ∧ 0 < η ∧ η < 2 / (β + L) ∧
    0 < τ ∧ τ < (δ / (2 * c)) * min ((1 / η - (β + L) / 2) / β) (γ / (n : ℝ))

/-- Definitional expansion of `HasDASSPAssumptions`. -/
theorem hasDASSPAssumptions_def (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ η L γ c : ℝ)
    (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) :
    HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ = (
      0 < δ ∧ δ < 1 ∧ 2 * (1 - δ) * (2 - δ) / δ < c ∧
      0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
      0 < γ ∧ (∀ k : ℕ, γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))) ∧
      2 * (L + 1) < β ∧ 0 < η ∧ η < 2 / (β + L) ∧
      0 < τ ∧ τ < (δ / (2 * c)) * min ((1 / η - (β + L) / 2) / β) (γ / (n : ℝ))) := rfl

/-- Equivalence characterization of `HasDASSPAssumptions`. -/
@[simp, grind =] theorem hasDASSPAssumptions_iff (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (β τ δ η L γ c : ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) :
    HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ ↔
      0 < δ ∧ δ < 1 ∧ 2 * (1 - δ) * (2 - δ) / δ < c ∧
      0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) ∧
      0 < γ ∧ (∀ k : ℕ, γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))) ∧
      2 * (L + 1) < β ∧ 0 < η ∧ η < 2 / (β + L) ∧
      0 < τ ∧ τ < (δ / (2 * c)) * min ((1 / η - (β + L) / 2) / β) (γ / (n : ℝ)) := Iff.rfl

namespace HasDASSPAssumptions

variable {f : Matrix.SymmFrobenius (Fin n) → ℝ} {β τ δ η L γ c : ℝ}
  {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}

theorem delta_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < δ := h.1
theorem delta_lt_one (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : δ < 1 := h.2.1
theorem c_gt (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    2 * (1 - δ) * (2 - δ) / δ < c := h.2.2.1
theorem c_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < c :=
  lt_trans (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr h.delta_lt_one))
    (by linarith [h.delta_lt_one])) h.delta_pos) h.c_gt
theorem L_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < L := h.2.2.2.1
theorem hasLipschitzGrad (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    TauCeti.HasLipschitzGrad L f (gradient f) := h.2.2.2.2.1
theorem gamma_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < γ := h.2.2.2.2.2.1
theorem eigengap_le (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) (k : ℕ) :
    γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k)) := h.2.2.2.2.2.2.1 k
theorem beta_gt (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 2 * (L + 1) < β :=
  h.2.2.2.2.2.2.2.1
theorem beta_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < β := by
  linarith [h.L_pos, h.beta_gt]
theorem eta_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < η :=
  h.2.2.2.2.2.2.2.2.1
theorem eta_lt (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : η < 2 / (β + L) :=
  h.2.2.2.2.2.2.2.2.2.1
theorem tau_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < τ :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem tau_lt (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    τ < (δ / (2 * c)) * min ((1 / η - (β + L) / 2) / β) (γ / (n : ℝ)) :=
  h.2.2.2.2.2.2.2.2.2.2.2
theorem p_pos_and_lt_n (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < p ∧ p < n := by
  by_contra hnot
  have h0 : eigengap p (spectralTargetMatrix β δ (Y 0) (Λ 0)) = 0 := by
    rw [eigengap_def, dite_eq_right_of_eq_false (eq_false hnot)]
  linarith [h.gamma_pos, h.eigengap_le 0]
theorem p_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < p := h.p_pos_and_lt_n.1
theorem p_lt_n (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : p < n := h.p_pos_and_lt_n.2
theorem card_pos (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < n :=
  h.p_pos.trans h.p_lt_n
theorem pos_sub_eta_beta_L (h : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    0 < 1 / η - (β + L) / 2 := by
  have h1 : η * (β + L) < 2 := (lt_div_iff₀ (add_pos h.beta_pos h.L_pos)).mp h.eta_lt
  have h2 : (β + L) / 2 < 1 / η := (lt_div_iff₀ h.eta_pos).mpr (by linarith)
  linarith
end HasDASSPAssumptions

private lemma eigenvalues₀_symmProjector_eq_zero_or_one
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (i : Fin (Fintype.card (Fin n))) :
    (symmProjector X_bar).isHermitian_toMatrix.eigenvalues₀ i = 0 ∨
      (symmProjector X_bar).isHermitian_toMatrix.eigenvalues₀ i = 1 := by
  classical
  let hP := (symmProjector X_bar).isHermitian_toMatrix
  let j : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) i
  let v : EuclideanSpace ℝ (Fin n) := hP.eigenvectorBasis j
  have hPv : (symmProjector X_bar).toMatrix *ᵥ v.ofLp = hP.eigenvalues₀ i • v.ofLp := by
    have h := hP.mulVec_eigenvectorBasis j; rwa [hP.eigenvalues_apply_equivOfCardEq i] at h
  have hPP : (symmProjector X_bar).toMatrix * (symmProjector X_bar).toMatrix =
      (symmProjector X_bar).toMatrix := by
    rw [toMatrix_symmProjector, ← Matrix.orthonormalProjMat_def,
      Matrix.orthonormalProjMat_mul_self hX]
  have hμ2 : (hP.eigenvalues₀ i * hP.eigenvalues₀ i) • v.ofLp = hP.eigenvalues₀ i • v.ofLp := by
    calc (hP.eigenvalues₀ i * hP.eigenvalues₀ i) • v.ofLp
        = hP.eigenvalues₀ i • ((symmProjector X_bar).toMatrix *ᵥ v.ofLp) := by
          rw [hPv, smul_smul]
      _ = (symmProjector X_bar).toMatrix *ᵥ (hP.eigenvalues₀ i • v.ofLp) :=
          (Matrix.mulVec_smul _ _ _).symm
      _ = ((symmProjector X_bar).toMatrix * (symmProjector X_bar).toMatrix) *ᵥ v.ofLp := by
          rw [← hPv, Matrix.mulVec_mulVec]
      _ = hP.eigenvalues₀ i • v.ofLp := by rw [hPP, hPv]
  have hv_ne : v.ofLp ≠ 0 := fun hv0 ↦ by
    have hn : ‖v‖ = 1 := hP.eigenvectorBasis.norm_eq_one j
    have hv0' : v = 0 := WithLp.ofLp_injective 2 hv0
    rw [hv0', norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨r, hr⟩ : ∃ r : Fin n, v.ofLp r ≠ 0 := by
    by_contra h0; push Not at h0; exact hv_ne (funext h0)
  have hquad : hP.eigenvalues₀ i * hP.eigenvalues₀ i = hP.eigenvalues₀ i := by
    have hcomp := congrFun hμ2 r; simp only [Pi.smul_apply, smul_eq_mul] at hcomp
    exact mul_right_cancel₀ hr hcomp
  rcases mul_eq_zero.mp (show hP.eigenvalues₀ i * (hP.eigenvalues₀ i - 1) = 0 by linarith) with
    h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma card_ones_eigenvalues₀_symmProjector
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
      (symmProjector X_bar).isHermitian_toMatrix.eigenvalues₀ j = 1).card = p := by
  classical
  let hP := (symmProjector X_bar).isHermitian_toMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have htr_eig : (symmProjector X_bar).toMatrix.trace = ∑ j : Fin n, hP.eigenvalues j := by
    conv_lhs => rw [hP.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal]; simp [RCLike.ofReal_real_eq_id]
  have htr_p : (symmProjector X_bar).toMatrix.trace = (p : ℝ) := by
    rw [toMatrix_symmProjector, ← Matrix.orthonormalProjMat_def,
      Matrix.trace_orthonormalProjMat hX, Fintype.card_fin]
  have hsum_eig : ∑ j : Fin (Fintype.card (Fin n)), hP.eigenvalues₀ j = (p : ℝ) := by
    rw [Fintype.sum_equiv e _ _ fun i ↦ (hP.eigenvalues_apply_equivOfCardEq i).symm,
      ← htr_eig, htr_p]
  let S := Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ hP.eigenvalues₀ j = 1
  have hsum : ∑ j, hP.eigenvalues₀ j =
      ∑ j ∈ S, hP.eigenvalues₀ j + ∑ j ∈ Finset.univ \ S, hP.eigenvalues₀ j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have h1 : ∑ j ∈ S, hP.eigenvalues₀ j = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have h0 : ∑ j ∈ Finset.univ \ S, hP.eigenvalues₀ j = 0 := Finset.sum_eq_zero fun j hj ↦
    (eigenvalues₀_symmProjector_eq_zero_or_one hX j).resolve_right fun h1 ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
  exact Nat.cast_injective (by linarith : (S.card : ℝ) = (p : ℝ))

private lemma eigenvalues₀_symmProjector_lt {X_bar : Matrix (Fin n) (Fin p) ℝ}
    (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    {i : Fin (Fintype.card (Fin n))} (hi : (i : ℕ) < p) :
    (symmProjector X_bar).isHermitian_toMatrix.eigenvalues₀ i = 1 := by
  classical
  let hP := (symmProjector X_bar).isHermitian_toMatrix
  let S := Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ hP.eigenvalues₀ j = 1
  have hS_nat : S.card = p := card_ones_eigenvalues₀_symmProjector hX
  refine (eigenvalues₀_symmProjector_eq_zero_or_one hX i).resolve_left fun h0 ↦ ?_
  have hsub : S ⊆ Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) < (i : ℕ) :=
    fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hle; push Not at hle
      linarith [hP.eigenvalues₀_antitone (show i ≤ j from hle), hj.2, h0]
  let f : {j : Fin (Fintype.card (Fin n)) // (j : ℕ) < (i : ℕ)} → Fin (i : ℕ) :=
    fun j ↦ ⟨j.1.val, j.2⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))
  have hle1 := Finset.card_le_card hsub
  have hle2 : (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
      (j : ℕ) < (i : ℕ)).card ≤ (i : ℕ) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_le_of_injective f hinj).trans_eq (Fintype.card_fin _)
  omega

private lemma eigenvalues₀_symmProjector_ge {X_bar : Matrix (Fin n) (Fin p) ℝ}
    (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    {i : Fin (Fintype.card (Fin n))} (hi : p ≤ (i : ℕ)) :
    (symmProjector X_bar).isHermitian_toMatrix.eigenvalues₀ i = 0 := by
  classical
  let hP := (symmProjector X_bar).isHermitian_toMatrix
  let S := Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ hP.eigenvalues₀ j = 1
  have hS_nat : S.card = p := card_ones_eigenvalues₀_symmProjector hX
  refine (eigenvalues₀_symmProjector_eq_zero_or_one hX i).resolve_right fun h1 ↦ ?_
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ (j : ℕ) ≤ (i : ℕ)) ⊆ S :=
    fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ j, ?_⟩
      have hge : 1 ≤ hP.eigenvalues₀ j := h1 ▸ hP.eigenvalues₀_antitone (show j ≤ i from hj.2)
      exact (eigenvalues₀_symmProjector_eq_zero_or_one hX j).resolve_left (by linarith)
  let g : Fin ((i : ℕ) + 1) → {j : Fin (Fintype.card (Fin n)) // (j : ℕ) ≤ (i : ℕ)} :=
    fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩, Nat.le_of_lt_succ k.isLt⟩
  have hinj : Function.Injective g := fun a b hab ↦ Fin.ext (congrArg (fun x ↦ x.1.val) hab)
  have hle1 := Finset.card_le_card hsub
  have hle2 : (i : ℕ) + 1 ≤ (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦
      (j : ℕ) ≤ (i : ℕ)).card := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_fin ((i : ℕ) + 1)).symm.trans_le (Fintype.card_le_of_injective g hinj)
  omega

/-- Exact eigengap of an orthogonal projector `symmProjector X_bar` (`0 < p < n`):
`eigengap p (symmProjector X_bar) = 1`. -/
theorem eigengap_symmProjector_eq_one (hp : 0 < p) (hpn : p < n)
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) :
    eigengap p (symmProjector X_bar) = 1 := by
  rw [eigengap_eq_of_pos_of_lt hp hpn,
    eigenvalues₀_symmProjector_lt hX (by simp; omega),
    eigenvalues₀_symmProjector_ge hX (by simp), sub_zero]

/-- Weyl perturbation lower bound for the `p`-th eigengap around an orthogonal projector:
`1 - 2 * spectralNorm (A - symmProjector X_bar).toMatrix ≤ eigengap p A`. -/
theorem eigengap_ge_one_sub_two_mul_spectralNorm (hp : 0 < p) (hpn : p < n)
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (A : Matrix.SymmFrobenius (Fin n)) :
    1 - 2 * Matrix.spectralNorm (A - symmProjector X_bar).toMatrix ≤ eigengap p A := by
  let P := symmProjector X_bar
  let i1 : Fin (Fintype.card (Fin n)) := ⟨p - 1, by simp; omega⟩
  let i2 : Fin (Fintype.card (Fin n)) := ⟨p, by simp; omega⟩
  have h1 := A.isHermitian_toMatrix.abs_eigenvalues₀_sub_le_norm P.isHermitian_toMatrix i1
  have h2 := A.isHermitian_toMatrix.abs_eigenvalues₀_sub_le_norm P.isHermitian_toMatrix i2
  rw [← map_sub, ← Matrix.spectralNorm_eq_l2OpNorm] at h1 h2
  have h1' := (abs_le.mp h1).1; have h2' := (abs_le.mp h2).2
  have hP1 : P.isHermitian_toMatrix.eigenvalues₀ i1 = 1 :=
    eigenvalues₀_symmProjector_lt hX (by simp [i1]; omega)
  have hP2 : P.isHermitian_toMatrix.eigenvalues₀ i2 = 0 :=
    eigenvalues₀_symmProjector_ge hX (by simp [i2])
  rw [eigengap_eq_of_pos_of_lt hp hpn]
  change 1 - 2 * Matrix.spectralNorm (A - P).toMatrix ≤
    A.isHermitian_toMatrix.eigenvalues₀ i1 - A.isHermitian_toMatrix.eigenvalues₀ i2
  linarith

/-- Frobenius-norm Weyl lower bound for `eigengap p (spectralTargetMatrix β δ Y Λ)` around
`symmProjector X_bar`: `1 - 2 * ‖spectralTargetMatrix β δ Y Λ - symmProjector X_bar‖ ≤ eigengap`. -/
theorem eigengap_spectralTargetMatrix_ge (hp : 0 < p) (hpn : p < n)
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (β δ : ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    1 - 2 * ‖spectralTargetMatrix β δ Y Λ - symmProjector X_bar‖ ≤
      eigengap p (spectralTargetMatrix β δ Y Λ) := by
  have hspec := eigengap_ge_one_sub_two_mul_spectralNorm hp hpn hX (spectralTargetMatrix β δ Y Λ)
  have hle : Matrix.spectralNorm (spectralTargetMatrix β δ Y Λ - symmProjector X_bar).toMatrix ≤
      ‖spectralTargetMatrix β δ Y Λ - symmProjector X_bar‖ :=
    Matrix.spectralNorm_le_frobenius_norm _
  linarith

/-- Positivity of the eigengap near a projector `symmProjector X_bar` when
`‖Y - symmProjector X_bar‖ < 1 / 4` and `4 * |1 - δ| * ‖Λ‖ < β`. -/
theorem eigengap_spectralTargetMatrix_pos (hp : 0 < p) (hpn : p < n)
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    {β δ : ℝ} {Y Λ : Matrix.SymmFrobenius (Fin n)}
    (hY : ‖Y - symmProjector X_bar‖ < 1 / 4) (hβ : 4 * |1 - δ| * ‖Λ‖ < β) :
    0 < eigengap p (spectralTargetMatrix β δ Y Λ) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  have hdiff : spectralTargetMatrix β δ Y Λ - symmProjector X_bar =
      (Y - symmProjector X_bar) + ((1 - δ) / β) • Λ := by
    rw [spectralTargetMatrix_apply]; abel
  have hnorm : ‖spectralTargetMatrix β δ Y Λ - symmProjector X_bar‖ ≤
      ‖Y - symmProjector X_bar‖ + (|1 - δ| / β) * ‖Λ‖ := by
    rw [hdiff]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hβ_pos]
  have hterm2 : (|1 - δ| / β) * ‖Λ‖ < 1 / 4 := by
    calc (|1 - δ| / β) * ‖Λ‖ = (|1 - δ| * ‖Λ‖) / β := by ring
      _ < 1 / 4 := (div_lt_iff₀ hβ_pos).mpr (by linarith)
  linarith [eigengap_spectralTargetMatrix_ge hp hpn hX β δ Y Λ]

/-- Uniform eigengap persistence near `(symmProjector X_bar, Λ_bar)` when
`4 * |1 - δ| * (‖Λ_bar‖ + 1) < β`: there exists `γ > 0` bounding
`eigengap p (spectralTargetMatrix β δ Y Λ)` below for all `(Y, Λ)` satisfying
`‖Y - symmProjector X_bar‖ ≤ 1 / 4` and `‖Λ - Λ_bar‖ ≤ 1`. -/
theorem exists_eigengap_pos_near_projector (hp : 0 < p) (hpn : p < n)
    {X_bar : Matrix (Fin n) (Fin p) ℝ} (hX : X_bar ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p))
    (Λ_bar : Matrix.SymmFrobenius (Fin n)) {β δ : ℝ}
    (hβ : 4 * |1 - δ| * (‖Λ_bar‖ + 1) < β) :
    ∃ γ > 0, ∀ {Y Λ : Matrix.SymmFrobenius (Fin n)},
      ‖Y - symmProjector X_bar‖ ≤ 1 / 4 → ‖Λ - Λ_bar‖ ≤ 1 →
        γ ≤ eigengap p (spectralTargetMatrix β δ Y Λ) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  refine ⟨1 / 2 - 2 * |1 - δ| * (‖Λ_bar‖ + 1) / β, ?_, fun {Y Λ} hY hΛ ↦ ?_⟩
  · have hlt : 2 * |1 - δ| * (‖Λ_bar‖ + 1) / β < 1 / 2 := (div_lt_iff₀ hβ_pos).mpr (by linarith)
    linarith
  · have hΛ_bd : ‖Λ‖ ≤ ‖Λ_bar‖ + 1 := by
      calc ‖Λ‖ = ‖(Λ - Λ_bar) + Λ_bar‖ := by congr 1; abel
        _ ≤ ‖Λ - Λ_bar‖ + ‖Λ_bar‖ := norm_add_le _ _
        _ ≤ 1 + ‖Λ_bar‖ := add_le_add hΛ le_rfl
        _ = ‖Λ_bar‖ + 1 := add_comm _ _
    have hdiff : spectralTargetMatrix β δ Y Λ - symmProjector X_bar =
        (Y - symmProjector X_bar) + ((1 - δ) / β) • Λ := by
      rw [spectralTargetMatrix_apply]; abel
    have hnorm : ‖spectralTargetMatrix β δ Y Λ - symmProjector X_bar‖ ≤
        1 / 4 + |1 - δ| * (‖Λ_bar‖ + 1) / β := by
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add hY ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hβ_pos]
      calc |1 - δ| / β * ‖Λ‖ ≤ |1 - δ| / β * (‖Λ_bar‖ + 1) :=
            mul_le_mul_of_nonneg_left hΛ_bd (div_nonneg (abs_nonneg _) hβ_pos.le)
        _ = |1 - δ| * (‖Λ_bar‖ + 1) / β := by ring
    have hge := eigengap_spectralTargetMatrix_ge hp hpn hX β δ Y Λ
    have h2 : 2 * (|1 - δ| * (‖Λ_bar‖ + 1) / β) = 2 * |1 - δ| * (‖Λ_bar‖ + 1) / β := by ring
    linarith

end AssumptionsAndWeyl

/-! ### 2. Descent Lemmas and Pre-Surrogate Sequence -/

section DescentAndPreSurrogate

variable {n p m : ℕ}

/-- Descent of `dampedAugLagrangian` along the `X`-step of a DASSP sequence. -/
theorem dampedAugLagrangian_xStep_sub_le_of_isDASSPSequence
    {f : Matrix.SymmFrobenius (Fin n) → ℝ} {W : Fin m → Matrix.SymmFrobenius (Fin n)}
    {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ} {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)}
    {X : ℕ → Matrix (Fin n) (Fin p) ℝ} {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ) (hβ : 0 < β) {γ : ℝ} (hγ : 0 ≤ γ)
    (k : ℕ) (hgap : γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))) :
    dampedAugLagrangian f β δ (X (k + 1)) (Y k) (Λ k) -
      dampedAugLagrangian f β δ (X k) (Y k) (Λ k) ≤
      -(β * γ / (n : ℝ)) * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 :=
  (dampedAugLagrangian_xStep_sub_le f hβ δ (Y k) (Λ k) (hseq.2.2.2.1 k) (hseq.x_mem_stiefel k)
    hγ hgap).2

/-- Descent of `dampedAugLagrangian` on a projected-gradient `yStep` for `0 ≤ β`, `L`-smooth `f`,
and `0 < η`. -/
theorem dampedAugLagrangian_yStep_sub_le {f : Matrix.SymmFrobenius (Fin n) → ℝ} {L β : ℝ}
    (hβ : 0 ≤ β) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (X_next : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    dampedAugLagrangian f β δ X_next (yStep f W β δ η X_next Y Λ) Λ -
      dampedAugLagrangian f β δ X_next Y Λ ≤
      -(1 / η - (β + L) / 2) * ‖yStep f W β δ η X_next Y Λ - Y‖ ^ 2 := by
  have hLip := hasLipschitzGrad_dampedAugLagrangian_y hβ δ X_next Λ hf
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq Y (yStep f W β δ η X_next Y Λ)
  let G := projectedGrad f W β δ X_next Y Λ
  have hsub : yStep f W β δ η X_next Y Λ - Y = -(η • G) := yStep_sub_eq f W β δ η X_next Y Λ
  have hnorm : ‖yStep f W β δ η X_next Y Λ - Y‖ ^ 2 = η ^ 2 * ‖G‖ ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
  have hinner : inner ℝ (augLagrangianGradY f β δ X_next Y Λ) (yStep f W β δ η X_next Y Λ - Y) =
      -(1 / η) * ‖yStep f W β δ η X_next Y Λ - Y‖ ^ 2 := by
    rw [hnorm, hsub, inner_neg_right, real_inner_smul_right,
      inner_augLagrangianGradY_projectedGrad f W β δ X_next Y Λ]
    change -(η * ‖G‖ ^ 2) = -(1 / η) * (η ^ 2 * ‖G‖ ^ 2)
    field_simp [hη.ne']
  linarith

/-- Descent of `dampedAugLagrangian` along the `Y`-step of a DASSP sequence. -/
theorem dampedAugLagrangian_yStep_sub_le_of_isDASSPSequence
    {f : Matrix.SymmFrobenius (Fin n) → ℝ} {L β : ℝ} (hβ : 0 ≤ β)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ) (k : ℕ) (hη : 0 < η k) :
    dampedAugLagrangian f β δ (X (k + 1)) (Y (k + 1)) (Λ k) -
      dampedAugLagrangian f β δ (X (k + 1)) (Y k) (Λ k) ≤
      -(1 / η k - (β + L) / 2) * ‖Y (k + 1) - Y k‖ ^ 2 := by
  rw [hseq.2.2.2.2.1 k]
  exact dampedAugLagrangian_yStep_sub_le hβ hf W δ hη (X (k + 1)) (Y k) (Λ k)

/-- Pre-surrogate sequence $T_k = \mathcal{L}_{\beta, \delta}(X, Y, \Lambda) -
\frac{\delta(1 - \delta)}{2 \tau \beta} \|\Lambda\|_{\mathrm{F}}^2$. -/
def preSurrogate (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  dampedAugLagrangian f β δ X Y Λ - (δ * (1 - δ) / (2 * τ * β)) * ‖Λ‖ ^ 2

/-- Definitional expansion of `preSurrogate`. -/
theorem preSurrogate_def (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    preSurrogate f β τ δ X Y Λ =
      dampedAugLagrangian f β δ X Y Λ - (δ * (1 - δ) / (2 * τ * β)) * ‖Λ‖ ^ 2 := rfl

/-- Evaluation formula for `preSurrogate`. -/
@[simp, grind =] theorem preSurrogate_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y Λ : Matrix.SymmFrobenius (Fin n)) :
    preSurrogate f β τ δ X Y Λ =
      dampedAugLagrangian f β δ X Y Λ - (δ * (1 - δ) / (2 * τ * β)) * ‖Λ‖ ^ 2 := rfl

/-- Warm-up descent inequality for `preSurrogate` along one DASSP iteration. -/
theorem preSurrogate_succ_sub_le {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ η L γ : ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hβ : 0 < β) (hτ : τ ≠ 0) (hη : 0 < η)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hγ : 0 ≤ γ) (k : ℕ)
    (hgap : γ ≤ eigengap p (spectralTargetMatrix β δ (Y k) (Λ k))) :
    preSurrogate f β τ δ (X (k + 1)) (Y (k + 1)) (Λ (k + 1)) -
      preSurrogate f β τ δ (X k) (Y k) (Λ k) ≤
      -(1 / η - (β + L) / 2) * ‖Y (k + 1) - Y k‖ ^ 2 -
      (β * γ / (n : ℝ)) * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 +
      ((1 - δ) * (1 - δ / 2) / (τ * β)) * ‖Λ (k + 1) - Λ k‖ ^ 2 := by
  have hx := dampedAugLagrangian_xStep_sub_le_of_isDASSPSequence hseq hβ hγ k hgap
  have hy := dampedAugLagrangian_yStep_sub_le_of_isDASSPSequence hβ.le hf hseq k hη
  have hd := dampedAugLagrangian_sub_dual f β δ (X (k + 1)) (Y (k + 1)) (Λ (k + 1)) (Λ k)
  rw [hseq.alignmentResidual_succ_eq hτ hβ.ne' k, real_inner_smul_right] at hd
  have hdual_alg : (1 - δ) * ((τ * β)⁻¹ *
        inner ℝ (Λ (k + 1) - Λ k) (Λ (k + 1) - (1 - δ) • Λ k)) -
      ((δ * (1 - δ) / (2 * τ * β)) * ‖Λ (k + 1)‖ ^ 2 -
        (δ * (1 - δ) / (2 * τ * β)) * ‖Λ k‖ ^ 2) =
      ((1 - δ) * (1 - δ / 2) / (τ * β)) * ‖Λ (k + 1) - Λ k‖ ^ 2 := by
    have hns := norm_sub_sq_real (Λ (k + 1)) (Λ k)
    have hri1 : inner ℝ (Λ (k + 1) - Λ k) (Λ (k + 1) - (1 - δ) • Λ k) =
        ‖Λ (k + 1)‖ ^ 2 - (2 - δ) * inner ℝ (Λ (k + 1)) (Λ k) + (1 - δ) * ‖Λ k‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (Λ k) (Λ (k + 1))]
      ring
    rw [hri1, hns]; field_simp [hτ, hβ.ne']; ring
  simp only [preSurrogate_apply]; linarith [hx, hy, hd, hdual_alg]

/-- Compensation inequality bounding `‖Λ (k + 1) - Λ k‖ ^ 2` by the prior dual difference and
primal displacement norms. -/
theorem dual_diff_compensation_le {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {W : Fin m → Matrix.SymmFrobenius (Fin n)} {b : Fin m → ℝ} {β τ δ : ℝ} {η : ℕ → ℝ}
    {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)} {X : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hseq : IsDASSPSequence f W b β τ δ η Y_init Λ₀ X Y Λ)
    (hβ : 0 < β) (hτ : 0 < τ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {ε_X ε_Y : ℝ} (hεX : 0 < ε_X) (hεY : 0 < ε_Y) {k : ℕ} (hk : 1 ≤ k) :
    ((1 - δ) / (2 * τ * β)) * ‖Λ (k + 1) - Λ k‖ ^ 2 ≤
      ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 -
      (δ / (2 * τ * β) - 1 / (2 * ε_Y) - 1 / (2 * ε_X)) * ‖Λ (k + 1) - Λ k‖ ^ 2 +
      (ε_Y / 2) * ‖Y (k + 1) - Y k‖ ^ 2 +
      (ε_X / 2) * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk
  have hr' : r = k - 1 := by omega
  subst hr'
  have hres_diff : alignmentResidual (X (k + 1)) (Y (k + 1)) - alignmentResidual (X k) (Y k) =
      (τ * β)⁻¹ • ((Λ (k + 1) - Λ k) - (1 - δ) • (Λ k - Λ (k - 1))) := by
    have hk1 := hseq.alignmentResidual_succ_eq hτ.ne' hβ.ne' k
    have hk0 := hseq.alignmentResidual_succ_eq hτ.ne' hβ.ne' (k - 1)
    rw [← hr] at hk0; rw [hk1, hk0, ← smul_sub]; congr 1; rw [smul_sub]; abel
  let dΛ₁ := Λ (k + 1) - Λ k
  let dΛ₀ := Λ k - Λ (k - 1)
  have h2tb_pos : 0 < 2 * τ * β := by positivity
  have hsq_id : 2 * inner ℝ dΛ₁ (dΛ₁ - (1 - δ) • dΛ₀) =
      ‖dΛ₁ - (1 - δ) • dΛ₀‖ ^ 2 + ‖dΛ₁‖ ^ 2 - (1 - δ) ^ 2 * ‖dΛ₀‖ ^ 2 := by
    have hns := norm_sub_sq_real dΛ₁ ((1 - δ) • dΛ₀)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ1), mul_pow] at hns
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; linarith
  have hbase : ((1 - δ) / (2 * τ * β)) * ‖dΛ₁‖ ^ 2 ≤
      ((1 - δ) ^ 2 / (2 * τ * β)) * ‖dΛ₀‖ ^ 2 +
        inner ℝ dΛ₁ (alignmentResidual (X (k + 1)) (Y (k + 1)) - alignmentResidual (X k) (Y k)) -
        (δ / (2 * τ * β)) * ‖dΛ₁‖ ^ 2 := by
    have hin : inner ℝ dΛ₁ (alignmentResidual (X (k + 1)) (Y (k + 1)) -
        alignmentResidual (X k) (Y k)) =
        (2 * τ * β)⁻¹ * (2 * inner ℝ dΛ₁ (dΛ₁ - (1 - δ) • dΛ₀)) := by
      rw [hres_diff, real_inner_smul_right]
      change (τ * β)⁻¹ * inner ℝ dΛ₁ (dΛ₁ - (1 - δ) • dΛ₀) = _
      field_simp [hτ.ne', hβ.ne']
    rw [hin, hsq_id]
    have hnn : 0 ≤ (2 * τ * β)⁻¹ * ‖dΛ₁ - (1 - δ) • dΛ₀‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr h2tb_pos.le) (sq_nonneg _)
    have hexp : ((1 - δ) ^ 2 / (2 * τ * β)) * ‖dΛ₀‖ ^ 2 +
        (2 * τ * β)⁻¹ * (‖dΛ₁ - (1 - δ) • dΛ₀‖ ^ 2 + ‖dΛ₁‖ ^ 2 - (1 - δ) ^ 2 * ‖dΛ₀‖ ^ 2) -
        (δ / (2 * τ * β)) * ‖dΛ₁‖ ^ 2 =
        ((1 - δ) / (2 * τ * β)) * ‖dΛ₁‖ ^ 2 + (2 * τ * β)⁻¹ * ‖dΛ₁ - (1 - δ) • dΛ₀‖ ^ 2 := by
      field_simp [hτ.ne', hβ.ne']; ring
    linarith
  have hmono : ((1 - δ) ^ 2 / (2 * τ * β)) * ‖dΛ₀‖ ^ 2 ≤ ((1 - δ) / (2 * τ * β)) * ‖dΛ₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by nlinarith [hδ0, sub_nonneg.mpr hδ1]) h2tb_pos.le) (sq_nonneg _)
  have hyoung : ∀ (ε : ℝ) (u v : Matrix.SymmFrobenius (Fin n)), 0 < ε →
      inner ℝ u v ≤ (ε / 2) * ‖v‖ ^ 2 + (1 / (2 * ε)) * ‖u‖ ^ 2 := fun ε u v hε ↦ by
    have h1 : 2 * ε * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ε ^ 2 * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u‖ - ε * ‖v‖)]
    have h2 : ‖u‖ * ‖v‖ ≤ (ε / 2) * ‖v‖ ^ 2 + (1 / (2 * ε)) * ‖u‖ ^ 2 := by
      rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * ε)]
      have hid : ((ε / 2) * ‖v‖ ^ 2 + (1 / (2 * ε)) * ‖u‖ ^ 2) * (2 * ε) =
          ‖u‖ ^ 2 + ε ^ 2 * ‖v‖ ^ 2 := by field_simp [hε.ne']; ring
      linarith
    exact (real_inner_le_norm u v).trans h2
  have hY_in := hyoung ε_Y dΛ₁ (Y (k + 1) - Y k) hεY
  have hX_in := hyoung ε_X dΛ₁ (-(symmProjector (X (k + 1)) - symmProjector (X k))) hεX
  rw [inner_neg_right, norm_neg] at hX_in
  have hR_split : inner ℝ dΛ₁ (alignmentResidual (X (k + 1)) (Y (k + 1)) -
      alignmentResidual (X k) (Y k)) =
      inner ℝ dΛ₁ (Y (k + 1) - Y k) +
        (-inner ℝ dΛ₁ (symmProjector (X (k + 1)) - symmProjector (X k))) := by
    rw [show alignmentResidual (X (k + 1)) (Y (k + 1)) - alignmentResidual (X k) (Y k) =
        (Y (k + 1) - Y k) - (symmProjector (X (k + 1)) - symmProjector (X k)) by
      simp only [alignmentResidual_apply]; abel, inner_sub_right]
    ring
  linarith

end DescentAndPreSurrogate

end Papers.arxiv_2608_05682
