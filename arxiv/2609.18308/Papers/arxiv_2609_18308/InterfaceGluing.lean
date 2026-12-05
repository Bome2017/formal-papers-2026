module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.LocalTransfer
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Codimension-1 Interface and Boundary-Face Local Isomorphism Gluing

This module establishes Case 1 (`\label{thm: criterion}`, Section 2, lines 191–196 of
`cas-sc-sample.tex`) and the smooth boundary-face local homeomorphism step:

1. **Two-element smooth interface gluing (Case 1)**: at an interior point
   $x \in \mathrm{int}(\Omega)$ of a codimension-1 face $\sigma$ shared by two elements
   $K_i$ and $K_j$, positivity of both Jacobian determinants forces the normal derivatives across
   $\sigma$ to have the same strict sign, so $\phi(s_0, \cdot)$ maps the two sides of $\sigma$ onto
   opposite sides of $\phi(s_0, \sigma)$ and is a local homeomorphism at $x$;
2. **Boundary-face local homeomorphism**: at a smooth boundary-face point
   $x \in \mathrm{frontier}(\Omega)$ of a single grid element $K_i$, $\phi(s_0, \cdot)$ is a
   local homeomorphism of $\Omega$ at $x$.

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_isInteriorInterfacePoint`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_isBoundaryFacePoint`

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`):

- Section 2, Proof of Theorem 1, Case 1 (lines 191–196):
  `isLocalHomeomorphOn_of_isInteriorInterfacePoint`,
  `isLocalHomeomorphOn_of_isBoundaryFacePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

/-! ### Linear cofactor functional and bi-Lipschitz piecewise-linear model (Case 1) -/

private noncomputable def matOfCLM {m : ℕ}
    (A : Euc (m + 1) →L[ℝ] Euc (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin (m + 1))) (PiLp.basisFun 2 ℝ (Fin (m + 1)))
    A.toLinearMap

private lemma matOfCLM_det {m : ℕ} (A : Euc (m + 1) →L[ℝ] Euc (m + 1)) :
    (matOfCLM A).det = A.det :=
  LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin (m + 1))) A.toLinearMap

private lemma matOfCLM_apply {m : ℕ} (A : Euc (m + 1) →L[ℝ] Euc (m + 1))
    (r k : Fin (m + 1)) :
    matOfCLM A r k = (A (EuclideanSpace.single k 1)).ofLp r := by
  simp [matOfCLM, LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr,
    EuclideanSpace.single]

private lemma matOfCLM_mulVec {m : ℕ} (A : Euc (m + 1) →L[ℝ] Euc (m + 1)) (u : Euc (m + 1)) :
    WithLp.toLp 2 ((matOfCLM A).mulVec u.ofLp) = A u := by
  ext r
  let b := PiLp.basisFun 2 ℝ (Fin (m + 1))
  have hu : u = ∑ k : Fin (m + 1), u.ofLp k • b k := by
    conv_lhs => rw [← b.sum_repr u]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b, PiLp.basisFun_repr]
  calc
    (WithLp.toLp 2 ((matOfCLM A).mulVec u.ofLp)).ofLp r
      = ∑ k : Fin (m + 1), matOfCLM A r k * u.ofLp k := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin (m + 1), u.ofLp k * (A (b k)).ofLp r := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [matOfCLM_apply, mul_comm]
          simp [b, PiLp.basisFun_apply, EuclideanSpace.single]
    _ = (A (∑ k : Fin (m + 1), u.ofLp k • b k)).ofLp r := by
          rw [map_sum]
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
    _ = (A u).ofLp r := by rw [← hu]

private noncomputable def cofactorFunctional {m : ℕ}
    (M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Euc (m + 1) →L[ℝ] ℝ :=
  let c : Fin (m + 1) → ℝ := fun r ↦
    (-1 : ℝ) ^ (r : ℕ) * (M₁.submatrix r.succAbove (Fin.succAbove 0)).det
  ∑ r : Fin (m + 1), c r • (EuclideanSpace.proj r)

private lemma cofactorFunctional_apply {m : ℕ}
    (M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (w : Euc (m + 1)) :
    cofactorFunctional M₁ w =
      ∑ r : Fin (m + 1),
        (-1 : ℝ) ^ (r : ℕ) * (M₁.submatrix r.succAbove (Fin.succAbove 0)).det * w.ofLp r := by
  simp [cofactorFunctional, mul_comm, mul_assoc]

private lemma cofactorFunctional_mulVec {m : ℕ}
    (M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hcols : ∀ (r : Fin (m + 1)) (j : Fin m), M₁ r j.succ = M₂ r j.succ)
    (u : Euc (m + 1)) :
    cofactorFunctional M₂ (WithLp.toLp 2 (M₁.mulVec u.ofLp)) = M₁.det * u.ofLp 0 := by
  rw [cofactorFunctional_apply]
  have hsub_eq : ∀ r : Fin (m + 1),
      M₂.submatrix r.succAbove (Fin.succAbove 0) = M₁.submatrix r.succAbove (Fin.succAbove 0) := by
    intro r
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero]
    exact (hcols (r.succAbove a) b).symm
  simp_rw [hsub_eq, Matrix.mulVec, dotProduct]
  have hexpand : ∀ k : Fin (m + 1),
      (∑ r : Fin (m + 1),
        (-1 : ℝ) ^ (r : ℕ) * (M₁.submatrix r.succAbove (Fin.succAbove 0)).det * M₁ r k) =
      if k = 0 then M₁.det else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Fin.succAbove_zero]
      ring
    · let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M₁.updateCol 0 (fun r ↦ M₁ r k)
      have hdet_zero : M'.det = 0 :=
        Matrix.det_zero_of_column_eq (Ne.symm hk) fun r ↦ by
          simp [M', Matrix.updateCol_ne hk]
      rw [Matrix.det_succ_column_zero] at hdet_zero
      rw [← hdet_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub' : M'.submatrix r.succAbove Fin.succ =
          M₁.submatrix r.succAbove Fin.succ := by
        ext a b
        simp [M']
      simp_rw [Fin.succAbove_zero]
      rw [hsub']
      simp only [M', Matrix.updateCol_self]
      ring
  calc
    ∑ r : Fin (m + 1),
        (-1 : ℝ) ^ (r : ℕ) * (M₁.submatrix r.succAbove (Fin.succAbove 0)).det *
          ∑ k : Fin (m + 1), M₁ r k * u.ofLp k
      = ∑ k : Fin (m + 1),
          (∑ r : Fin (m + 1),
            (-1 : ℝ) ^ (r : ℕ) * (M₁.submatrix r.succAbove (Fin.succAbove 0)).det * M₁ r k) *
          u.ofLp k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
    _ = ∑ k : Fin (m + 1), (if k = 0 then M₁.det else 0) * u.ofLp k := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hexpand k]
    _ = M₁.det * u.ofLp 0 := by
        simp

private lemma exists_lower_lip_piecewise_linear {m : ℕ}
    (A₁ A₂ : Euc (m + 1) →L[ℝ] Euc (m + 1))
    (hdet : 0 < A₁.det * A₂.det)
    (hker : ∀ v : Euc (m + 1), v.ofLp 0 = 0 → A₁ v = A₂ v) :
    ∃ c_low > 0, ∀ u₁ u₂ : Euc (m + 1),
      c_low * ‖u₁ - u₂‖ ≤
        ‖(if 0 ≤ u₁.ofLp 0 then A₁ u₁ else A₂ u₁) -
          (if 0 ≤ u₂.ofLp 0 then A₁ u₂ else A₂ u₂)‖ := by
  have hdet₁_ne : A₁.det ≠ 0 := left_ne_zero_of_mul hdet.ne'
  have hdet₂_ne : A₂.det ≠ 0 := right_ne_zero_of_mul hdet.ne'
  let E₁ : Euc (m + 1) ≃L[ℝ] Euc (m + 1) := A₁.toContinuousLinearEquivOfDetNeZero hdet₁_ne
  let E₂ : Euc (m + 1) ≃L[ℝ] Euc (m + 1) := A₂.toContinuousLinearEquivOfDetNeZero hdet₂_ne
  let N₁ : ℝ := ‖(E₁.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ + 1
  let N₂ : ℝ := ‖(E₂.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ + 1
  have hN₁_pos : 0 < N₁ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hE₁_low : ∀ w : Euc (m + 1), ‖w‖ ≤ N₁ * ‖A₁ w‖ := by
    intro w
    have h1 : E₁.symm (A₁ w) = w := E₁.left_inv w
    calc
      ‖w‖ = ‖E₁.symm (A₁ w)‖ := by rw [h1]
      _ ≤ ‖(E₁.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ * ‖A₁ w‖ :=
        (E₁.symm : Euc (m + 1) →L[ℝ] Euc (m + 1)).le_opNorm (A₁ w)
      _ ≤ N₁ * ‖A₁ w‖ := by gcongr; linarith
  have hE₂_low : ∀ w : Euc (m + 1), ‖w‖ ≤ N₂ * ‖A₂ w‖ := by
    intro w
    have h1 : E₂.symm (A₂ w) = w := E₂.left_inv w
    calc
      ‖w‖ = ‖E₂.symm (A₂ w)‖ := by rw [h1]
      _ ≤ ‖(E₂.symm : Euc (m + 1) →L[ℝ] Euc (m + 1))‖ * ‖A₂ w‖ :=
        (E₂.symm : Euc (m + 1) →L[ℝ] Euc (m + 1)).le_opNorm (A₂ w)
      _ ≤ N₂ * ‖A₂ w‖ := by gcongr; linarith
  let ω := cofactorFunctional (matOfCLM A₂)
  have hω_A₁ : ∀ u : Euc (m + 1), ω (A₁ u) = A₁.det * u.ofLp 0 := by
    intro u
    rw [← matOfCLM_mulVec A₁ u, cofactorFunctional_mulVec (matOfCLM A₁) (matOfCLM A₂),
      matOfCLM_det]
    intro r j
    rw [matOfCLM_apply, matOfCLM_apply]
    have hsingle : (EuclideanSpace.single (j.succ) (1 : ℝ)).ofLp 0 = 0 := by
      simp [EuclideanSpace.single]
    rw [hker _ hsingle]
  have hω_A₂ : ∀ u : Euc (m + 1), ω (A₂ u) = A₂.det * u.ofLp 0 := by
    intro u
    rw [← matOfCLM_mulVec A₂ u, cofactorFunctional_mulVec (matOfCLM A₂) (matOfCLM A₂),
      matOfCLM_det]
    intro _ _
    rfl
  let C_ω : ℝ := ‖ω‖ + 1
  have hm_det_pos : 0 < min |A₁.det| |A₂.det| :=
    lt_min (abs_pos.mpr hdet₁_ne) (abs_pos.mpr hdet₂_ne)
  let m_det : ℝ := min |A₁.det| |A₂.det|
  let e₀ : Euc (m + 1) := EuclideanSpace.single 0 1
  let K_e : ℝ := ‖A₁ e₀ - A₂ e₀‖
  have hdiff_e₀ : ∀ u : Euc (m + 1), A₁ u - A₂ u = (u.ofLp 0) • (A₁ e₀ - A₂ e₀) := by
    intro u
    let v : Euc (m + 1) := u - (u.ofLp 0) • e₀
    have hv0 : v.ofLp 0 = 0 := by simp [v, e₀, EuclideanSpace.single]
    have hlin : A₁ u - (u.ofLp 0) • A₁ e₀ = A₂ u - (u.ofLp 0) • A₂ e₀ := by
      simpa [v, map_sub, map_smul] using hker v hv0
    calc
      A₁ u - A₂ u = (u.ofLp 0) • A₁ e₀ - (u.ofLp 0) • A₂ e₀ := sub_eq_sub_iff_sub_eq_sub.mp hlin
      _ = (u.ofLp 0) • (A₁ e₀ - A₂ e₀) := (smul_sub _ _ _).symm
  let M_cross : ℝ := N₁ * (1 + K_e * C_ω / m_det)
  have hM_cross_pos : 0 < M_cross :=
    mul_pos hN₁_pos (add_pos_of_pos_of_nonneg zero_lt_one (by positivity))
  have hcross : ∀ u₁ u₂ : Euc (m + 1), 0 ≤ u₁.ofLp 0 → u₂.ofLp 0 < 0 →
      ‖u₁ - u₂‖ ≤ M_cross * ‖A₁ u₁ - A₂ u₂‖ := by
    intro u₁ u₂ hu₁ hu₂
    have hω_val : ω (A₁ u₁ - A₂ u₂) = A₁.det * u₁.ofLp 0 - A₂.det * u₂.ofLp 0 := by
      rw [map_sub, hω_A₁, hω_A₂]
    have habs_ω : m_det * (u₁.ofLp 0 - u₂.ofLp 0) ≤ |ω (A₁ u₁ - A₂ u₂)| := by
      rw [hω_val]
      rcases lt_or_gt_of_ne hdet₁_ne with hd₁ | hd₁
      · have hd₂ : A₂.det < 0 := neg_of_mul_pos_right hdet hd₁.le
        have hneg_expr : A₁.det * u₁.ofLp 0 - A₂.det * u₂.ofLp 0 < 0 := by nlinarith
        rw [abs_of_neg hneg_expr]
        have hm₁ : m_det ≤ -A₁.det := by rw [← abs_of_neg hd₁]; exact min_le_left _ _
        have hm₂ : m_det ≤ -A₂.det := by rw [← abs_of_neg hd₂]; exact min_le_right _ _
        nlinarith
      · have hd₂ : 0 < A₂.det := pos_of_mul_pos_right hdet hd₁.le
        have hpos_expr : 0 ≤ A₁.det * u₁.ofLp 0 - A₂.det * u₂.ofLp 0 := by nlinarith
        rw [abs_of_nonneg hpos_expr]
        have hm₁ : m_det ≤ A₁.det := by rw [← abs_of_pos hd₁]; exact min_le_left _ _
        have hm₂ : m_det ≤ A₂.det := by rw [← abs_of_pos hd₂]; exact min_le_right _ _
        nlinarith
    have hω_bound : |ω (A₁ u₁ - A₂ u₂)| ≤ C_ω * ‖A₁ u₁ - A₂ u₂‖ := by
      calc
        |ω (A₁ u₁ - A₂ u₂)| = ‖ω (A₁ u₁ - A₂ u₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ω‖ * ‖A₁ u₁ - A₂ u₂‖ := ω.le_opNorm _
        _ ≤ C_ω * ‖A₁ u₁ - A₂ u₂‖ := by gcongr; linarith
    have hcoord_bound : u₁.ofLp 0 - u₂.ofLp 0 ≤ (C_ω / m_det) * ‖A₁ u₁ - A₂ u₂‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_det_pos]
      linarith
    have hA₁_diff : A₁ (u₁ - u₂) = (A₁ u₁ - A₂ u₂) - (u₂.ofLp 0) • (A₁ e₀ - A₂ e₀) := by
      rw [map_sub, ← hdiff_e₀ u₂]
      abel
    have hnorm_A₁ : ‖A₁ (u₁ - u₂)‖ ≤ (1 + K_e * C_ω / m_det) * ‖A₁ u₁ - A₂ u₂‖ := by
      calc
        ‖A₁ (u₁ - u₂)‖ = ‖(A₁ u₁ - A₂ u₂) - (u₂.ofLp 0) • (A₁ e₀ - A₂ e₀)‖ := by rw [hA₁_diff]
        _ ≤ ‖A₁ u₁ - A₂ u₂‖ + ‖(u₂.ofLp 0) • (A₁ e₀ - A₂ e₀)‖ := norm_sub_le _ _
        _ = ‖A₁ u₁ - A₂ u₂‖ + |u₂.ofLp 0| * K_e := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖A₁ u₁ - A₂ u₂‖ + (u₁.ofLp 0 - u₂.ofLp 0) * K_e := by
          rw [abs_of_neg hu₂]; gcongr; linarith
        _ ≤ ‖A₁ u₁ - A₂ u₂‖ + ((C_ω / m_det) * ‖A₁ u₁ - A₂ u₂‖) * K_e := by gcongr
        _ = (1 + K_e * C_ω / m_det) * ‖A₁ u₁ - A₂ u₂‖ := by ring
    calc
      ‖u₁ - u₂‖ ≤ N₁ * ‖A₁ (u₁ - u₂)‖ := hE₁_low (u₁ - u₂)
      _ ≤ N₁ * ((1 + K_e * C_ω / m_det) * ‖A₁ u₁ - A₂ u₂‖) := by gcongr
      _ = M_cross * ‖A₁ u₁ - A₂ u₂‖ := by ring
  let M_max : ℝ := max (max N₁ N₂) M_cross
  have hM_max_pos : 0 < M_max := lt_max_of_lt_right hM_cross_pos
  refine ⟨1 / M_max, one_div_pos.mpr hM_max_pos, fun u₁ u₂ ↦ ?_⟩
  rw [one_div, inv_mul_le_iff₀ hM_max_pos]
  split_ifs with h1 h2 h2
  · rw [← map_sub]
    exact (hE₁_low (u₁ - u₂)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · exact (hcross u₁ u₂ h1 (lt_of_not_ge h2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [← norm_neg (u₁ - u₂), neg_sub, ← norm_neg (A₂ u₁ - A₁ u₂), neg_sub]
    exact (hcross u₂ u₁ h2 (lt_of_not_ge h1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [← map_sub]
    exact (hE₂_low (u₁ - u₂)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))

/-! ### Case 1: Interior codimension-1 interface and smooth boundary-face gluing -/

private lemma exists_lip_remainder_of_hasStrictFDerivAt {d : ℕ} {g : Euc d → Euc d}
    {A : Euc d →L[ℝ] Euc d} (hg : HasStrictFDerivAt g A 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ u₁ ∈ Metric.ball (0 : Euc d) δ, ∀ u₂ ∈ Metric.ball (0 : Euc d) δ,
      ‖(g u₁ - A u₁) - (g u₂ - A u₂)‖ ≤ κ * ‖u₁ - u₂‖ := by
  have hlo := hg.isLittleO.bound hκ
  rw [Metric.nhds_basis_ball.eventually_iff] at hlo
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hlo
  refine ⟨δ, hδ_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  have hp : (u₁, u₂) ∈ Metric.ball ((0 : Euc d), (0 : Euc d)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hu₁, hu₂⟩
  simpa only [map_sub, sub_sub_sub_comm] using hδ_sub hp

/-- **Case 1 of Theorem 1** (`\label{thm: criterion}`, lines 191–196): at an interior point
`x ∈ interior Ω` lying on a smooth codimension-1 interface between two grid elements
(`IsInteriorInterfacePoint K x`), `hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at
`⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_isInteriorInterfacePoint {d : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {ι : Type*} [Finite ι] {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc d} (hxΩ : x ∈ Ω) (hintf : IsInteriorInterfacePoint K x) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) {⟨x, hxΩ⟩} := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨i, j, ε, U, Φ, _, hε_pos, hU_open, hU_int, hxU, hΦ_bij, hΦ_cont, hΦ_det, hΦ0,
      hΦ_pos, hΦ_neg, hΦ_zero⟩ := isInteriorInterfacePoint_iff.mp hintf
    have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
    have hΦ_Ki : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) ε, 0 ≤ u.ofLp 0 → Φ u ∈ K.elem i := by
      intro u hu hu0
      rcases eq_or_lt_of_le hu0 with h0 | hpos
      · exact (hΦ_zero u hu h0.symm).1
      · exact interior_subset (hΦ_pos u hu hpos)
    have hΦ_Kj : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) ε, u.ofLp 0 ≤ 0 → Φ u ∈ K.elem j := by
      intro u hu hu0
      rcases eq_or_lt_of_le hu0 with h0 | hneg
      · exact (hΦ_zero u hu h0).2
      · exact interior_subset (hΦ_neg u hu hneg)
    have hx_Ki : x ∈ K.elem i := hΦ0 ▸ hΦ_Ki 0 (Metric.mem_ball_self hε_pos) le_rfl
    have hx_Kj : x ∈ K.elem j := hΦ0 ▸ hΦ_Kj 0 (Metric.mem_ball_self hε_pos) le_rfl
    obtain ⟨Wi, hWi_open, hKiW, hCont_i⟩ := hϕ.elem_open_nbhd i
    obtain ⟨Wj, hWj_open, hKjW, hCont_j⟩ := hϕ.elem_open_nbhd j
    have hstrict_Φ : HasStrictFDerivAt Φ (fderiv ℝ Φ 0) 0 :=
      ContDiffAt.hasStrictFDerivAt_fderiv
        (hΦ_cont.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))) one_ne_zero
    have hstrict_i : HasStrictFDerivAt (ϕElem i s₀) (fderiv ℝ (ϕElem i s₀) x) (Φ 0) := by
      rw [hΦ0]
      exact ContDiffAt.hasStrictFDerivAt_fderiv
        (hCont_i.contDiffAt (hWi_open.mem_nhds (hKiW hx_Ki))) one_ne_zero
    have hstrict_j : HasStrictFDerivAt (ϕElem j s₀) (fderiv ℝ (ϕElem j s₀) x) (Φ 0) := by
      rw [hΦ0]
      exact ContDiffAt.hasStrictFDerivAt_fderiv
        (hCont_j.contDiffAt (hWj_open.mem_nhds (hKjW hx_Kj))) one_ne_zero
    let A₁ : Euc (m + 1) →L[ℝ] Euc (m + 1) := (fderiv ℝ (ϕElem i s₀) x).comp (fderiv ℝ Φ 0)
    let A₂ : Euc (m + 1) →L[ℝ] Euc (m + 1) := (fderiv ℝ (ϕElem j s₀) x).comp (fderiv ℝ Φ 0)
    have hstrict_g₁ : HasStrictFDerivAt (ϕElem i s₀ ∘ Φ) A₁ 0 := hstrict_i.comp 0 hstrict_Φ
    have hstrict_g₂ : HasStrictFDerivAt (ϕElem j s₀ ∘ Φ) A₂ 0 := hstrict_j.comp 0 hstrict_Φ
    have hdet_A : 0 < A₁.det * A₂.det := by
      have hd₁ : A₁.det = (fderiv ℝ (ϕElem i s₀) x).det * (fderiv ℝ Φ 0).det :=
        LinearMap.det_comp _ _
      have hd₂ : A₂.det = (fderiv ℝ (ϕElem j s₀) x).det * (fderiv ℝ Φ 0).det :=
        LinearMap.det_comp _ _
      rw [hd₁, hd₂]
      have hpos_i : 0 < (fderiv ℝ (ϕElem i s₀) x).det := hϕ.det_fderiv_pos i x hx_Ki
      have hpos_j : 0 < (fderiv ℝ (ϕElem j s₀) x).det := hϕ.det_fderiv_pos j x hx_Kj
      have hpos_Φ : 0 < (fderiv ℝ Φ 0).det ^ 2 :=
        sq_pos_of_ne_zero (hΦ_det 0 (Metric.mem_ball_self hε_pos))
      exact (mul_pos (mul_pos hpos_i hpos_j) hpos_Φ).trans_eq (by ring)
    have hker_A : ∀ v : Euc (m + 1), v.ofLp 0 = 0 → A₁ v = A₂ v := by
      intro v hv0
      have hev : (fun t : ℝ ↦ (ϕElem i s₀ ∘ Φ) (t • v)) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ ↦ (ϕElem j s₀ ∘ Φ) (t • v)) := by
        have h0_mem : (0 : ℝ) • v ∈ Metric.ball (0 : Euc (m + 1)) ε := by
          rw [zero_smul]
          exact Metric.mem_ball_self hε_pos
        have hball_nhds : {t : ℝ | t • v ∈ Metric.ball (0 : Euc (m + 1)) ε} ∈ 𝓝 (0 : ℝ) :=
          (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds h0_mem)
        filter_upwards [hball_nhds] with t ht
        have htv0 : (t • v).ofLp 0 = 0 := by simp [hv0]
        dsimp only [Function.comp_apply]
        rw [← hϕ.agrees_on_elem i s₀ hs₀ _ (hΦ_Ki _ ht htv0.ge),
          ← hϕ.agrees_on_elem j s₀ hs₀ _ (hΦ_Kj _ ht htv0.le)]
      have hsmul : HasFDerivAt (fun t : ℝ ↦ t • v)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) 0 :=
        (hasFDerivAt_id (0 : ℝ)).smul_const v
      have hd₁ : HasFDerivAt (fun t : ℝ ↦ (ϕElem i s₀ ∘ Φ) (t • v))
          (A₁.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) 0 := by
        have hbase : HasFDerivAt (ϕElem i s₀ ∘ Φ) A₁ ((0 : ℝ) • v) := by
          rw [zero_smul]
          exact hstrict_g₁.hasFDerivAt
        exact HasFDerivAt.comp (g := ϕElem i s₀ ∘ Φ) (f := fun t : ℝ ↦ t • v) 0 hbase hsmul
      have hd₂ : HasFDerivAt (fun t : ℝ ↦ (ϕElem j s₀ ∘ Φ) (t • v))
          (A₂.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) 0 := by
        have hbase : HasFDerivAt (ϕElem j s₀ ∘ Φ) A₂ ((0 : ℝ) • v) := by
          rw [zero_smul]
          exact hstrict_g₂.hasFDerivAt
        exact HasFDerivAt.comp (g := ϕElem j s₀ ∘ Φ) (f := fun t : ℝ ↦ t • v) 0 hbase hsmul
      have heq_fderiv := (hev.hasFDerivAt_iff.mp hd₁).unique hd₂
      simpa using congrArg (fun L : ℝ →L[ℝ] Euc (m + 1) ↦ L 1) heq_fderiv
    obtain ⟨c_low, hc_low_pos, hlow⟩ := exists_lower_lip_piecewise_linear A₁ A₂ hdet_A hker_A
    have hq_pos : 0 < c_low / 4 := by linarith
    obtain ⟨δ₁, hδ₁_pos, hrem₁⟩ := exists_lip_remainder_of_hasStrictFDerivAt hstrict_g₁ hq_pos
    obtain ⟨δ₂, hδ₂_pos, hrem₂⟩ := exists_lip_remainder_of_hasStrictFDerivAt hstrict_g₂ hq_pos
    let δ : ℝ := min ε (min δ₁ δ₂)
    have hδ_pos : 0 < δ := lt_min hε_pos (lt_min hδ₁_pos hδ₂_pos)
    let Ψ₀ : Euc (m + 1) → Euc (m + 1) := fun u ↦ if 0 ≤ u.ofLp 0 then A₁ u else A₂ u
    let rem : Euc (m + 1) → Euc (m + 1) := fun u ↦ ϕ s₀ (Φ u) - Ψ₀ u
    have hrem_eq₁ : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, 0 ≤ u.ofLp 0 →
        rem u = (ϕElem i s₀ ∘ Φ) u - A₁ u := by
      intro u hu hu0
      have huε : u ∈ Metric.ball (0 : Euc (m + 1)) ε :=
        Metric.ball_subset_ball (min_le_left _ _) hu
      dsimp [rem, Ψ₀]
      split_ifs with h_if
      · rw [hϕ.agrees_on_elem i s₀ hs₀ _ (hΦ_Ki u huε hu0)]
      · exact absurd hu0 h_if
    have hrem_eq₂ : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ, u.ofLp 0 ≤ 0 →
        rem u = (ϕElem j s₀ ∘ Φ) u - A₂ u := by
      intro u hu hu0
      have huε : u ∈ Metric.ball (0 : Euc (m + 1)) ε :=
        Metric.ball_subset_ball (min_le_left _ _) hu
      dsimp [rem, Ψ₀]
      rcases eq_or_lt_of_le hu0 with h0 | hneg
      · split_ifs with h_if
        · rw [hϕ.agrees_on_elem j s₀ hs₀ _ (hΦ_Kj u huε h0.le), hker_A u h0]
        · exact absurd h0.ge h_if
      · split_ifs with h_if
        · linarith
        · rw [hϕ.agrees_on_elem j s₀ hs₀ _ (hΦ_Kj u huε hu0)]
    have hrem_lip : ∀ u₁ ∈ Metric.ball (0 : Euc (m + 1)) δ, ∀ u₂ ∈ Metric.ball (0 : Euc (m + 1)) δ,
        ‖rem u₁ - rem u₂‖ ≤ (c_low / 4) * ‖u₁ - u₂‖ := by
      intro u₁ hu₁ u₂ hu₂
      have hu₁_1 : u₁ ∈ Metric.ball 0 δ₁ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu₁
      have hu₂_1 : u₂ ∈ Metric.ball 0 δ₁ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu₂
      have hu₁_2 : u₁ ∈ Metric.ball 0 δ₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu₁
      have hu₂_2 : u₂ ∈ Metric.ball 0 δ₂ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu₂
      by_cases h1 : 0 ≤ u₁.ofLp 0
      · by_cases h2 : 0 ≤ u₂.ofLp 0
        · rw [hrem_eq₁ u₁ hu₁ h1, hrem_eq₁ u₂ hu₂ h2]
          exact hrem₁ u₁ hu₁_1 u₂ hu₂_1
        · have h2' : u₂.ofLp 0 < 0 := lt_of_not_ge h2
          let t : ℝ := u₁.ofLp 0 / (u₁.ofLp 0 - u₂.ofLp 0)
          have ht0 : 0 ≤ t := div_nonneg h1 (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          let u_mid : Euc (m + 1) := (1 - t) • u₁ + t • u₂
          have hmid_ball : u_mid ∈ Metric.ball (0 : Euc (m + 1)) δ :=
            (convex_ball (0 : Euc (m + 1)) δ) hu₁ hu₂ (sub_nonneg.mpr ht1) ht0 (by ring)
          have hmid_0 : u_mid.ofLp 0 = 0 := by
            simp only [u_mid, t, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            field_simp [show u₁.ofLp 0 - u₂.ofLp 0 ≠ 0 by linarith]
            ring
          have hmid_1 : u_mid ∈ Metric.ball 0 δ₁ :=
            Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hmid_ball
          have hmid_2 : u_mid ∈ Metric.ball 0 δ₂ :=
            Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hmid_ball
          have hseg₁ : u₁ - u_mid = t • (u₁ - u₂) := by dsimp [u_mid]; module
          have hseg₂ : u_mid - u₂ = (1 - t) • (u₁ - u₂) := by dsimp [u_mid]; module
          have hnorm_sum : ‖u₁ - u_mid‖ + ‖u_mid - u₂‖ = ‖u₁ - u₂‖ := by
            rw [hseg₁, hseg₂, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
            ring
          calc
            ‖rem u₁ - rem u₂‖ ≤ ‖rem u₁ - rem u_mid‖ + ‖rem u_mid - rem u₂‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (c_low / 4) * ‖u₁ - u_mid‖ + (c_low / 4) * ‖u_mid - u₂‖ := by
              gcongr
              · rw [hrem_eq₁ u₁ hu₁ h1, hrem_eq₁ u_mid hmid_ball hmid_0.ge]
                exact hrem₁ u₁ hu₁_1 u_mid hmid_1
              · rw [hrem_eq₂ u_mid hmid_ball hmid_0.le, hrem_eq₂ u₂ hu₂ h2'.le]
                exact hrem₂ u_mid hmid_2 u₂ hu₂_2
            _ = (c_low / 4) * ‖u₁ - u₂‖ := by rw [← mul_add, hnorm_sum]
      · have h1' : u₁.ofLp 0 < 0 := lt_of_not_ge h1
        by_cases h2 : 0 ≤ u₂.ofLp 0
        · let t : ℝ := u₂.ofLp 0 / (u₂.ofLp 0 - u₁.ofLp 0)
          have ht0 : 0 ≤ t := div_nonneg h2 (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          let u_mid : Euc (m + 1) := (1 - t) • u₂ + t • u₁
          have hmid_ball : u_mid ∈ Metric.ball (0 : Euc (m + 1)) δ :=
            (convex_ball (0 : Euc (m + 1)) δ) hu₂ hu₁ (sub_nonneg.mpr ht1) ht0 (by ring)
          have hmid_0 : u_mid.ofLp 0 = 0 := by
            simp only [u_mid, t, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            field_simp [show u₂.ofLp 0 - u₁.ofLp 0 ≠ 0 by linarith]
            ring
          have hmid_1 : u_mid ∈ Metric.ball 0 δ₁ :=
            Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hmid_ball
          have hmid_2 : u_mid ∈ Metric.ball 0 δ₂ :=
            Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hmid_ball
          have hseg₁ : u₁ - u_mid = (1 - t) • (u₁ - u₂) := by dsimp [u_mid]; module
          have hseg₂ : u_mid - u₂ = t • (u₁ - u₂) := by dsimp [u_mid]; module
          have hnorm_sum : ‖u₁ - u_mid‖ + ‖u_mid - u₂‖ = ‖u₁ - u₂‖ := by
            rw [hseg₁, hseg₂, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
              Real.norm_of_nonneg ht0]
            ring
          calc
            ‖rem u₁ - rem u₂‖ ≤ ‖rem u₁ - rem u_mid‖ + ‖rem u_mid - rem u₂‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ (c_low / 4) * ‖u₁ - u_mid‖ + (c_low / 4) * ‖u_mid - u₂‖ := by
              gcongr
              · rw [hrem_eq₂ u₁ hu₁ h1'.le, hrem_eq₂ u_mid hmid_ball hmid_0.le]
                exact hrem₂ u₁ hu₁_2 u_mid hmid_2
              · rw [hrem_eq₁ u_mid hmid_ball hmid_0.ge, hrem_eq₁ u₂ hu₂ h2]
                exact hrem₁ u_mid hmid_1 u₂ hu₂_1
            _ = (c_low / 4) * ‖u₁ - u₂‖ := by rw [← mul_add, hnorm_sum]
        · rw [hrem_eq₂ u₁ hu₁ (le_of_not_ge h1), hrem_eq₂ u₂ hu₂ (le_of_not_ge h2)]
          exact hrem₂ u₁ hu₁_2 u₂ hu₂_2
    have hinj_g : Set.InjOn (ϕ s₀ ∘ Φ) (Metric.ball (0 : Euc (m + 1)) δ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hsub_eq : (Ψ₀ u₁ - Ψ₀ u₂) + (rem u₁ - rem u₂) = 0 := by
        dsimp [rem]
        have heq' : ϕ s₀ (Φ u₁) = ϕ s₀ (Φ u₂) := heq
        rw [heq']
        abel
      have hnorm_le : ‖Ψ₀ u₁ - Ψ₀ u₂‖ ≤ ‖rem u₁ - rem u₂‖ := by
        have h1 : Ψ₀ u₁ - Ψ₀ u₂ = -(rem u₁ - rem u₂) := eq_neg_of_add_eq_zero_left hsub_eq
        rw [h1, norm_neg]
      have hlow_u := hlow u₁ u₂
      have hrem_u := hrem_lip u₁ hu₁ u₂ hu₂
      have hnorm_zero : ‖u₁ - u₂‖ ≤ 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
    let L_Φ : Euc (m + 1) ≃L[ℝ] Euc (m + 1) :=
      (fderiv ℝ Φ 0).toContinuousLinearEquivOfDetNeZero
        (hΦ_det 0 (Metric.mem_ball_self hε_pos))
    have hstrict_Φ' : HasStrictFDerivAt Φ (L_Φ : Euc (m + 1) →L[ℝ] Euc (m + 1)) 0 := by
      simpa [L_Φ] using hstrict_Φ
    let e_Φ := hstrict_Φ'.toOpenPartialHomeomorph Φ
    have h0_src : (0 : Euc (m + 1)) ∈ e_Φ.source := hstrict_Φ'.mem_toOpenPartialHomeomorph_source
    have hx_tgt : x ∈ e_Φ.target := by
      rw [← hΦ0]
      exact e_Φ.map_source h0_src
    have hnhds_x : e_Φ.target ∩ U ∩ e_Φ.symm ⁻¹' Metric.ball 0 δ ∈ 𝓝 x :=
      Filter.inter_mem (Filter.inter_mem (e_Φ.open_target.mem_nhds hx_tgt) (hU_open.mem_nhds hxU))
        ((e_Φ.continuousAt_symm hx_tgt).preimage_mem_nhds
          (by
            have hsymm0 : e_Φ.symm x = 0 := by
              rw [← hΦ0]
              exact e_Φ.left_inv h0_src
            rw [hsymm0]
            exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_x
    have hinj_ball : Set.InjOn (ϕ s₀) (Metric.ball x r) := by
      intro z₁ hz₁ z₂ hz₂ hfz
      have hz₁_all := hr_sub hz₁
      have hz₂_all := hr_sub hz₂
      have hu_eq : e_Φ.symm z₁ = e_Φ.symm z₂ :=
        hinj_g hz₁_all.2 hz₂_all.2 (by
          change ϕ s₀ (e_Φ (e_Φ.symm z₁)) = ϕ s₀ (e_Φ (e_Φ.symm z₂))
          rw [e_Φ.right_inv hz₁_all.1.1, e_Φ.right_inv hz₂_all.1.1]
          exact hfz)
      calc
        z₁ = e_Φ (e_Φ.symm z₁) := (e_Φ.right_inv hz₁_all.1.1).symm
        _ = e_Φ (e_Φ.symm z₂) := by rw [hu_eq]
        _ = z₂ := e_Φ.right_inv hz₂_all.1.1
    have hball_int : Metric.ball x r ⊆ interior Ω := fun z hz ↦ hU_int (hr_sub hz).1.2
    have hemb_ball : IsOpenEmbedding ((Metric.ball x r).domRestrict (ϕ s₀)) :=
      Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1))
        (hϕ.continuousOn_s₀.mono (hball_int.trans interior_subset)) hinj_ball rfl
    exact isLocalHomeomorphOn_singleton_of_interior_openEmbedding hϕ.mapsTo_domain_s₀ hxΩ
      Metric.isOpen_ball (Metric.mem_ball_self hr_pos) hball_int hemb_ball

/-- At any smooth boundary-face point `x ∈ frontier Ω` (`IsBoundaryFacePoint K x`),
`hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_isBoundaryFacePoint {d : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {ι : Type*} [Finite ι] {K : GridDecomposition d Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc d} (hxΩ : x ∈ Ω) (hface : IsBoundaryFacePoint K x) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) {⟨x, hxΩ⟩} := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨i, ε_x, U_x, Φ_x, hε_x, hU_x, _hxU_x, hΦ_x_bij, hΦ_x_cont, hΦ_x0,
      hΦ_x_Ω, hΦ_x_Ki, hΦ_x_int, hΦ_x_fr⟩ := isBoundaryFacePoint_iff.mp hface
    have hx_fr : x ∈ frontier Ω :=
      hΦ_x0 ▸ (hΦ_x_fr 0 (Metric.mem_ball_self hε_x)).mp rfl
    have hy_fr : ϕ s₀ x ∈ frontier Ω := hϕ.mapsTo_frontier_s₀ hx_fr
    obtain ⟨ε_y, U_y, Φ_y, hε_y, hU_y, hfyU_y, hΦ_y_bij, hΦ_y_cont, hΦ_y0, hΦ_y_Ω, hΦ_y_fr⟩ :=
      hReg.exists_boundary_chart hy_fr
    have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
    have hx_Ki : x ∈ K.elem i :=
      hΦ_x0 ▸ (hΦ_x_Ki 0 (Metric.mem_ball_self hε_x)).mp (le_refl _)
    obtain ⟨W_i, hW_i_open, hKiW, hCont_i⟩ := hϕ.elem_open_nbhd i
    have hdet_pos : 0 < (fderiv ℝ (ϕElem i s₀) x).det := hϕ.det_fderiv_pos i x hx_Ki
    let L : Euc (m + 1) ≃L[ℝ] Euc (m + 1) :=
      (fderiv ℝ (ϕElem i s₀) x).toContinuousLinearEquivOfDetNeZero hdet_pos.ne'
    have hstrict : HasStrictFDerivAt (ϕElem i s₀) (L : Euc (m + 1) →L[ℝ] Euc (m + 1)) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hCont_i.contDiffAt (hW_i_open.mem_nhds (hKiW hx_Ki))).hasStrictFDerivAt_fderiv
        one_ne_zero
    let e_i := hstrict.toOpenPartialHomeomorph (ϕElem i s₀)
    have hx_src : x ∈ e_i.source := hstrict.mem_toOpenPartialHomeomorph_source
    let N_x : Set (Euc (m + 1)) := e_i.source ∩ (W_i ∩ (ϕElem i s₀) ⁻¹' U_y)
    have hNx_open : IsOpen N_x :=
      e_i.open_source.inter (hCont_i.continuousOn.isOpen_inter_preimage hW_i_open hU_y)
    have hx_Nx : x ∈ N_x :=
      ⟨hx_src, hKiW hx_Ki, by
        change ϕElem i s₀ x ∈ U_y
        rw [← hϕ.agrees_on_elem i s₀ hs₀ x hx_Ki]
        exact hfyU_y⟩
    have hpre_nhds : Metric.ball (0 : Euc (m + 1)) ε_x ∩ Φ_x ⁻¹' N_x ∈ 𝓝 0 := by
      refine Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_x)) ?_
      exact (hΦ_x_cont.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hε_x))).preimage_mem_nhds
        (by rw [hΦ_x0]; exact hNx_open.mem_nhds hx_Nx)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre_nhds
    let δ' : ℝ := min δ ε_x
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hε_x
    have hδ'_le : δ' ≤ ε_x := min_le_right _ _
    have hδ'_sub : Metric.ball (0 : Euc (m + 1)) δ' ⊆ Metric.ball 0 ε_x ∩ Φ_x ⁻¹' N_x :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_sub
    have hmaps_Uy : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ', 0 ≤ u 0 → ϕ s₀ (Φ_x u) ∈ U_y := by
      intro u hu hu0
      have huN := (hδ'_sub hu).2
      have hu_Ki : Φ_x u ∈ K.elem i := (hΦ_x_Ki u (hδ'_sub hu).1).mp hu0
      rw [hϕ.agrees_on_elem i s₀ hs₀ (Φ_x u) hu_Ki]
      exact huN.2.2
    have hmaps_nfr : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ', 0 < u 0 →
        ϕ s₀ (Φ_x u) ∉ frontier Ω := by
      intro u hu hu_pos
      have hu_int : Φ_x u ∈ interior (K.elem i) := (hΦ_x_int u (hδ'_sub hu).1).mp hu_pos
      obtain ⟨r, _, _, hr_pos, hcb_int, _, _, _, hemb, _, _⟩ :=
        exists_ball_isOpenEmbedding_of_mem_interior_elem hϕ hu_int
      have himg_open : IsOpen (ϕ s₀ '' Metric.ball (Φ_x u) r) := by
        rw [← Set.range_domRestrict (ϕ s₀) (Metric.ball (Φ_x u) r)]
        exact hemb.isOpen_range
      have himg_sub : ϕ s₀ '' Metric.ball (Φ_x u) r ⊆ Ω := by
        rintro _ ⟨w, hw, rfl⟩
        exact hϕ.mapsTo_domain_s₀
          (K.elem_subset i (interior_subset (hcb_int (Metric.ball_subset_closedBall hw))))
      have hmem_int : ϕ s₀ (Φ_x u) ∈ interior Ω :=
        interior_maximal himg_sub himg_open ⟨Φ_x u, Metric.mem_ball_self hr_pos, rfl⟩
      exact fun hfr ↦ hfr.2 hmem_int
    have hinj_half :
        Set.InjOn (ϕ s₀) (Φ_x '' {u ∈ Metric.ball (0 : Euc (m + 1)) δ' | 0 ≤ u 0}) := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
      have hu₁_Ki : Φ_x u₁ ∈ K.elem i := (hΦ_x_Ki u₁ (hδ'_sub hu₁.1).1).mp hu₁.2
      have hu₂_Ki : Φ_x u₂ ∈ K.elem i := (hΦ_x_Ki u₂ (hδ'_sub hu₂.1).1).mp hu₂.2
      have he₁ : e_i (Φ_x u₁) = ϕ s₀ (Φ_x u₁) :=
        (hϕ.agrees_on_elem i s₀ hs₀ (Φ_x u₁) hu₁_Ki).symm
      have he₂ : e_i (Φ_x u₂) = ϕ s₀ (Φ_x u₂) :=
        (hϕ.agrees_on_elem i s₀ hs₀ (Φ_x u₂) hu₂_Ki).symm
      exact e_i.injOn (hδ'_sub hu₁.1).2.1 (hδ'_sub hu₂.1).2.1
        (he₁.trans (heq.trans he₂.symm))
    exact isLocalHomeomorphOn_singleton_of_halfBall_injOn hϕ.mapsTo_domain_s₀
      hϕ.continuousOn_s₀ hϕ.mapsTo_frontier_s₀ hxΩ
      hε_x hU_x hΦ_x_bij hΦ_x_cont hΦ_x0 hΦ_x_Ω hΦ_x_fr
      hε_y hU_y hΦ_y_bij hΦ_y_cont hΦ_y0 hΦ_y_Ω hΦ_y_fr
      hδ'_pos hδ'_le hmaps_Uy hmaps_nfr hinj_half

end Papers.arxiv_2609_18308
