module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_13476.PositiveModeAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hellmann--Feynman Derivative and Quotient Perturbation Limit (Lemma 1)

This module formalizes the second half of Section 2 of Koyar Afrasyab, *"Edge-addition
monotonicity of positive $p$-energy fails for every $p \ge 1$"* (`arXiv:2609.13476`), proving the
Hellmann--Feynman derivative formula for simple eigenvalues of $B_t(n, d)$ and deriving Lemma 1
(`lem:limit`, `\eqref{eq:limit}`).

## Main declarations

- `Papers.arxiv_2609_13476.hasDerivAt_eigenvalues₀_chainQuotientMatrix`: elementary
  second-order Rayleigh--Parseval proof of the Hellmann--Feynman derivative
  $\frac{d}{dt}\lambda_m(B_t(n, d)) = 2 v_0 v_{k + 1}$ at any separated eigenvalue.
- `Papers.arxiv_2609_13476.tendsto_pos_mode_energy_sub`: convergence of the normalized
  $p$-energy increment $(\lambda_m(B_1)^p - \lambda_m(B_0)^p) / n^{p - 2}$ for each positive limit
  mode `m < limitPosCount k c`.
- `Papers.arxiv_2609_13476.tendsto_matrixPosEnergy_chainQuotientMatrix_sub`: quotient matrix
  perturbation limit
  `(matrixPosEnergy B₁ p - matrixPosEnergy B₀ p) / n ^ (p - 2) → 2 * p * (Q_+^{p-3})_{0,k-1}`.
- `Papers.arxiv_2609_13476.tendsto_posEnergy_generalChainGraph_sub`: Lemma 1 for general
  `d n`-regular chain graphs.
- `Papers.arxiv_2609_13476.tendsto_posEnergy_chainGraph_sub`: Lemma 1 for the canonical
  circulant chain graphs `chainGraphOne` and `chainGraphZero`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`, Section 2, Lemma 1  and
`\eqref{eq:limit}`, lines 106–239):
- Hellmann--Feynman identity (lines 190–194): `hasDerivAt_eigenvalues₀_chainQuotientMatrix`.
- Uniform derivative integration for positive modes and vanishing of negative/stray modes (lines
  195–239): `tendsto_pos_mode_energy_sub`, `tendsto_matrixPosEnergy_chainQuotientMatrix_sub`.
- Graph-level quotient perturbation limit `\eqref{eq:limit}` (lines 106–118):
  `tendsto_posEnergy_generalChainGraph_sub`, `tendsto_posEnergy_chainGraph_sub`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_13476

/-! ### 1. Elementary Hellmann--Feynman Derivative for $B_t(n, d)$ -/

section HellmannFeynman

open scoped Matrix.Norms.L2Operator

private lemma fin_k_add_two_cases {k : ℕ} (p : Fin (k + 2)) :
    p = 0 ∨ p = ⟨k + 1, by omega⟩ ∨ ∃ i : Fin k, p = ⟨i.val + 1, by omega⟩ := by
  by_cases hp0 : p.val = 0
  · exact Or.inl (Fin.ext hp0)
  · by_cases hpk : p.val = k + 1
    · exact Or.inr (Or.inl (Fin.ext hpk))
    · exact Or.inr (Or.inr ⟨⟨p.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩)

private def endpointPerturbMatrix (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun p q ↦
    if (p.val = 0 ∧ q.val = k + 1) ∨ (p.val = k + 1 ∧ q.val = 0) then 1 else 0

private lemma chainQuotientMatrix_sub_eq (k n d : ℕ) (t t₀ : ℝ) :
    chainQuotientMatrix k n d t - chainQuotientMatrix k n d t₀ =
      (t - t₀) • endpointPerturbMatrix k := by
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, endpointPerturbMatrix,
    Matrix.of_apply]
  rcases fin_k_add_two_cases p with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases fin_k_add_two_cases q with rfl | rfl | ⟨j, rfl⟩ <;>
    solve | simp | simp [j.isLt.ne] | simp [i.isLt.ne]

private lemma endpointPerturbMatrix_mulVec_zero {k : ℕ} (x : Fin (k + 2) → ℝ) :
    (endpointPerturbMatrix k *ᵥ x) 0 = x ⟨k + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, endpointPerturbMatrix, Matrix.of_apply]
  rw [sum_fin_add_two]; simp [fun i : Fin k ↦ i.isLt.ne]

private lemma endpointPerturbMatrix_mulVec_last {k : ℕ} (x : Fin (k + 2) → ℝ) :
    (endpointPerturbMatrix k *ᵥ x) ⟨k + 1, by omega⟩ = x 0 := by
  simp only [Matrix.mulVec, dotProduct, endpointPerturbMatrix, Matrix.of_apply]
  rw [sum_fin_add_two]; simp

private lemma endpointPerturbMatrix_mulVec_block {k : ℕ} (x : Fin (k + 2) → ℝ) (i : Fin k) :
    (endpointPerturbMatrix k *ᵥ x) ⟨i.val + 1, by omega⟩ = 0 := by
  simp only [Matrix.mulVec, dotProduct, endpointPerturbMatrix, Matrix.of_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp [i.isLt.ne]

private lemma norm_toEuclideanLin_endpointPerturbMatrix_le {k : ℕ}
    (v : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖(endpointPerturbMatrix k).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hsq : ‖(endpointPerturbMatrix k).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    rw [sum_fin_add_two (fun p ↦ ((endpointPerturbMatrix k *ᵥ ⇑v) p) ^ 2),
      sum_fin_add_two (fun p ↦ (v p) ^ 2), endpointPerturbMatrix_mulVec_zero,
      endpointPerturbMatrix_mulVec_last, Finset.sum_eq_zero fun i _ ↦ by
        rw [endpointPerturbMatrix_mulVec_block]; norm_num, add_zero]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
      fun i _ ↦ sq_nonneg (v ⟨i.val + 1, by omega⟩)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

private lemma l2_opNorm_endpointPerturbMatrix_le (k : ℕ) : ‖endpointPerturbMatrix k‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖(endpointPerturbMatrix k).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [one_mul]; exact norm_toEuclideanLin_endpointPerturbMatrix_le v

private lemma inner_toEuclideanLin_endpointPerturbMatrix {k : ℕ}
    (a b : EuclideanSpace ℝ (Fin (k + 2))) :
    ⟪a, (endpointPerturbMatrix k).toEuclideanLin b⟫_ℝ =
      a 0 * b ⟨k + 1, by omega⟩ + a ⟨k + 1, by omega⟩ * b 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change ∑ p : Fin (k + 2), a p * (endpointPerturbMatrix k *ᵥ ⇑b) p = _
  rw [sum_fin_add_two, endpointPerturbMatrix_mulVec_zero, endpointPerturbMatrix_mulVec_last,
    Finset.sum_eq_zero fun i _ ↦ by rw [endpointPerturbMatrix_mulVec_block, mul_zero], add_zero]

/-- **Hellmann--Feynman derivative** for a simple (separated) eigenvalue of
`chainQuotientMatrix k n d t` with respect to `t` (`main.tex`, lines 190--194), proved via
elementary Weyl perturbation and Parseval expansion. -/
theorem hasDerivAt_eigenvalues₀_chainQuotientMatrix {k n d : ℕ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (m : Fin (Fintype.card (Fin (k + 2))))
    (hsep : ∀ l : Fin (Fintype.card (Fin (k + 2))), l ≠ m →
      δ ≤ |(isHermitian_chainQuotientMatrix k n d t₀).eigenvalues₀ l -
        (isHermitian_chainQuotientMatrix k n d t₀).eigenvalues₀ m|)
    (v₀ : EuclideanSpace ℝ (Fin (k + 2))) (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : chainQuotientMatrix k n d t₀ *ᵥ ⇑v₀ =
      (isHermitian_chainQuotientMatrix k n d t₀).eigenvalues₀ m • ⇑v₀) :
    HasDerivAt (fun t ↦ (isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m)
      (2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩) t₀ := by
  classical
  set B₀ := chainQuotientMatrix k n d t₀
  set hB₀ := isHermitian_chainQuotientMatrix k n d t₀
  set μ₀ := hB₀.eigenvalues₀ m
  set E := endpointPerturbMatrix k
  let E_vec : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    E.toEuclideanLin
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (k + 2))))
  let b₀ : OrthonormalBasis (Fin (Fintype.card (Fin (k + 2)))) ℝ
      (EuclideanSpace ℝ (Fin (k + 2))) := hB₀.eigenvectorBasis.reindex e.symm
  have hb₀_eig : ∀ l, B₀.toEuclideanLin (b₀ l) = hB₀.eigenvalues₀ l • b₀ l := fun l ↦ by
    have hbl : b₀ l = hB₀.eigenvectorBasis (e l) :=
      OrthonormalBasis.reindex_apply hB₀.eigenvectorBasis e.symm l
    apply WithLp.ofLp_injective 2
    rw [hbl]
    change B₀ *ᵥ ⇑(hB₀.eigenvectorBasis (e l)) = hB₀.eigenvalues₀ l • ⇑(hB₀.eigenvectorBasis (e l))
    rw [hB₀.mulVec_eigenvectorBasis (e l), hB₀.eigenvalues_apply_equivOfCardEq l]
  have hsymm₀ : B₀.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB₀
  have hB₀_inner : ∀ l u, ⟪b₀ l, B₀.toEuclideanLin u⟫_ℝ = hB₀.eigenvalues₀ l * ⟪b₀ l, u⟫_ℝ := by
    intro l u
    rw [← hsymm₀ (b₀ l) u, hb₀_eig l, inner_smul_left, starRingEnd_apply, star_trivial]
  have hv₀_lin : B₀.toEuclideanLin v₀ = μ₀ • v₀ := by
    apply WithLp.ofLp_injective 2; exact hv₀_eig
  have hv₀_orth : ∀ l, l ≠ m → ⟪b₀ l, v₀⟫_ℝ = 0 := fun l hlm ↦ by
    have h1 : ⟪b₀ l, B₀.toEuclideanLin v₀⟫_ℝ = μ₀ * ⟪b₀ l, v₀⟫_ℝ := by
      rw [hv₀_lin, inner_smul_right]
    have h2 := hB₀_inner l v₀
    have hne : hB₀.eigenvalues₀ l - μ₀ ≠ 0 := by
      have hg := hsep l hlm
      intro h; rw [h, abs_zero] at hg; linarith
    have hzero : (hB₀.eigenvalues₀ l - μ₀) * ⟪b₀ l, v₀⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hne
  have hv₀_repr : v₀ = ⟪b₀ m, v₀⟫_ℝ • b₀ m := by
    have hrep := b₀.sum_repr' v₀
    rw [Finset.sum_eq_single m (fun l _ hlm ↦ by rw [hv₀_orth l hlm, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)] at hrep
    exact hrep.symm
  have hc₀_sq : ⟪b₀ m, v₀⟫_ℝ ^ 2 = 1 := by
    have h1 : ‖v₀‖ ^ 2 = 1 := by rw [hv₀_norm, one_pow]
    rw [hv₀_repr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      b₀.orthonormal.norm_eq_one m, one_pow, mul_one] at h1
    exact h1
  have hd₀_eq : 2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩ = ⟪b₀ m, E_vec (b₀ m)⟫_ℝ := by
    have h1 : 2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩ = ⟪v₀, E_vec v₀⟫_ℝ := by
      rw [inner_toEuclideanLin_endpointPerturbMatrix]; ring
    rw [h1, hv₀_repr, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, ← mul_assoc, ← sq, hc₀_sq, one_mul]
  have hquad : ∀ t : ℝ, |t - t₀| < δ / 4 →
      |((isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m - μ₀) -
        (t - t₀) * (2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩)| ≤ (4 / δ) * |t - t₀| ^ 2 := by
    intro t ht
    set Bt := chainQuotientMatrix k n d t
    set hBt := isHermitian_chainQuotientMatrix k n d t
    set μt := hBt.eigenvalues₀ m
    set v₁ : EuclideanSpace ℝ (Fin (k + 2)) := hBt.eigenvectorBasis (e m)
    have hv₁_norm : ‖v₁‖ = 1 := hBt.eigenvectorBasis.orthonormal.norm_eq_one (e m)
    have hv₁_lin : Bt.toEuclideanLin v₁ = μt • v₁ := by
      apply WithLp.ofLp_injective 2
      change Bt *ᵥ ⇑(hBt.eigenvectorBasis (e m)) = μt • ⇑v₁
      rw [hBt.mulVec_eigenvectorBasis (e m), hBt.eigenvalues_apply_equivOfCardEq m]
    have hnorm_sub : ‖Bt - B₀‖ ≤ |t - t₀| := by
      rw [chainQuotientMatrix_sub_eq, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (l2_opNorm_endpointPerturbMatrix_le k)
    have hweyl : |μt - μ₀| ≤ |t - t₀| := (hBt.abs_eigenvalues₀_sub_le_norm hB₀ m).trans hnorm_sub
    have hproj : ∀ l, (μt - hB₀.eigenvalues₀ l) * ⟪b₀ l, v₁⟫_ℝ =
        (t - t₀) * ⟪b₀ l, E_vec v₁⟫_ℝ := fun l ↦ by
      have hmat : (Bt - B₀).toEuclideanLin v₁ = (t - t₀) • E_vec v₁ := by
        apply WithLp.ofLp_injective 2
        change (Bt - B₀) *ᵥ ⇑v₁ = ((t - t₀) • E_vec v₁).ofLp
        rw [chainQuotientMatrix_sub_eq, Matrix.smul_mulVec]; rfl
      have hsub : (Bt - B₀).toEuclideanLin v₁ = μt • v₁ - B₀.toEuclideanLin v₁ := by
        apply WithLp.ofLp_injective 2
        change (Bt - B₀) *ᵥ ⇑v₁ = (μt • v₁ - B₀.toEuclideanLin v₁).ofLp
        rw [Matrix.sub_mulVec]; congr 1
        exact congrArg WithLp.ofLp hv₁_lin
      have h1 := congrArg (fun u ↦ ⟪b₀ l, u⟫_ℝ) (hsub.symm.trans hmat)
      rw [inner_sub_right, inner_smul_right, hB₀_inner, inner_smul_right] at h1
      linarith
    set c : ℝ := ⟪b₀ m, v₁⟫_ℝ
    set w : EuclideanSpace ℝ (Fin (k + 2)) := v₁ - c • b₀ m
    have hw_inner_m : ⟪b₀ m, w⟫_ℝ = 0 := by
      simp [w, c, inner_sub_right, inner_smul_right, b₀.orthonormal.norm_eq_one m]
    have hw_inner_ne : ∀ l, l ≠ m → ⟪b₀ l, w⟫_ℝ = ⟪b₀ l, v₁⟫_ℝ := fun l hlm ↦ by
      simp [w, inner_sub_right, inner_smul_right,
        orthonormal_iff_ite.mp b₀.orthonormal l m, hlm]
    have hw_sq_sum : ‖w‖ ^ 2 = ∑ l ∈ Finset.univ.erase m, ⟪b₀ l, v₁⟫_ℝ ^ 2 := by
      have hp := b₀.sum_sq_norm_inner_right w
      simp only [Real.norm_eq_abs, sq_abs] at hp
      rw [← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hw_inner_m, sq, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [hw_inner_ne l (Finset.mem_erase.mp hl).1]
    have hc_sq : c ^ 2 + ‖w‖ ^ 2 = 1 := by
      have hp := b₀.sum_sq_norm_inner_right v₁
      simp only [Real.norm_eq_abs, sq_abs, hv₁_norm, one_pow] at hp
      rw [← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hw_sq_sum]
    have hw_sq_le : ‖w‖ ^ 2 ≤ (4 / δ ^ 2) * |t - t₀| ^ 2 := by
      have hterm : ∀ l ∈ Finset.univ.erase m,
          ⟪b₀ l, v₁⟫_ℝ ^ 2 ≤ (4 / δ ^ 2) * |t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2 := by
        intro l hl
        have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
        have hgap : δ / 2 ≤ |μt - hB₀.eigenvalues₀ l| := by
          have h1 := hsep l hlm
          have h2 : |hB₀.eigenvalues₀ l - μ₀| ≤ |hB₀.eigenvalues₀ l - μt| + |μt - μ₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (hB₀.eigenvalues₀ l - μt) (μt - μ₀)
          rw [abs_sub_comm (hB₀.eigenvalues₀ l) μt] at h2
          linarith
        have hmul : (δ / 2) * |⟪b₀ l, v₁⟫_ℝ| ≤ |t - t₀| * |⟪b₀ l, E_vec v₁⟫_ℝ| := by
          calc (δ / 2) * |⟪b₀ l, v₁⟫_ℝ|
              ≤ |μt - hB₀.eigenvalues₀ l| * |⟪b₀ l, v₁⟫_ℝ| :=
                mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
            _ = |(μt - hB₀.eigenvalues₀ l) * ⟪b₀ l, v₁⟫_ℝ| := (abs_mul _ _).symm
            _ = |(t - t₀) * ⟪b₀ l, E_vec v₁⟫_ℝ| := by rw [hproj l]
            _ = |t - t₀| * |⟪b₀ l, E_vec v₁⟫_ℝ| := abs_mul _ _
        have hsq := pow_le_pow_left₀ (by positivity) hmul 2
        rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs] at hsq
        have hsq' : (δ / 2) ^ 2 * ⟪b₀ l, v₁⟫_ℝ ^ 2 ≤ |t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2 := by
          simpa only [sq_abs] using hsq
        calc ⟪b₀ l, v₁⟫_ℝ ^ 2
            = (4 / δ ^ 2) * ((δ / 2) ^ 2 * ⟪b₀ l, v₁⟫_ℝ ^ 2) := by field_simp; ring
          _ ≤ (4 / δ ^ 2) * (|t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq' (by positivity)
          _ = (4 / δ ^ 2) * |t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2 := by ring
      rw [hw_sq_sum]
      calc ∑ l ∈ Finset.univ.erase m, ⟪b₀ l, v₁⟫_ℝ ^ 2
          ≤ ∑ l ∈ Finset.univ.erase m, (4 / δ ^ 2) * |t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ l : Fin (Fintype.card (Fin (k + 2))),
              (4 / δ ^ 2) * |t - t₀| ^ 2 * ⟪b₀ l, E_vec v₁⟫_ℝ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
        _ = (4 / δ ^ 2) * |t - t₀| ^ 2 * ‖E_vec v₁‖ ^ 2 := by
            rw [← Finset.mul_sum, ← b₀.sum_sq_norm_inner_right (E_vec v₁)]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ (4 / δ ^ 2) * |t - t₀| ^ 2 * 1 ^ 2 := by
            gcongr; exact (norm_toEuclideanLin_endpointPerturbMatrix_le v₁).trans_eq hv₁_norm
        _ = (4 / δ ^ 2) * |t - t₀| ^ 2 := by ring
    have hw_le : ‖w‖ ≤ (2 / δ) * |t - t₀| :=
      (abs_le_of_sq_le_sq' (hw_sq_le.trans_eq (by ring)) (by positivity)).2
    have hc_half : 1 / 2 ≤ |c| := by
      have hw_quarter : ‖w‖ ^ 2 ≤ 1 / 4 :=
        (hw_sq_le.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) ht.le 2) (by positivity))).trans_eq (by field_simp)
      have hcsq_ge : (1 / 2 : ℝ) ^ 2 ≤ c ^ 2 := by linarith
      rw [← sq_abs c] at hcsq_ge; nlinarith [abs_nonneg c]
    have hdiff_c : ((μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ) * c =
        (t - t₀) * ⟪b₀ m, E_vec w⟫_ℝ := by
      have hm_proj := hproj m
      have hw_split : E_vec v₁ = c • E_vec (b₀ m) + E_vec w := by
        simp only [w, map_sub, map_smul]; abel
      rw [hw_split, inner_add_right, inner_smul_right] at hm_proj; linarith
    have hinner_w : |⟪b₀ m, E_vec w⟫_ℝ| ≤ (2 / δ) * |t - t₀| :=
      (Real.norm_eq_abs ⟪b₀ m, E_vec w⟫_ℝ ▸ (norm_inner_le_norm (b₀ m) (E_vec w)).trans_eq
        (by rw [b₀.orthonormal.norm_eq_one m, one_mul])).trans
          ((norm_toEuclideanLin_endpointPerturbMatrix_le w).trans hw_le)
    have hmul_bd : (1 / 2) * |(μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ| ≤
        (2 / δ) * |t - t₀| ^ 2 := by
      calc (1 / 2) * |(μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ|
          ≤ |c| * |(μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ| :=
            mul_le_mul_of_nonneg_right hc_half (abs_nonneg _)
        _ = |t - t₀| * |⟪b₀ m, E_vec w⟫_ℝ| := by rw [mul_comm, ← abs_mul, hdiff_c, abs_mul]
        _ ≤ |t - t₀| * ((2 / δ) * |t - t₀|) := mul_le_mul_of_nonneg_left hinner_w (abs_nonneg _)
        _ = (2 / δ) * |t - t₀| ^ 2 := by ring
    rw [hd₀_eq]
    calc |(μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ|
        = 2 * ((1 / 2) * |(μt - μ₀) - (t - t₀) * ⟪b₀ m, E_vec (b₀ m)⟫_ℝ|) := by ring
      _ ≤ 2 * ((2 / δ) * |t - t₀| ^ 2) := mul_le_mul_of_nonneg_left hmul_bd (by norm_num)
      _ = (4 / δ) * |t - t₀| ^ 2 := by ring
  rw [hasDerivAt_iff_tendsto]
  have hmem : ∀ᶠ t in 𝓝 t₀, |t - t₀| < δ / 4 :=
    Filter.Eventually.mono (Metric.ball_mem_nhds t₀ (show 0 < δ / 4 by positivity))
      fun t ht ↦ by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hupper : ∀ᶠ t in 𝓝 t₀,
      ‖t - t₀‖⁻¹ * ‖(isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m - μ₀ -
        (t - t₀) • (2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩)‖ ≤ (4 / δ) * |t - t₀| := by
    filter_upwards [hmem] with t ht
    simp only [Real.norm_eq_abs, smul_eq_mul]
    by_cases ht0 : t = t₀
    · subst ht0; simp
    · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht0)
      calc |t - t₀|⁻¹ * |((isHermitian_chainQuotientMatrix k n d t).eigenvalues₀ m - μ₀) -
            (t - t₀) * (2 * v₀ 0 * v₀ ⟨k + 1, by omega⟩)|
          ≤ |t - t₀|⁻¹ * ((4 / δ) * |t - t₀| ^ 2) :=
            mul_le_mul_of_nonneg_left (hquad t ht) (inv_nonneg.mpr hpos.le)
        _ = (4 / δ) * |t - t₀| := by field_simp
  have hzero : Tendsto (fun t : ℝ ↦ (4 / δ) * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ (4 / δ) * |t - t₀|) (𝓝 t₀) (𝓝 ((4 / δ) * |t₀ - t₀|)) :=
      tendsto_const_nhds.mul ((continuous_id.sub continuous_const).abs.tendsto t₀)
    simpa only [sub_self, abs_zero, mul_zero] using hlim
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) hupper hzero

end HellmannFeynman

/-! ### 2. Positive-Mode Integration, Negative/Stray Vanishing, and Lemma 1 (`lem:limit`) -/

section QuotientPerturbationLimit

private lemma tendsto_fin_sum {m : ℕ} {f : Fin m → ℕ → ℝ} {L : Fin m → ℝ}
    (hf : ∀ i : Fin m, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun n ↦ ∑ i : Fin m, f i n) atTop (nhds (∑ i : Fin m, L i)) := by
  classical
  have hgen : ∀ s : Finset (Fin m),
      Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, L i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a).add ih
  exact hgen Finset.univ

/-- For every positive limit mode `m < limitPosCount k c`, the normalized difference of $p$-th
powers converges to `2 * p * θ_j ^ (p - 3) * w_j(0) * w_j(k - 1)` (`main.tex`,
`\eqref{eq:uniform-derivative}`). -/
theorem tendsto_pos_mode_energy_sub {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ} {c p : ℝ}
    (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) (hp : 2 < p)
    (m : Fin (Fintype.card (Fin (k + 2)))) (hm : m.val < limitPosCount k c) :
    let j : Fin k := ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
    Tendsto (fun n : ℕ ↦
      ((if 0 < (isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m) ^ p else 0) -
       (if 0 < (isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m) ^ p else 0)) /
        (n : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * (limitQuotientEigenvalue k c j) ^ (p - 3) *
        pathSineVec k j ⟨0, by omega⟩ * pathSineVec k j ⟨k - 1, by omega⟩)) := by
  classical
  dsimp only
  set j : Fin k := ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
  set θ := limitQuotientEigenvalue k c j
  set γ := spectralGap k c
  have hγ : 0 < γ := spectralGap_pos hk hc0 hQ
  have hθ_pos : 0 < θ := (limitQuotientEigenvalue_pos_iff hc0 j).mpr hm
  let P_lim : ℝ :=
    pathSineVec k j ⟨0, by omega⟩ * pathSineVec k j ⟨k - 1, by omega⟩ / θ ^ 2
  have hlim_eq : 2 * p * θ ^ (p - 3) * pathSineVec k j ⟨0, by omega⟩ *
      pathSineVec k j ⟨k - 1, by omega⟩ = 2 * p * θ ^ (p - 1) * P_lim := by
    have hrpow : θ ^ (p - 3) = θ ^ (p - 1) / θ ^ 2 := by
      rw [show p - 3 = (p - 1) - 2 by ring, Real.rpow_sub hθ_pos,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [P_lim]; rw [hrpow]; ring
  rw [hlim_eq, Metric.tendsto_atTop]
  intro ε hε
  have hcont_pow : ContinuousAt (fun x : ℝ ↦ x ^ (p - 1)) θ :=
    Real.continuousAt_rpow_const θ (p - 1) (Or.inl hθ_pos.ne')
  have hη₁_pos : 0 < ε / (4 * p * (|P_lim| + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hpow_close⟩ := Metric.continuousAt_iff.mp hcont_pow _ hη₁_pos
  set η₂ : ℝ := min 1 (ε / (4 * p * (θ ^ (p - 1) + 1)))
  have hη₂_pos : 0 < η₂ := by positivity
  obtain ⟨hsep_ev, hasymp⟩ := pos_mode_uniform_asymp hk hc0 hd hQ m hm
  have hm_eq : (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m = θ := by
    rw [eigenvalues₀_limitPaddedMatrix_eq hc0 hQ m, dite_eq_left hm]
  have hweyl := tendsto_uniform_eigenvalues₀_scaledQuotientMatrix k hd hδ₁
  have hall := (Filter.eventually_ge_atTop 1).and (hsep_ev.and (hweyl.and (hasymp η₂ hη₂_pos)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun n hnN ↦ ?_⟩
  obtain ⟨hn, hs, hw, ha⟩ := hN n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (k + 2))))
  let f : ℝ → ℝ := fun t ↦ ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p
  let f' : ℝ → ℝ := fun t ↦
    let hB := isHermitian_chainQuotientMatrix k n (d n) t
    let v : EuclideanSpace ℝ (Fin (k + 2)) := hB.eigenvectorBasis (e m)
    (2 * v 0 * v ⟨k + 1, by omega⟩) * p * (hB.eigenvalues₀ m) ^ (p - 1)
  have hpos_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m := fun t ht ↦ by
    rw [eigenvalues₀_chainQuotientMatrix_eq hn t m]
    exact mul_pos hn_pos (lt_of_lt_of_le hγ (hs t ht).1)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    set hB := isHermitian_chainQuotientMatrix k n (d n) t
    set v : EuclideanSpace ℝ (Fin (k + 2)) := hB.eigenvectorBasis (e m)
    have hv_eig : chainQuotientMatrix k n (d n) t *ᵥ ⇑v = hB.eigenvalues₀ m • ⇑v := by
      dsimp [v]; rw [← hB.eigenvalues_apply_equivOfCardEq m]; exact hB.mulVec_eigenvectorBasis (e m)
    have hsep_n : ∀ l, l ≠ m → (n : ℝ) * γ ≤ |hB.eigenvalues₀ l - hB.eigenvalues₀ m| := by
      intro l hlm
      rw [eigenvalues₀_chainQuotientMatrix_eq hn t l, eigenvalues₀_chainQuotientMatrix_eq hn t m,
        ← mul_sub, abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left ((hs t ht).2 l hlm) hn_pos.le
    exact (hasDerivAt_eigenvalues₀_chainQuotientMatrix (show 0 < (n : ℝ) * γ by positivity) m
      hsep_n v (hB.eigenvectorBasis.orthonormal.norm_eq_one (e m)) hv_eig).rpow_const
      (Or.inl (hpos_t t ht).ne')
  obtain ⟨t, ht_oo, ht_eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht_oo
  have hdiff_eq :
      (if 0 < (isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m) ^ p else 0) -
       (if 0 < (isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m) ^ p else 0) =
      f' t := by
    simp only [hpos_t 1 ⟨zero_le_one, le_rfl⟩, hpos_t 0 ⟨le_rfl, zero_le_one⟩, ↓reduceIte]
    simpa [f, sub_zero, div_one] using ht_eq.symm
  set hBt := isHermitian_chainQuotientMatrix k n (d n) t
  set hBs := isHermitian_scaledQuotientMatrix k n (d n) t
  set vt : EuclideanSpace ℝ (Fin (k + 2)) := hBt.eigenvectorBasis (e m)
  have hvt_norm : ‖vt‖ = 1 := hBt.eigenvectorBasis.orthonormal.norm_eq_one (e m)
  have hvt_eig : scaledQuotientMatrix k n (d n) t *ᵥ ⇑vt = hBs.eigenvalues₀ m • ⇑vt := by
    have h1 : chainQuotientMatrix k n (d n) t *ᵥ ⇑vt = hBt.eigenvalues₀ m • ⇑vt := by
      dsimp [vt]; rw [← hBt.eigenvalues_apply_equivOfCardEq m]
      exact hBt.mulVec_eigenvectorBasis (e m)
    have h2 : scaledQuotientMatrix k n (d n) t *ᵥ ⇑vt =
        ((1 : ℝ) / (n : ℝ)) • (chainQuotientMatrix k n (d n) t *ᵥ ⇑vt) := by
      rw [scaledQuotientMatrix_def, Matrix.smul_mulVec]
    rw [h2, h1, smul_smul]; congr 1; rw [eigenvalues₀_chainQuotientMatrix_eq hn t m]; field_simp
  have hμ_ge : 0 ≤ hBs.eigenvalues₀ m := (hγ.le).trans (hs t ht_cc).1
  have hrpow_mul : (hBt.eigenvalues₀ m) ^ (p - 1) / (n : ℝ) ^ (p - 2) =
      (n : ℝ) * (hBs.eigenvalues₀ m) ^ (p - 1) := by
    rw [eigenvalues₀_chainQuotientMatrix_eq hn t m, Real.mul_rpow hn_pos.le hμ_ge]
    have hdiv : (n : ℝ) ^ (p - 1) / (n : ℝ) ^ (p - 2) = (n : ℝ) := by
      rw [← Real.rpow_sub hn_pos, show (p - 1) - (p - 2) = (1 : ℝ) by ring, Real.rpow_one]
    rw [mul_div_right_comm, hdiv]
  have hexpr : f' t / (n : ℝ) ^ (p - 2) =
      2 * p * (hBs.eigenvalues₀ m) ^ (p - 1) * ((n : ℝ) * vt 0 * vt ⟨k + 1, by omega⟩) := by
    dsimp only [f']
    rw [mul_div_assoc, hrpow_mul]; ring
  rw [hdiff_eq, hexpr, Real.dist_eq]
  set μ := hBs.eigenvalues₀ m
  set P_n := (n : ℝ) * vt 0 * vt ⟨k + 1, by omega⟩
  have hpow_lt : |μ ^ (p - 1) - θ ^ (p - 1)| < ε / (4 * p * (|P_lim| + 1)) := by
    simpa [Real.dist_eq, hm_eq] using
      hpow_close (by simpa [Real.dist_eq, hm_eq] using hw t ht_cc m)
  have hP_lt : |P_n - P_lim| < η₂ := ha t ht_cc vt hvt_norm hvt_eig
  have hP_bd : |P_n| ≤ |P_lim| + 1 := by
    linarith [abs_sub_abs_le_abs_sub P_n P_lim, hP_lt.le,
      min_le_left 1 (ε / (4 * p * (θ ^ (p - 1) + 1)))]
  have hP_eta : |P_n - P_lim| < ε / (4 * p * (θ ^ (p - 1) + 1)) :=
    hP_lt.trans_le (min_le_right _ _)
  have hsplit : 2 * p * μ ^ (p - 1) * P_n - 2 * p * θ ^ (p - 1) * P_lim =
      2 * p * ((μ ^ (p - 1) - θ ^ (p - 1)) * P_n + θ ^ (p - 1) * (P_n - P_lim)) := by ring
  rw [hsplit, abs_mul, abs_of_pos (show 0 < 2 * p by positivity)]
  have htri : |(μ ^ (p - 1) - θ ^ (p - 1)) * P_n + θ ^ (p - 1) * (P_n - P_lim)| ≤
      |μ ^ (p - 1) - θ ^ (p - 1)| * (|P_lim| + 1) + (θ ^ (p - 1) + 1) * |P_n - P_lim| := by
    calc |(μ ^ (p - 1) - θ ^ (p - 1)) * P_n + θ ^ (p - 1) * (P_n - P_lim)|
        ≤ |(μ ^ (p - 1) - θ ^ (p - 1)) * P_n| + |θ ^ (p - 1) * (P_n - P_lim)| := abs_add_le _ _
      _ = |μ ^ (p - 1) - θ ^ (p - 1)| * |P_n| + θ ^ (p - 1) * |P_n - P_lim| := by
          rw [abs_mul (μ ^ (p - 1) - θ ^ (p - 1)) P_n, abs_mul (θ ^ (p - 1)) (P_n - P_lim),
            abs_of_nonneg (Real.rpow_nonneg hθ_pos.le _)]
      _ ≤ |μ ^ (p - 1) - θ ^ (p - 1)| * (|P_lim| + 1) + (θ ^ (p - 1) + 1) * |P_n - P_lim| := by
          gcongr; linarith
  have hterm1 : 2 * p * (|μ ^ (p - 1) - θ ^ (p - 1)| * (|P_lim| + 1)) < ε / 2 :=
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpow_lt (by positivity))
      (by positivity)).trans_eq (by field_simp; ring)
  have hterm2 : 2 * p * ((θ ^ (p - 1) + 1) * |P_n - P_lim|) < ε / 2 :=
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hP_eta (by positivity))
      (by positivity)).trans_eq (by field_simp; ring)
  linarith [mul_le_mul_of_nonneg_left htri (show 0 ≤ 2 * p by positivity)]

private lemma tendsto_neg_mode_energy_zero {k : ℕ} {d : ℕ → ℕ} {c p : ℝ}
    (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    (m : Fin (Fintype.card (Fin (k + 2)))) (hm : limitPosCount k c + 2 ≤ m.val)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      (if 0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p else 0) /
        (n : ℝ) ^ (p - 2))
      atTop (nhds 0) := by
  have hneg := eigenvalues₀_limitPaddedMatrix_neg hc0 hQ hm
  have hweyl := tendsto_uniform_eigenvalues₀_scaledQuotientMatrix k hd
    (show 0 < -(isHermitian_limitPaddedMatrix k c).eigenvalues₀ m by linarith)
  have hev : ∀ᶠ n : ℕ in atTop,
      (if 0 < (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m
        then ((isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m) ^ p else 0) /
        (n : ℝ) ^ (p - 2) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hweyl] with n hn hwn
    have hμ_neg : (isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m < 0 := by
      linarith [(abs_lt.mp (hwn t ht m)).2]
    have hlam_neg : (isHermitian_chainQuotientMatrix k n (d n) t).eigenvalues₀ m < 0 := by
      rw [eigenvalues₀_chainQuotientMatrix_eq hn t m]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) hμ_neg
    simp [not_lt_of_ge hlam_neg.le]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Lemma 1 (`lem:limit`, `\eqref{eq:limit}`), quotient-matrix form**: for `k ≥ 2`, `p > 2`,
`d n / n → c > 0`, and `limitQuotient k c` invertible,
`(matrixPosEnergy (B_1) p - matrixPosEnergy (B_0) p) / n ^ (p - 2)` converges to
`2 * p * (Q_+^{p - 3})_{0, k - 1}`. -/
theorem tendsto_matrixPosEnergy_chainQuotientMatrix_sub {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ}
    {c p : ℝ} (hc0 : 0 < c) (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) (hp : 2 < p) :
    Tendsto (fun n : ℕ ↦
      (matrixPosEnergy (isHermitian_chainQuotientMatrix k n (d n) 1) p -
        matrixPosEnergy (isHermitian_chainQuotientMatrix k n (d n) 0) p) /
        (n : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * posSpectralPower (isHermitian_limitQuotient k c) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩)) := by
  let f : Fin (Fintype.card (Fin (k + 2))) → ℕ → ℝ := fun m n ↦
    ((if 0 < (isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m
      then ((isHermitian_chainQuotientMatrix k n (d n) 1).eigenvalues₀ m) ^ p else 0) -
     (if 0 < (isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m
      then ((isHermitian_chainQuotientMatrix k n (d n) 0).eigenvalues₀ m) ^ p else 0)) /
      (n : ℝ) ^ (p - 2)
  let L : Fin (Fintype.card (Fin (k + 2))) → ℝ := fun m ↦
    if hm : m.val < limitPosCount k c then
      let j : Fin k := ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
      2 * p * (limitQuotientEigenvalue k c j) ^ (p - 3) *
        pathSineVec k j ⟨0, by omega⟩ * pathSineVec k j ⟨k - 1, by omega⟩
    else 0
  have heq_fn : (fun n : ℕ ↦
      (matrixPosEnergy (isHermitian_chainQuotientMatrix k n (d n) 1) p -
        matrixPosEnergy (isHermitian_chainQuotientMatrix k n (d n) 0) p) /
        (n : ℝ) ^ (p - 2)) = fun n ↦ ∑ m : Fin (Fintype.card (Fin (k + 2))), f m n := by
    ext n
    rw [matrixPosEnergy_eq_sum_eigenvalues₀, matrixPosEnergy_eq_sum_eigenvalues₀,
      ← Finset.sum_sub_distrib, Finset.sum_div]
  have hmode : ∀ m, Tendsto (f m) atTop (nhds (L m)) := fun m ↦ by
    by_cases hm : m.val < limitPosCount k c
    · simpa [f, L, hm] using tendsto_pos_mode_energy_sub hk hc0 hd hQ hp m hm
    · by_cases hm2 : m.val < limitPosCount k c + 2
      · simp only [L, hm, ↓reduceDIte]
        have h1 := tendsto_stray_mode_energy_zero hk hc0 hd hQ hp m (by omega) hm2 1
          ⟨zero_le_one, le_rfl⟩
        have h0 := tendsto_stray_mode_energy_zero hk hc0 hd hQ hp m (by omega) hm2 0
          ⟨le_rfl, zero_le_one⟩
        simpa [f, sub_div] using h1.sub h0
      · simp only [L, hm, ↓reduceDIte]
        have h1 := tendsto_neg_mode_energy_zero (p := p) hc0 hd hQ m (by omega) 1
          ⟨zero_le_one, le_rfl⟩
        have h0 := tendsto_neg_mode_energy_zero (p := p) hc0 hd hQ m (by omega) 0
          ⟨le_rfl, zero_le_one⟩
        simpa [f, sub_div] using h1.sub h0
  have hsum_L : ∑ m : Fin (Fintype.card (Fin (k + 2))), L m =
      2 * p * posSpectralPower (isHermitian_limitQuotient k c) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩ := by
    rw [posSpectralPower_limitQuotient_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin (k + 2))).symm.toEquiv
      (fun m : Fin (k + 2) ↦ L ⟨m.val, by simp⟩) L (fun _ ↦ rfl)]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hL_cast : ∀ (m : Fin (k + 2)), k ≤ m.val → L ⟨m.val, by simp⟩ = 0 := fun m hm ↦ by
      have : ¬ m.val < limitPosCount k c := by have := limitPosCount_le k c; omega
      dsimp only [L]; rw [dite_eq_right this]
    rw [hL_cast (Fin.last (k + 1)) (by simp), hL_cast (Fin.last k).castSucc (by simp),
      add_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos_iff := limitQuotientEigenvalue_pos_iff hc0 j
    by_cases hj : j.val < limitPosCount k c
    · have hj_pos : 0 < limitQuotientEigenvalue k c j := hpos_iff.mpr hj
      dsimp only [L]; rw [dite_eq_left (by simpa using hj)]
      simp only [hj_pos, ↓reduceIte, Fin.val_castSucc, Fin.eta]; ring
    · have hj_le : ¬ 0 < limitQuotientEigenvalue k c j := fun h ↦ hj (hpos_iff.mp h)
      dsimp only [L]; rw [dite_eq_right (by simpa using hj)]
      simp only [hj_le, ↓reduceIte, zero_mul, mul_zero]
  rw [heq_fn, ← hsum_L]
  exact tendsto_fin_sum hmode

/-- **Lemma 1 (`lem:limit`, `\eqref{eq:limit}`), general regular-bipartite chain graphs**:
for any sequence `R n` of `d n`-regular bipartite relations (eventually in `n`) with
`d n / n → c ∈ (0, 1]` and `limitQuotient k c` invertible,
`(posEnergy (generalChainGraphOne n k (R n)) p -`
`posEnergy (generalChainGraphZero n k (R n)) p) / n ^ (p - 2)`
converges to `2 * p * (Q_+^{p - 3})_{0, k - 1}`. -/
theorem tendsto_posEnergy_generalChainGraph_sub {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ}
    {R : (n : ℕ) → Fin (k - 1) → Fin n → Fin n → Prop}
    (hR : ∀ᶠ n : ℕ in atTop, ∀ s : Fin (k - 1), IsRegularBipartiteRel (d n) (R n s))
    {c p : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) (hp : 2 < p) :
    Tendsto (fun n : ℕ ↦
      (posEnergy (generalChainGraphOne n k (R n)) p -
        posEnergy (generalChainGraphZero n k (R n)) p) / (n : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * posSpectralPower (isHermitian_limitQuotient k c) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩)) := by
  refine (tendsto_matrixPosEnergy_chainQuotientMatrix_sub hk hc.1 hd hQ hp).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hR] with n hn hRn
  rw [posEnergy_generalChainGraphOne_sub_generalChainGraphZero (by omega) hn hRn p]

/-- **Lemma 1 (`lem:limit`, `\eqref{eq:limit}`), circulant chain graphs**: specialization of
`tendsto_posEnergy_generalChainGraph_sub` to `chainGraphOne` and `chainGraphZero` when eventually
`d n ≤ n`. -/
theorem tendsto_posEnergy_chainGraph_sub {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ} {c p : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hd_le : ∀ᶠ n : ℕ in atTop, d n ≤ n)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0) (hp : 2 < p) :
    Tendsto (fun n : ℕ ↦
      (posEnergy (chainGraphOne n (d n) k) p -
        posEnergy (chainGraphZero n (d n) k) p) / (n : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * posSpectralPower (isHermitian_limitQuotient k c) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩)) := by
  refine (tendsto_matrixPosEnergy_chainQuotientMatrix_sub hk hc.1 hd hQ hp).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hd_le] with n hn hd_n
  rw [posEnergy_chainGraphOne_sub_chainGraphZero_of_le (by omega) hn hd_n p]

end QuotientPerturbationLimit

end Papers.arxiv_2609_13476
