/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24479.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Rank-One Spectral Perturbation and Two-Mode Secular Comparison

Formalization of Sections 4.1–4.2 of Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord
Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence*:
ascending eigenbases and modal resistance decompositions, rank-one interlacing and secular
equations (`\label{lem:lambda_update}`), a weighted `C_4` counterexample at `w = 0`, the gain
ceiling (`\label{lem:gain_ceiling}`), variational, monotonicity, concavity, Hellmann–Feynman
derivative, and penalty-limit theorems (`\label{thm:lambda_quant}`), higher-mode resolvent tails
(`\label{lem:two_mode_resistance}`), the two-mode secular comparison theorem
(`\label{thm:comparison_two_mode}`), and near-optimality (`\label{cor:ceiling_to_opt}`).

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Ascending eigenbasis & modal coefficients**: `ascEigenvectorBasis`, `ascEigenvectorBasis_def`,
  `mulVec_ascEigenvectorBasis`, `dotProduct_ascEigenvectorBasis`, `modalBeta`, `modalBeta_def`,
  `higherModeTail`, `higherModeTail_def`, `effRes_eq_sum_eigenbasis`.
- **Rank-one interlacing, secular equation & `C_4` counterexample**:
  `isHermitian_smul_vecMulVec`, `rankOne_eigenvaluesInc_interlaces`, `chordLaplacian_interlacing`,
  `secular_resolvent_iff_secular_spectral`, `secular_dichotomy_of_pos`,
  `exists_secular_dichotomy_false_at_zero`.
- **Gain ceiling**: `deltaGain_bounds`, `deltaGain_le_sq_of_fiedler`.
- **Variational, monotonicity, concavity, Hellmann–Feynman & penalty limit**:
  `algConn_chordLaplacian_eq_sInf`, `monotoneOn_algConn_chordLaplacian`,
  `concaveOn_algConn_chordLaplacian`, `hasDerivAt_algConn_chordLaplacian`,
  `tendsto_algConn_chordLaplacian_atTop`.
- **Two-mode comparison & near-optimality**: `higherModeTail_resolvent_le`,
  `two_mode_secular_comparison`, `sup_deltaGain_sub_le_ceiling_deficit`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`, Section 4.1–4.2:
- `\label{lem:lambda_update}` (`\eqref{eq:secular_resolvent}`, `\eqref{eq:secular_spectral}`,
  `\eqref{eq:interlacing_inequalities}`): `rankOne_eigenvaluesInc_interlaces`,
  `chordLaplacian_interlacing`, `secular_resolvent_iff_secular_spectral`,
  `secular_dichotomy_of_pos`.
- `\label{lem:gain_ceiling}`: `deltaGain_bounds`, `deltaGain_le_sq_of_fiedler` (interlacing holds
  for every Hermitian `L`).
- `\label{thm:lambda_quant}` (`\eqref{eq:var_lam_w}`): `algConn_chordLaplacian_eq_sInf`,
  `monotoneOn_algConn_chordLaplacian`, `concaveOn_algConn_chordLaplacian`,
  `hasDerivAt_algConn_chordLaplacian`, `tendsto_algConn_chordLaplacian_atTop` (stated under the
  general assumptions `3 \le n`, `L.PosSemidef`, and `L *ᵥ 1 = 0`).
- `\label{eq:T3_tail}`, `\label{lem:two_mode_resistance}` (`\eqref{eq:tail_resolvent_bound}`):
  `higherModeTail`, `higherModeTail_resolvent_le` (for any family `u`).
- `\label{thm:comparison_two_mode}` (`\eqref{eq:ceiling_deficit_gamma}`,
  `\eqref{eq:ceiling_deficit_wn}`): `two_mode_secular_comparison` (generalizes by omitting the
  redundant `\beta_1^2 \ge a_0 / n` and `T_{3+} \le A_0 n` assumptions, since `\beta_1^2 > 0`
  follows from `\gamma > 0`, `w > 0`, `\theta_0 \in (0, 1)`, and the dominance inequality).
- `\label{cor:ceiling_to_opt}` (`\eqref{eq:near_opt_from_ceiling}`):
  `sup_deltaGain_sub_le_ceiling_deficit` (generalized to any Hermitian `L`).

## Formalization notes

- In `\label{lem:lambda_update}`, the dichotomy requires `w > 0`: at `w = 0`, a simple eigenvalue
  `\mu` of `L` with `\beta_k \ne 0` (such as `\lambda_1 = 2` on the weighted 4-cycle `(2, 1, 2, 1)`
  with chord `(0, 2)`) violates both branches (`exists_secular_dichotomy_false_at_zero`).
-/

@[expose] public section

open ElectricalNetwork Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_24479

/-! ### 1. Ascending Eigenbasis, Modal Coefficients, and Resistance Expansion -/

section EigenbasisAndModes

variable {n : ℕ}

private lemma symm_dotProduct_mulVec {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ M.mulVec y = M.mulVec x ⬝ᵥ y := by
  have hT : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc x ⬝ᵥ M.mulVec y = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
    _ = (x ᵥ* Mᵀ) ⬝ᵥ y := by rw [hT]
    _ = M.mulVec x ⬝ᵥ y := by rw [Matrix.vecMul_transpose]

/-- Ascending orthonormal eigenbasis of a real Hermitian `n × n` matrix `L`, ordered so that the
`k`-th basis vector corresponds to `eigInc L k.val`. -/
noncomputable def ascEigenvectorBasis {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  hL.eigenvectorBasis.reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (Fin.revPerm.trans (finCongr (Fintype.card_fin n))))

theorem ascEigenvectorBasis_def {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    ascEigenvectorBasis hL =
      hL.eigenvectorBasis.reindex
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
          (Fin.revPerm.trans (finCongr (Fintype.card_fin n)))) := rfl

/-- Each vector `ascEigenvectorBasis hL k` is an eigenvector of `L` with eigenvalue
`eigInc L k.val`. -/
theorem mulVec_ascEigenvectorBasis {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (k : Fin n) :
    L *ᵥ ⇑(ascEigenvectorBasis hL k) = eigInc L k.val • ⇑(ascEigenvectorBasis hL k) := by
  rw [ascEigenvectorBasis_def, OrthonormalBasis.reindex_apply, hL.mulVec_eigenvectorBasis]
  congr 1
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Fin.revPerm_symm, Fin.revPerm_apply,
    finCongr_symm, finCongr_apply]
  rw [hL.eigenvalues_apply_equivOfCardEq, eigInc_eq_eigenvaluesInc hL k.isLt,
    Matrix.IsHermitian.eigenvaluesInc_def]
  rfl

/-- Orthonormality of `ascEigenvectorBasis hL` under the standard `dotProduct` on `Fin n → ℝ`. -/
theorem dotProduct_ascEigenvectorBasis {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (i j : Fin n) :
    ⇑(ascEigenvectorBasis hL i) ⬝ᵥ ⇑(ascEigenvectorBasis hL j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (ascEigenvectorBasis hL).orthonormal i j
  rw [PiLp.inner_apply] at h; simpa [dotProduct, mul_comm] using h

/-- Modal jump coefficient `β_k(p, q) = u_k(p) - u_k(q)` of a basis family `u` across `(p, q)`. -/
def modalBeta (u : Fin n → Fin n → ℝ) (p q : Fin n) (k : Fin n) : ℝ := u k p - u k q

theorem modalBeta_def (u : Fin n → Fin n → ℝ) (p q : Fin n) (k : Fin n) :
    modalBeta u p q k = u k p - u k q := rfl

@[simp, grind =]
theorem modalBeta_self (u : Fin n → Fin n → ℝ) (p : Fin n) (k : Fin n) :
    modalBeta u p p k = 0 := by simp [modalBeta_def]

/-- Antisymmetry of `modalBeta` in the chord endpoints `p` and `q`. -/
theorem modalBeta_symm (u : Fin n → Fin n → ℝ) (p q : Fin n) (k : Fin n) :
    modalBeta u p q k = -modalBeta u q p k := by simp only [modalBeta_def]; ring

/-- Pairing `u k` with `unitDemand p q` gives `modalBeta u p q k`. -/
theorem modalBeta_eq_dotProduct_unitDemand (u : Fin n → Fin n → ℝ) (p q k : Fin n) :
    modalBeta u p q k = u k ⬝ᵥ unitDemand p q := by
  rw [modalBeta_def, dotProduct, ← sum_mul_unitDemand (u k) p q]

/-- Higher-mode effective-resistance tail `T_{3+}(p, q) = ∑_{3 ≤ k} β_k(p, q)² / λ_k`. -/
noncomputable def higherModeTail (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (p q : Fin n) : ℝ :=
  ∑ k : Fin n with 3 ≤ k.val, modalBeta u p q k ^ 2 / lam k

theorem higherModeTail_def (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (p q : Fin n) :
    higherModeTail lam u p q = ∑ k : Fin n with 3 ≤ k.val, modalBeta u p q k ^ 2 / lam k := rfl

/-- Symmetry of `higherModeTail` in the endpoints `p` and `q`. -/
theorem higherModeTail_symm (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (p q : Fin n) :
    higherModeTail lam u p q = higherModeTail lam u q p := by
  rw [higherModeTail_def, higherModeTail_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [modalBeta_symm, neg_sq]

/-- Nonnegativity of `higherModeTail` when `lam k ≥ 0` on higher modes `3 ≤ k.val`. -/
theorem higherModeTail_nonneg {lam : Fin n → ℝ} (hlam : ∀ k : Fin n, 3 ≤ k.val → 0 ≤ lam k)
    (u : Fin n → Fin n → ℝ) (p q : Fin n) : 0 ≤ higherModeTail lam u p q := by
  rw [higherModeTail_def]
  exact Finset.sum_nonneg fun k hk ↦ div_nonneg (sq_nonneg _) (hlam k (Finset.mem_filter.mp hk).2)

private noncomputable def basisOfOrthonormal {u : Fin n → Fin n → ℝ}
    (hu : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let hO : Orthonormal ℝ (fun k : Fin n ↦ WithLp.toLp 2 (u k)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    simpa [dotProduct, mul_comm] using hu i j
  OrthonormalBasis.mk hO (hO.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

private lemma basisOfOrthonormal_apply {u : Fin n → Fin n → ℝ}
    (hu : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) (k : Fin n) :
    (basisOfOrthonormal hu k).ofLp = u k := by
  dsimp [basisOfOrthonormal]; rw [OrthonormalBasis.coe_mk]

private lemma dotProduct_eq_sum_orthonormal {u : Fin n → Fin n → ℝ}
    (hu : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) (x y : Fin n → ℝ) :
    x ⬝ᵥ y = ∑ k : Fin n, (u k ⬝ᵥ x) * (u k ⬝ᵥ y) := by
  let B := basisOfOrthonormal hu
  have hxy : x ⬝ᵥ y = ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  rw [hxy, ← B.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [B.repr_apply_apply, B.repr_apply_apply, PiLp.inner_apply, PiLp.inner_apply,
    basisOfOrthonormal_apply hu k]
  simp [dotProduct, mul_comm]

private lemma eq_sum_orthonormal {u : Fin n → Fin n → ℝ}
    (hu : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0) (v : Fin n → ℝ) :
    v = ∑ k : Fin n, (u k ⬝ᵥ v) • u k := by
  let B := basisOfOrthonormal hu
  have hrep := congrArg WithLp.ofLp (B.sum_repr' (WithLp.toLp 2 v))
  rw [WithLp.ofLp_sum] at hrep
  refine hrep.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [WithLp.ofLp_smul, PiLp.inner_apply, basisOfOrthonormal_apply hu k]
  simp [dotProduct, mul_comm]

private lemma orthonormal_zero_dotProduct_unitDemand {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {u : Fin n → Fin n → ℝ}
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k)
    (hn : 0 < n) (p q : Fin n) : u ⟨0, hn⟩ ⬝ᵥ unitDemand p q = 0 := by
  have h0 : eigInc N.laplacianMatrix 0 = 0 :=
    eigInc_zero_of_mulVec_one hn N.posSemidef_laplacianMatrix (N.laplacianMatrix_mulVec_const 1)
  have hmul : N.laplacianMatrix *ᵥ u ⟨0, hn⟩ = 0 := by
    have h := hu_eig ⟨0, hn⟩; dsimp only at h; rwa [h0, zero_smul] at h
  obtain ⟨c0, hc0⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hmul
  simp only [dotProduct, hc0, ← Finset.mul_sum]; rw [sum_unitDemand, mul_zero]

private lemma eigenvector_dotProduct_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {μ lam : ℝ} (hne : lam ≠ μ) {u v : Fin n → ℝ} (hu : M *ᵥ u = lam • u)
    (hv : M *ᵥ v = μ • v) : u ⬝ᵥ v = 0 := by
  have hbal : lam * (u ⬝ᵥ v) = μ * (u ⬝ᵥ v) := by
    calc lam * (u ⬝ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by rw [hu, smul_dotProduct, smul_eq_mul]
      _ = u ⬝ᵥ (M *ᵥ v) := (symm_dotProduct_mulVec hM u v).symm
      _ = μ * (u ⬝ᵥ v) := by rw [hv, dotProduct_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linarith : (lam - μ) * (u ⬝ᵥ v) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma eq_proj_smul_of_eigenvector {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {u : Fin n → Fin n → ℝ} (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, M *ᵥ u k = eigInc M k.val • u k) {j₀ : Fin n} {μ : ℝ}
    (hne_eig : ∀ k : Fin n, k ≠ j₀ → eigInc M k.val ≠ μ) {y : Fin n → ℝ} (hy : M *ᵥ y = μ • y) :
    y = (u j₀ ⬝ᵥ y) • u j₀ :=
  (eq_sum_orthonormal hu_orth y).trans <| Finset.sum_eq_single j₀
    (fun k _ hne ↦ by
      rw [eigenvector_dotProduct_eq_zero hM (hne_eig k hne) (hu_eig k) hy, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h)

/-- On a connected resistor network, every ascending Laplacian eigenvalue
`eigInc N.laplacianMatrix k` with `1 ≤ k < n` is strictly positive. -/
theorem eigInc_pos_of_connected {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : 0 < eigInc N.laplacianMatrix k := by
  have hL := N.isHermitian_laplacianMatrix
  have hpsd := N.posSemidef_laplacianMatrix
  refine lt_of_le_of_ne (eigInc_nonneg hpsd k) fun heq ↦ ?_
  let b := ascEigenvectorBasis hL
  have h0 : eigInc N.laplacianMatrix 0 = 0 :=
    eigInc_zero_of_mulVec_one (by omega) hpsd (N.laplacianMatrix_mulVec_const 1)
  have hmul0 : N.laplacianMatrix *ᵥ ⇑(b ⟨0, by omega⟩) = 0 := by
    rw [mulVec_ascEigenvectorBasis]; simp [h0]
  have hmulk : N.laplacianMatrix *ᵥ ⇑(b ⟨k, hkn⟩) = 0 := by
    rw [mulVec_ascEigenvectorBasis]; simp [← heq]
  obtain ⟨c0, hc0⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hmul0
  obtain ⟨ck, hck⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hmulk
  have hn0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := by simp [Fin.ext_iff]; omega
  have horth : (b ⟨0, by omega⟩).ofLp ⬝ᵥ (b ⟨k, hkn⟩).ofLp = 0 := by
    simpa [b, hn0] using dotProduct_ascEigenvectorBasis hL ⟨0, by omega⟩ ⟨k, hkn⟩
  have hnorm0 : (b ⟨0, by omega⟩).ofLp ⬝ᵥ (b ⟨0, by omega⟩).ofLp = 1 := by
    simpa [b] using dotProduct_ascEigenvectorBasis hL ⟨0, by omega⟩ ⟨0, by omega⟩
  have hnormk : (b ⟨k, hkn⟩).ofLp ⬝ᵥ (b ⟨k, hkn⟩).ofLp = 1 := by
    simpa [b] using dotProduct_ascEigenvectorBasis hL ⟨k, hkn⟩ ⟨k, hkn⟩
  have hsum_eq : (n : ℝ) * c0 * ck = 0 := by
    simpa [dotProduct, hc0, hck, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      using horth
  have hc0_sq : (n : ℝ) * c0 * c0 = 1 := by
    simpa [dotProduct, hc0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      using hnorm0
  have hc0_ne : c0 ≠ 0 := fun h ↦ by simp [h] at hc0_sq
  have hck0 : ck = 0 :=
    (mul_eq_zero.mp hsum_eq).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc0_ne)
  have hzero : (b ⟨k, hkn⟩).ofLp ⬝ᵥ (b ⟨k, hkn⟩).ofLp = 0 := by simp [dotProduct, hck, hck0]
  linarith

/-- On a connected resistor network with `2 ≤ n` vertices, `0 < algConn N.laplacianMatrix`. -/
theorem algConn_pos_of_connected (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected) :
    0 < algConn N.laplacianMatrix := by
  rw [algConn_def]; exact eigInc_pos_of_connected hconn le_rfl (by omega)

/-- Spectral expansion of effective resistance in any orthonormal eigenbasis `(u, eigInc)` of a
connected resistor network with `2 ≤ n`:
`effRes N.laplacianMatrix p q = ∑ k with 1 ≤ k.val, (u k ⬝ᵥ unitDemand p q)^2 / eigInc L k.val`. -/
theorem effRes_eq_sum_eigenbasis (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {u : Fin n → Fin n → ℝ}
    (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k) :
    effRes N.laplacianMatrix p q =
      ∑ k : Fin n with 1 ≤ k.val, (u k ⬝ᵥ unitDemand p q) ^ 2 / eigInc N.laplacianMatrix k.val := by
  set L := N.laplacianMatrix
  set d : Fin n → ℝ := unitDemand p q
  set φ : Fin n → ℝ := L.hermitianPseudoInverse.mulVec d
  have hLφ : L *ᵥ φ = d := by
    have hres := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec d)
      (N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn)
    have hJd : (allOnesMatrix (Fin n)).mulVec d = 0 := funext fun i ↦ by
      rw [allOnesMatrix_mulVec, sum_unitDemand]; rfl
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hJd, smul_zero, add_zero, Matrix.one_mulVec,
      Matrix.hermitianRangeProj_def, ← Matrix.mulVec_mulVec] at hres
    exact hres
  rw [effRes_def, dotProduct_eq_sum_orthonormal hu_orth d φ]
  have huniv : Finset.univ = insert (⟨0, by omega⟩ : Fin n)
      (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
    exact iff_of_true trivial (Nat.eq_zero_or_pos k.val)
  conv_lhs => rw [huniv, Finset.sum_insert (by simp)]
  rw [orthonormal_zero_dotProduct_unitDemand hconn hu_eig (by omega) p q, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlam_pos : 0 < eigInc L k.val :=
    eigInc_pos_of_connected hconn (Finset.mem_filter.mp hk).2 k.isLt
  have hpair : u k ⬝ᵥ d = eigInc L k.val * (u k ⬝ᵥ φ) := by
    rw [← hLφ, symm_dotProduct_mulVec N.isHermitian_laplacianMatrix (u k) φ, hu_eig k,
      smul_dotProduct, smul_eq_mul]
  rw [show u k ⬝ᵥ φ = (u k ⬝ᵥ d) / eigInc L k.val by
    rw [hpair, mul_div_cancel_left₀ _ hlam_pos.ne'], sq, mul_div_assoc']

end EigenbasisAndModes

/-! ### 2. Rank-One Interlacing, Secular Equations, and Weighted `C_4` Counterexample -/

section RankOneAndSecular

variable {n : ℕ}

/-- Adding a real scalar multiple of an outer product `vecMulVec b b` is Hermitian. -/
theorem isHermitian_smul_vecMulVec (b : Fin n → ℝ) (w : ℝ) :
    (w • Matrix.vecMulVec b b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_vecMulVec]

/-- Rank-one eigenvalue interlacing: for any real Hermitian matrix `L`, vector `b : Fin n → ℝ`,
scalar `w ≥ 0`, and `k + 1 < n`, the `k`-th ascending eigenvalue of `L + w • b bᵀ` satisfies
`λ_k(L) ≤ λ_k(L + w b bᵀ) ≤ λ_{k+1}(L)`. -/
theorem rankOne_eigenvaluesInc_interlaces {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (b : Fin n → ℝ) {w : ℝ} (hw : 0 ≤ w) {k : ℕ} (hk : k + 1 < n) :
    hL.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
      (hL.add (isHermitian_smul_vecMulVec b w)).eigenvaluesInc
        ⟨k, by rw [Fintype.card_fin]; omega⟩ ∧
    (hL.add (isHermitian_smul_vecMulVec b w)).eigenvaluesInc
        ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
      hL.eigenvaluesInc ⟨k + 1, by rw [Fintype.card_fin]; omega⟩ := by
  set A := L + w • Matrix.vecMulVec b b
  have hA : A.IsHermitian := hL.add (isHermitian_smul_vecMulVec b w)
  have hlo : hL.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
      hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; omega⟩ := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues₀]
    refine LinearMap.IsSymmetric.eigenvalue_mono
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace (fun x ↦ ?_) _
    simp only [RCLike.re_to_real, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, A, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    have hsq : 0 ≤ w * ((b ⬝ᵥ x.ofLp) * (x.ofLp ⬝ᵥ b)) := by
      rw [dotProduct_comm b x.ofLp]; exact mul_nonneg hw (mul_self_nonneg _)
    linarith
  have hrank : (A - L).rank ≤ 1 := by
    have hsub : A - L = Matrix.vecMulVec (w • b) b := by
      simp only [A, add_sub_cancel_left]; ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
    rw [hsub]; exact Matrix.rank_vecMulVec_le (w • b) b
  have hup_raw := hA.eigenvalues₀_le_of_rank_sub_le hL hrank
    (i := (⟨k + 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))).rev)
    (k := (⟨k, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))).rev)
    (by simp only [Fin.val_rev, Fintype.card_fin]; omega)
  rw [← Matrix.IsHermitian.eigenvaluesInc_def, ← Matrix.IsHermitian.eigenvaluesInc_def] at hup_raw
  exact ⟨hlo, hup_raw⟩

/-- Eigenvalue interlacing for single-chord augmentation of a connected network (`3 ≤ n`):
`0 = λ_0(L_{p, q}(w)) < λ_1(L) ≤ λ_1(L_{p, q}(w)) ≤ λ_2(L)`. -/
theorem chordLaplacian_interlacing (hn : 3 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    0 = eigInc (chordLaplacian N.laplacianMatrix p q w) 0 ∧
      eigInc (chordLaplacian N.laplacianMatrix p q w) 0 < eigInc N.laplacianMatrix 1 ∧
      eigInc N.laplacianMatrix 1 ≤ eigInc (chordLaplacian N.laplacianMatrix p q w) 1 ∧
      eigInc (chordLaplacian N.laplacianMatrix p q w) 1 ≤ eigInc N.laplacianMatrix 2 := by
  set L := N.laplacianMatrix
  set Lw := chordLaplacian L p q w
  have hLw_psd : Lw.PosSemidef := posSemidef_chordLaplacian N.posSemidef_laplacianMatrix p q hw
  have hLw_one : Lw *ᵥ 1 = 0 := chordLaplacian_mulVec_one (N.laplacianMatrix_mulVec_const 1) p q w
  have h0 : eigInc Lw 0 = 0 := eigInc_zero_of_mulVec_one (by omega) hLw_psd hLw_one
  have h1_pos : 0 < eigInc L 1 := eigInc_pos_of_connected hconn le_rfl (by omega)
  have hLw_eq : Lw = L + w • Matrix.vecMulVec (unitDemand p q) (unitDemand p q) := by
    dsimp only [Lw]; rw [chordLaplacian_def, rankOnePair_eq_vecMulVec_unitDemand]
  have hinter := rankOne_eigenvaluesInc_interlaces N.isHermitian_laplacianMatrix
    (unitDemand p q) hw (k := 1) (by omega)
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hLw_eq hLw_psd.isHermitian
    (N.isHermitian_laplacianMatrix.add (isHermitian_smul_vecMulVec (unitDemand p q) w))
  have h1 : eigInc L 1 ≤ eigInc Lw 1 := by
    rw [eigInc_eq_eigenvaluesInc N.isHermitian_laplacianMatrix (by omega),
      eigInc_eq_eigenvaluesInc hLw_psd.isHermitian (by omega)]
    exact hinter.1.trans_eq (congrFun hcongr _).symm
  have h2 : eigInc Lw 1 ≤ eigInc L 2 := by
    rw [eigInc_eq_eigenvaluesInc hLw_psd.isHermitian (by omega),
      eigInc_eq_eigenvaluesInc N.isHermitian_laplacianMatrix (by omega)]
    exact (congrFun hcongr _).trans_le hinter.2
  exact ⟨h0.symm, h0.symm ▸ h1_pos, h1, h2⟩

/-- Away from the eigenvalues of `L`, `IsUnit (L - μ • 1)` holds and the resolvent secular
equation is equivalent to the spectral secular equation. -/
theorem secular_resolvent_iff_secular_spectral (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) (w μ : ℝ) {u : Fin n → Fin n → ℝ}
    (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k)
    (hμ : ∀ k : Fin n, eigInc N.laplacianMatrix k.val ≠ μ) :
    IsUnit (N.laplacianMatrix - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      (1 + w * (unitDemand p q ⬝ᵥ
        (N.laplacianMatrix - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec (unitDemand p q)) = 0 ↔
        1 + w * ∑ k : Fin n with 1 ≤ k.val,
          (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc N.laplacianMatrix k.val - μ) = 0) := by
  set L := N.laplacianMatrix
  set M := L - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  set d := unitDemand p q
  have hM_herm : M.IsHermitian :=
    N.isHermitian_laplacianMatrix.sub (Matrix.isHermitian_one.smul (star_trivial μ))
  have hM_eig : ∀ k : Fin n, M *ᵥ u k = (eigInc L k.val - μ) • u k := fun k ↦ by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig k, sub_smul]
  have hdet_ne : M.det ≠ 0 := fun hdet ↦ by
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hc_zero : ∀ k : Fin n, u k ⬝ᵥ v = 0 := fun k ↦
      eigenvector_dotProduct_eq_zero hM_herm (sub_ne_zero.mpr (hμ k)) (hM_eig k)
        (by rw [hv_ker, zero_smul])
    have hv0 : v = 0 := by rw [eq_sum_orthonormal hu_orth v]; simp [hc_zero]
    exact hv_ne hv0
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hM_unit, ?_⟩
  set y := M⁻¹.mulVec d
  have hMy : M *ᵥ y = d := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  have hpair : ∀ k : Fin n, u k ⬝ᵥ y = (u k ⬝ᵥ d) / (eigInc L k.val - μ) := fun k ↦ by
    have h1 : u k ⬝ᵥ d = (eigInc L k.val - μ) * (u k ⬝ᵥ y) := by
      rw [← hMy, symm_dotProduct_mulVec hM_herm (u k) y, hM_eig k, smul_dotProduct, smul_eq_mul]
    rw [h1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hμ k))]
  have huniv : Finset.univ = insert (⟨0, by omega⟩ : Fin n)
      (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
    exact iff_of_true trivial (Nat.eq_zero_or_pos k.val)
  rw [dotProduct_eq_sum_orthonormal hu_orth d y]
  conv_lhs =>
    rw [huniv, Finset.sum_insert (by simp),
      orthonormal_zero_dotProduct_unitDemand hconn hu_eig (by omega) p q, zero_mul, zero_add]
  have hsum_eq :
      ∑ k : Fin n with 1 ≤ k.val, (u k ⬝ᵥ d) * (u k ⬝ᵥ y) =
        ∑ k : Fin n with 1 ≤ k.val, (d ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpair k, dotProduct_comm d (u k), sq, mul_div_assoc']
  rw [hsum_eq]

/-- **Secular dichotomy for `w > 0`**: every eigenvalue `μ` of
`chordLaplacian N.laplacianMatrix p q w` either has a nonzero `μ`-eigenvector of `L` orthogonal to
`unitDemand p q`, or avoids the spectrum of `L` and satisfies both the resolvent secular equation
and the spectral secular equation. -/
theorem secular_dichotomy_of_pos (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 < w) {u : Fin n → Fin n → ℝ}
    (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k)
    (j : Fin n) :
    let L := N.laplacianMatrix
    let μ := eigInc (chordLaplacian L p q w) j.val
    (∃ v : Fin n → ℝ, v ≠ 0 ∧ L *ᵥ v = μ • v ∧ unitDemand p q ⬝ᵥ v = 0) ∨
      ((IsUnit (L - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
        1 + w * (unitDemand p q ⬝ᵥ
          (L - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec (unitDemand p q)) = 0) ∧
      ((∀ k : Fin n, eigInc L k.val ≠ μ) ∧
        1 + w * ∑ k : Fin n with 1 ≤ k.val,
          (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ) = 0)) := by
  intro L μ
  set b := unitDemand p q
  set M := L - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hLw_herm : (chordLaplacian L p q w).IsHermitian :=
    isHermitian_chordLaplacian N.isHermitian_laplacianMatrix p q w
  have hM_herm : M.IsHermitian :=
    N.isHermitian_laplacianMatrix.sub (Matrix.isHermitian_one.smul (star_trivial μ))
  set y : Fin n → ℝ := ⇑(ascEigenvectorBasis hLw_herm j)
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hnorm := dotProduct_ascEigenvectorBasis hLw_herm j j
    simp only [↓reduceIte] at hnorm
    change y ⬝ᵥ y = 1 at hnorm
    rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm
  have hMy : M *ᵥ y = -(w * (b ⬝ᵥ y)) • b := by
    have h1 := mulVec_ascEigenvectorBasis hLw_herm j
    change chordLaplacian L p q w *ᵥ y = μ • y at h1
    rw [chordLaplacian_def, rankOnePair_eq_vecMulVec_unitDemand, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul] at h1
    change L *ᵥ y + (w * (b ⬝ᵥ y)) • b = μ • y at h1
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  by_cases hspec : ∃ k : Fin n, eigInc L k.val = μ
  · left
    obtain ⟨k₀, hk₀⟩ := hspec
    by_cases hbk : b ⬝ᵥ u k₀ = 0
    · refine ⟨u k₀, fun h0 ↦ ?_, ?_, hbk⟩
      · have h1 := hu_orth k₀ k₀; simp [h0] at h1
      · rw [hu_eig k₀, hk₀]
    · have horth_y : b ⬝ᵥ y = 0 := by
        have hMu : M *ᵥ u k₀ = 0 := by
          simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hu_eig k₀, hk₀, sub_self]
        have hdot : u k₀ ⬝ᵥ (M *ᵥ y) = 0 := by
          rw [symm_dotProduct_mulVec hM_herm (u k₀) y, hMu, zero_dotProduct]
        rw [hMy, dotProduct_smul, smul_eq_mul, dotProduct_comm (u k₀) b] at hdot
        have hwy : w * (b ⬝ᵥ y) = 0 := by
          have := (mul_eq_zero.mp hdot).resolve_right hbk; linarith
        exact (mul_eq_zero.mp hwy).resolve_left hw.ne'
      have hMy0 : L *ᵥ y - μ • y = 0 := by
        simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, horth_y] using hMy
      exact ⟨y, hy_ne, sub_eq_zero.mp hMy0, horth_y⟩
  · right
    push Not at hspec
    obtain ⟨hM_unit, heqv⟩ :=
      secular_resolvent_iff_secular_spectral hn hconn p q w μ hu_orth hu_eig hspec
    have hM_inv : M⁻¹.mulVec (M *ᵥ y) = y := by
      have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    have hy_res : y = -(w * (b ⬝ᵥ y)) • M⁻¹.mulVec b := by
      have h := congrArg M⁻¹.mulVec hMy; rwa [hM_inv, Matrix.mulVec_smul] at h
    have hby_ne : b ⬝ᵥ y ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, neg_zero, zero_smul] at hy_res; exact hy_ne hy_res
    have hsec_res : 1 + w * (b ⬝ᵥ M⁻¹.mulVec b) = 0 := by
      have hdot : b ⬝ᵥ y = b ⬝ᵥ (-(w * (b ⬝ᵥ y)) • M⁻¹.mulVec b) := congrArg (b ⬝ᵥ ·) hy_res
      rw [dotProduct_smul, smul_eq_mul] at hdot
      have hfac : (b ⬝ᵥ y) * (1 + w * (b ⬝ᵥ M⁻¹.mulVec b)) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left hby_ne
    exact ⟨⟨hM_unit, hsec_res⟩, hspec, heqv.mp hsec_res⟩

private lemma c4_eigenvalues (c : Fin 4 → ℝ) (hc : c = ![2, 1, 2, 1]) (hpos : ∀ i, 0 < c i) :
    ((weightedCycleNetwork (by omega : 3 ≤ 4) c hpos).isHermitian_laplacianMatrix).eigenvaluesInc =
      ![0, 2, 4, 6] := by
  set L := (weightedCycleNetwork (by omega : 3 ≤ 4) c hpos).laplacianMatrix
  set hL := (weightedCycleNetwork (by omega : 3 ≤ 4) c hpos).isHermitian_laplacianMatrix
  let u : Fin 4 → Fin 4 → ℝ := ![
    (1 / 2 : ℝ) • ![1, -1, 1, -1], (1 / 2 : ℝ) • ![1, -1, -1, 1],
    (1 / 2 : ℝ) • ![1, 1, -1, -1], (1 / 2 : ℝ) • ![1, 1, 1, 1]]
  have hu_orth : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [u, Fin.sum_univ_four, mul_comm] <;> norm_num
  let B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hu_orth
      (hu_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let lam : Fin 4 → ℝ := ![6, 4, 2, 0]
  have hlam : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hBeig : ∀ k : Fin 4, L.toEuclideanLin (B k) = lam k • B k := fun k ↦ by
    apply PiLp.ext; intro x
    have hBk : (B k).ofLp = u k := by dsimp [B]; rw [OrthonormalBasis.coe_mk]
    rw [Matrix.toLpLin_apply, PiLp.smul_apply, hBk, smul_eq_mul]
    change (L *ᵥ u k) x = lam k * u k x
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases k <;> fin_cases x <;>
      simp [L, hc, u, lam, ResistorNetwork.laplacianMatrix_apply,
        weightedCycleNetwork_conductance, Fin.sum_univ_four] <;> norm_num
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hL).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace B hlam hBeig
  have heig0 : hL.eigenvalues₀ = lam := by simpa [Matrix.IsHermitian.eigenvalues₀] using heq
  ext i; rw [Matrix.IsHermitian.eigenvaluesInc_def, heig0]
  fin_cases i <;> rfl

/-- **Sharpness counterexample at `w = 0`**: on the 4-cycle with conductances `(2, 1, 2, 1)` and
admissible chord `(0, 2)`, at `w = 0` the eigenvalue `μ = 2 = algConn L` satisfies
`algConn L < eigInc L 2` (`2 < 4`) and `μ ∈ Set.range hL.eigenvaluesInc`, yet both branches of the
secular dichotomy fail. -/
theorem exists_secular_dichotomy_false_at_zero :
    let c : Fin 4 → ℝ := ![2, 1, 2, 1]
    let hc : ∀ i : Fin 4, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
    let N := weightedCycleNetwork (by omega : 3 ≤ 4) c hc
    let L := N.laplacianMatrix
    let hL := N.isHermitian_laplacianMatrix
    let μ := algConn L
    s(0, 2) ∈ admissibleChords 4 ∧
      μ = eigInc (chordLaplacian L 0 2 0) 1 ∧
      algConn L < eigInc L 2 ∧
      μ ∈ Set.range hL.eigenvaluesInc ∧
      (∀ v : Fin 4 → ℝ, v ≠ 0 → L *ᵥ v = μ • v → unitDemand 0 2 ⬝ᵥ v ≠ 0) ∧
      (¬ IsUnit (L - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
        ∀ r : ℝ, 1 + (0 : ℝ) * r ≠ 0) := by
  intro c hc N L hL μ
  have heig := c4_eigenvalues c rfl hc
  have hμ_val : μ = 2 := by
    change eigInc L 1 = 2; rw [eigInc_eq_eigenvaluesInc hL (by omega), heig]; rfl
  have h2_val : eigInc L 2 = 4 := by rw [eigInc_eq_eigenvaluesInc hL (by omega), heig]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_admissibleChords_dist_iff]; decide
  · simp [μ, algConn_def]
  · change μ < eigInc L 2; rw [hμ_val, h2_val]; norm_num
  · refine ⟨⟨1, by simp⟩, ?_⟩; rw [heig]; exact hμ_val.symm
  · intro v hv_ne hv_eig hdot
    have hv_row : ∀ i : Fin 4, (L *ᵥ v) i = 2 * v i := fun i ↦ by
      simpa [hμ_val, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i
    have h0 := hv_row 0; have h1 := hv_row 1; have h2 := hv_row 2; have h3 := hv_row 3
    simp only [L, N, c, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      ResistorNetwork.laplacianMatrix_apply, weightedCycleNetwork_conductance] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    simp only [dotProduct, Fin.sum_univ_four, unitDemand_def] at hdot
    norm_num at hdot
    have hv1 : v 1 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hv0 : v 0 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
  · refine ⟨fun hunit ↦ ?_, fun r ↦ by norm_num⟩
    set w₀ : Fin 4 → ℝ := ![1, 1, -1, -1]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [w₀] at this
    have hw₀_ker : (L - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ w₀ = 0 := by
      ext i; fin_cases i <;>
        simp [L, N, c, hμ_val, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          ResistorNetwork.laplacianMatrix_apply, weightedCycleNetwork_conductance] <;> norm_num
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hw₀_eq : w₀ = 0 := by
      calc w₀ = ((L - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ *
              (L - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ))) *ᵥ w₀ := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hw₀_ker, Matrix.mulVec_zero]
    exact hw₀_ne hw₀_eq

end RankOneAndSecular

/-! ### 3. Interlacing Ceiling for the Algebraic-Connectivity Gain -/

section GainCeiling

variable {n : ℕ}

/-- **Gain ceiling**: for any Hermitian matrix `L` of order `3 ≤ n` and `w ≥ 0`,
`0 ≤ deltaGain L p q w ≤ spectralGap L`. -/
theorem deltaGain_bounds (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ deltaGain L p q w ∧ deltaGain L p q w ≤ spectralGap L := by
  have hinter := rankOne_eigenvaluesInc_interlaces hL (unitDemand p q) hw (k := 1) (by omega)
  have hLw_eq : chordLaplacian L p q w =
      L + w • Matrix.vecMulVec (unitDemand p q) (unitDemand p q) := by
    rw [chordLaplacian_def, rankOnePair_eq_vecMulVec_unitDemand]
  have hLw_h : (chordLaplacian L p q w).IsHermitian := isHermitian_chordLaplacian hL p q w
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hLw_eq
    hLw_h (hL.add (isHermitian_smul_vecMulVec (unitDemand p q) w)))
    ⟨1, by rw [Fintype.card_fin]; omega⟩
  rw [deltaGain_def, spectralGap_def, algConn_def, algConn_def,
    eigInc_eq_eigenvaluesInc hLw_h (by omega), eigInc_eq_eigenvaluesInc hL (by omega),
    eigInc_eq_eigenvaluesInc hL (by omega), hcongr]
  exact ⟨sub_nonneg.mpr hinter.1, sub_le_sub_right hinter.2 _⟩

private lemma algConn_le_dotProduct_of_sum_zero (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hone : M *ᵥ 1 = 0) {x : Fin n → ℝ}
    (hsum : ∑ i : Fin n, x i = 0) (hnorm : x ⬝ᵥ x = 1) :
    algConn M ≤ x ⬝ᵥ M.mulVec x := by
  have hne1 : (1 : Fin n → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  have hnex : x ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have horth : (1 : Fin n → ℝ) ⬝ᵥ x = 0 := by simp [dotProduct, hsum]
  let F₁ : Submodule ℝ (Fin n → ℝ) := ℝ ∙ (1 : Fin n → ℝ)
  let F₂ : Submodule ℝ (Fin n → ℝ) := ℝ ∙ x
  let F : Submodule ℝ (Fin n → ℝ) := F₁ ⊔ F₂
  have hinf : F₁ ⊓ F₂ = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz2
    have hdot := congrArg (· ⬝ᵥ x) hb
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, horth, hnorm, mul_zero,
      mul_one] at hdot
    rw [← hb, hdot, zero_smul]; exact Submodule.zero_mem _
  have hF_dim : Module.finrank ℝ F = 2 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq F₁ F₂
    rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hne1,
      finrank_span_singleton hnex] at hsup
  have hF_sup : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) F ≤ x ⬝ᵥ M.mulVec x := by
    refine csSup_le ⟨Matrix.rayleighQuotient M x, x,
      Submodule.mem_sup_right (Submodule.subset_span rfl), hnex, rfl⟩ ?_
    rintro r ⟨y, hyF, hy0, rfl⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hyF
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have h1Mx : (1 : Fin n → ℝ) ⬝ᵥ M.mulVec x = 0 := by
      rw [symm_dotProduct_mulVec hM.isHermitian, hone, zero_dotProduct]
    have hnum : (a • (1 : Fin n → ℝ) + b • x) ⬝ᵥ M.mulVec (a • (1 : Fin n → ℝ) + b • x) =
        b ^ 2 * (x ⬝ᵥ M.mulVec x) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hone, dotProduct_zero, mul_zero, zero_add,
        h1Mx]
      ring
    have hden : (a • (1 : Fin n → ℝ) + b • x) ⬝ᵥ (a • (1 : Fin n → ℝ) + b • x) =
        a ^ 2 * (n : ℝ) + b ^ 2 := by
      have h11 : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = (n : ℝ) := by simp [dotProduct]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        h11, horth, hnorm, mul_zero, zero_add]
      rw [dotProduct_comm x 1, horth]; ring
    have hden_pos : 0 < a ^ 2 * (n : ℝ) + b ^ 2 := by
      rw [← hden]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h0 ↦ hy0 <|
        funext fun i ↦ mul_self_eq_zero.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h0.symm i
            (Finset.mem_univ i)
    rw [Matrix.rayleighQuotient_def, hnum, hden, div_le_iff₀ hden_pos]
    have hxMx_nn : 0 ≤ x ⬝ᵥ M.mulVec x := by simpa using hM.dotProduct_mulVec_nonneg x
    have ha_nn : 0 ≤ a ^ 2 * (n : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hcf := hM.isHermitian.eigenvaluesInc_eq_minMaxFunctional ⟨1, by rw [Fintype.card_fin]; omega⟩
  rw [algConn_def, eigInc_eq_eigenvaluesInc hM.isHermitian (by omega), hcf,
    Matrix.minMaxFunctional_def]
  have hbdd : BddBelow {r : ℝ | ∃ F' : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ F' = 2 ∧ Matrix.subspaceSupNonZero (Matrix.rayleighQuotient M) F' = r} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨F', hF', rfl⟩
    have hF_ne : F' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF'; omega
    obtain ⟨y, hyF, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_ne
    have hray_nn : 0 ≤ Matrix.rayleighQuotient M y :=
      div_nonneg (by simpa using hM.dotProduct_mulVec_nonneg y)
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    by_cases hba : BddAbove {r : ℝ | ∃ z ∈ F', z ≠ 0 ∧ Matrix.rayleighQuotient M z = r}
    · exact hray_nn.trans (le_csSup hba ⟨y, hyF, hy0, rfl⟩)
    · rw [Matrix.subspaceSupNonZero_def, Real.sSup_of_not_bddAbove hba]
  exact (csInf_le hbdd ⟨F, hF_dim, rfl⟩).trans hF_sup

/-- Fiedler-vector upper bound on the algebraic-connectivity gain: for `2 ≤ n`, `L.PosSemidef`,
`L *ᵥ 1 = 0`, `w ≥ 0`, and any unit Fiedler eigenvector `u₁` (`L *ᵥ u₁ = algConn L • u₁`,
`u₁ ⬝ᵥ u₁ = 1`, `∑ i, u₁ i = 0`), we have `deltaGain L p q w ≤ w * (u₁ p - u₁ q) ^ 2`. -/
theorem deltaGain_le_sq_of_fiedler (hn : 2 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hone : L *ᵥ 1 = 0) (p q : Fin n) {w : ℝ} (hw : 0 ≤ w)
    {u₁ : Fin n → ℝ} (heig : L *ᵥ u₁ = algConn L • u₁) (hnorm : u₁ ⬝ᵥ u₁ = 1)
    (hsum : ∑ i : Fin n, u₁ i = 0) :
    deltaGain L p q w ≤ w * (u₁ p - u₁ q) ^ 2 := by
  have hle := algConn_le_dotProduct_of_sum_zero hn (posSemidef_chordLaplacian hL p q hw)
    (chordLaplacian_mulVec_one hone p q w) hsum hnorm
  rw [dotProduct_chordLaplacian_mulVec, heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hle
  rw [deltaGain_def]; linarith

end GainCeiling

/-! ### 4. Variational Formula, Monotonicity, Concavity, Hellmann–Feynman, and Penalty Limit -/

section VariationalAndDerivative

variable {n : ℕ}

private lemma exists_unit_fiedler_eigenvector (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hone : M *ᵥ 1 = 0) :
    ∃ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1 ∧ M *ᵥ x = algConn M • x := by
  let b := ascEigenvectorBasis hM.isHermitian
  let v₀ : Fin n → ℝ := (b ⟨0, by omega⟩).ofLp
  let v₁ : Fin n → ℝ := (b ⟨1, by omega⟩).ofLp
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
    simpa [v₀, b] using dotProduct_ascEigenvectorBasis hM.isHermitian ⟨0, by omega⟩ ⟨0, by omega⟩
  have hv₁_norm : v₁ ⬝ᵥ v₁ = 1 := by
    simpa [v₁, b] using dotProduct_ascEigenvectorBasis hM.isHermitian ⟨1, by omega⟩ ⟨1, by omega⟩
  have hv₀₁ : v₀ ⬝ᵥ v₁ = 0 := by
    simpa [v₀, v₁, b, h01] using
      dotProduct_ascEigenvectorBasis hM.isHermitian ⟨0, by omega⟩ ⟨1, by omega⟩
  have hMv₀ : M *ᵥ v₀ = 0 := by
    have h0 := eigInc_zero_of_mulVec_one (by omega) hM hone
    simpa [v₀, b, h0] using mulVec_ascEigenvectorBasis hM.isHermitian ⟨0, by omega⟩
  have hMv₁ : M *ᵥ v₁ = algConn M • v₁ := by
    simpa [v₁, b, algConn_def] using mulVec_ascEigenvectorBasis hM.isHermitian ⟨1, by omega⟩
  let s₀ : ℝ := ∑ i : Fin n, v₀ i
  let s₁ : ℝ := ∑ i : Fin n, v₁ i
  have hex_pair : ∃ c₀ c₁ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ * s₀ + c₁ * s₁ = 0 := by
    by_cases hs₁ : s₁ = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hs₁]⟩
    · exact ⟨1, -(s₀ / s₁), Or.inl one_ne_zero, by field_simp [hs₁]; ring⟩
  obtain ⟨c₀, c₁, hc_ne, hcsum⟩ := hex_pair
  let z : Fin n → ℝ := c₀ • v₀ + c₁ • v₁
  have hz_dot : z ⬝ᵥ z = c₀ ^ 2 + c₁ ^ 2 := by
    simp only [z, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hv₀_norm, hv₁_norm, hv₀₁, dotProduct_comm v₁ v₀, mul_zero, add_zero, zero_add]; ring
  have hz_pos : 0 < z ⬝ᵥ z := by
    rw [hz_dot]; rcases hc_ne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  let r : ℝ := (Real.sqrt (z ⬝ᵥ z))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hz_pos)
  let x : Fin n → ℝ := r • z
  have hx_sum : ∑ i : Fin n, x i = 0 := by
    simp only [x, z, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    change r * (c₀ * s₀ + c₁ * s₁) = 0; rw [hcsum, mul_zero]
  have hx_norm : x ⬝ᵥ x = 1 := by
    simp only [x, dotProduct_smul, smul_dotProduct, smul_eq_mul, r]
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
  have hxMx : x ⬝ᵥ M.mulVec x = (r * c₁) ^ 2 * algConn M := by
    have hMx : M.mulVec x = (r * c₁ * algConn M) • v₁ := by
      simp only [x, z, Matrix.mulVec_smul, Matrix.mulVec_add, hMv₀, hMv₁, smul_zero, zero_add,
        smul_smul]; exact congrArg (· • v₁) (by ring)
    have hxv₁ : x ⬝ᵥ v₁ = r * c₁ := by
      simp only [x, z, smul_dotProduct, add_dotProduct, smul_eq_mul, hv₀₁, hv₁_norm, mul_zero,
        zero_add, mul_one]
    rw [hMx, dotProduct_smul, smul_eq_mul, hxv₁]; ring
  have hle := algConn_le_dotProduct_of_sum_zero hn hM hone hx_sum hx_norm
  have hrc_sq : (r * c₀) ^ 2 + (r * c₁) ^ 2 = 1 := by
    have : (r * c₀) ^ 2 + (r * c₁) ^ 2 = r ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by ring
    rw [this, ← hz_dot, show r = (Real.sqrt (z ⬝ᵥ z))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
  refine ⟨x, hx_sum, hx_norm, ?_⟩
  rcases eq_or_lt_of_le (algConn_nonneg hM) with h0 | hpos
  · simp only [x, z, Matrix.mulVec_smul, Matrix.mulVec_add, hMv₀, hMv₁, ← h0, zero_smul,
      smul_zero, add_zero]
  · have hrc1 : (r * c₁) ^ 2 = 1 := by nlinarith [sq_nonneg (r * c₀)]
    have hrc0 : r * c₀ = 0 := by nlinarith
    have hc₀0 : c₀ = 0 := (mul_eq_zero.mp hrc0).resolve_left hr_pos.ne'
    simp only [x, z, hc₀0, zero_smul, zero_add, Matrix.mulVec_smul, hMv₁, smul_smul]
    exact congrArg (· • v₁) (by ring)

/-- Variational formula `\eqref{eq:var_lam_w}` for `algConn (chordLaplacian L p q w)`:
for `2 ≤ n`, `L.PosSemidef`, `L *ᵥ 1 = 0`, and `0 ≤ w`, `algConn (chordLaplacian L p q w)` is
the infimum (attained minimum) of `xᵀ L x + w (x_p - x_q)²` over unit vectors `x ⊥ 1`. -/
theorem algConn_chordLaplacian_eq_sInf (hn : 2 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hone : L *ᵥ 1 = 0) (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) :
    algConn (chordLaplacian L p q w) =
      sInf {r : ℝ | ∃ x : Fin n → ℝ,
        (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ L.mulVec x + w * (x p - x q) ^ 2} := by
  set Lw := chordLaplacian L p q w
  have hLw_psd : Lw.PosSemidef := posSemidef_chordLaplacian hL p q hw
  have hLw_one : Lw *ᵥ 1 = 0 := chordLaplacian_mulVec_one hone p q w
  obtain ⟨x₀, hx₀_sum, hx₀_norm, hx₀_eig⟩ := exists_unit_fiedler_eigenvector hn hLw_psd hLw_one
  have hx₀_val : x₀ ⬝ᵥ L.mulVec x₀ + w * (x₀ p - x₀ q) ^ 2 = algConn Lw := by
    rw [← dotProduct_chordLaplacian_mulVec, hx₀_eig, dotProduct_smul, smul_eq_mul, hx₀_norm,
      mul_one]
  refine le_antisymm (le_csInf ⟨_, x₀, hx₀_sum, hx₀_norm, rfl⟩ ?_) ?_
  · rintro _ ⟨x, hx_sum, hx_norm, rfl⟩
    rw [← dotProduct_chordLaplacian_mulVec]
    exact algConn_le_dotProduct_of_sum_zero hn hLw_psd hLw_one hx_sum hx_norm
  · rw [← hx₀_val]
    refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀_sum, hx₀_norm, rfl⟩
    rintro _ ⟨x, _, _, rfl⟩
    rw [← dotProduct_chordLaplacian_mulVec]
    exact by simpa using hLw_psd.dotProduct_mulVec_nonneg x

/-- Monotonicity of `w ↦ algConn (chordLaplacian L p q w)` on `[0, ∞)`. -/
theorem monotoneOn_algConn_chordLaplacian {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (p q : Fin n) :
    MonotoneOn (fun w ↦ algConn (chordLaplacian L p q w)) (Set.Ici (0 : ℝ)) := by
  intro w₁ _ w₂ _ hw12; dsimp only
  by_cases hn : 2 ≤ n
  · have h₁ := isHermitian_chordLaplacian hL p q w₁
    have h₂ := isHermitian_chordLaplacian hL p q w₂
    rw [algConn_def, algConn_def, eigInc_eq_eigenvaluesInc h₁ (by omega),
      eigInc_eq_eigenvaluesInc h₂ (by omega), Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues₀]
    refine LinearMap.IsSymmetric.eigenvalue_mono
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr h₁)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr h₂) finrank_euclideanSpace (fun x ↦ ?_) _
    simp only [RCLike.re_to_real, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_chordLaplacian_mulVec]
    nlinarith [sq_nonneg (x.ofLp p - x.ofLp q)]
  · rw [algConn_def, algConn_def, eigInc_of_ge _ (by omega), eigInc_of_ge _ (by omega)]

/-- Concavity of `w ↦ algConn (chordLaplacian L p q w)` on `[0, ∞)`. -/
theorem concaveOn_algConn_chordLaplacian (hn : 2 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hone : L *ᵥ 1 = 0) (p q : Fin n) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun w ↦ algConn (chordLaplacian L p q w)) := by
  refine ⟨convex_Ici 0, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  have hw_nn : 0 ≤ a * w₁ + b * w₂ := add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)
  set Lw := chordLaplacian L p q (a * w₁ + b * w₂)
  obtain ⟨x, hx_sum, hx_norm, hx_eig⟩ :=
    exists_unit_fiedler_eigenvector hn (posSemidef_chordLaplacian hL p q hw_nn)
      (chordLaplacian_mulVec_one hone p q (a * w₁ + b * w₂))
  have hval : algConn Lw = x ⬝ᵥ L.mulVec x + (a * w₁ + b * w₂) * (x p - x q) ^ 2 := by
    rw [← dotProduct_chordLaplacian_mulVec, hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
  have h1 : algConn (chordLaplacian L p q w₁) ≤ x ⬝ᵥ L.mulVec x + w₁ * (x p - x q) ^ 2 := by
    rw [← dotProduct_chordLaplacian_mulVec]
    exact algConn_le_dotProduct_of_sum_zero hn (posSemidef_chordLaplacian hL p q hw₁)
      (chordLaplacian_mulVec_one hone p q w₁) hx_sum hx_norm
  have h2 : algConn (chordLaplacian L p q w₂) ≤ x ⬝ᵥ L.mulVec x + w₂ * (x p - x q) ^ 2 := by
    rw [← dotProduct_chordLaplacian_mulVec]
    exact algConn_le_dotProduct_of_sum_zero hn (posSemidef_chordLaplacian hL p q hw₂)
      (chordLaplacian_mulVec_one hone p q w₂) hx_sum hx_norm
  simp only [smul_eq_mul]
  change a * algConn (chordLaplacian L p q w₁) + b * algConn (chordLaplacian L p q w₂) ≤ algConn Lw
  rw [hval]
  calc a * algConn (chordLaplacian L p q w₁) + b * algConn (chordLaplacian L p q w₂)
      ≤ a * (x ⬝ᵥ L.mulVec x + w₁ * (x p - x q) ^ 2) +
          b * (x ⬝ᵥ L.mulVec x + w₂ * (x p - x q) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * (x ⬝ᵥ L.mulVec x) + (a * w₁ + b * w₂) * (x p - x q) ^ 2 := by ring
    _ = x ⬝ᵥ L.mulVec x + (a * w₁ + b * w₂) * (x p - x q) ^ 2 := by rw [hab, one_mul]

private lemma continuous_chordLaplacian_eigInc {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (p q : Fin n) (k : Fin n) :
    Continuous (fun w : ℝ ↦ eigInc (chordLaplacian L p q w) k.val) := by
  let φ : ℝ → {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian} :=
    fun w ↦ ⟨chordLaplacian L p q w, isHermitian_chordLaplacian hL p q w⟩
  have hφ : Continuous φ :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [chordLaplacian_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)).subtype_mk _
  have heig : Continuous (fun A : {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian} ↦
      A.2.eigenvalues₀ ⟨Fintype.card (Fin n) - 1 - k.val, by
        rw [Fintype.card_fin]; have := k.isLt; omega⟩) :=
    (continuous_apply _).comp Matrix.continuous_eigenvalues₀
  refine (heig.comp hφ).congr fun w ↦ ?_
  rw [eigInc_eq_eigenvaluesInc (isHermitian_chordLaplacian hL p q w) k.isLt,
    Matrix.IsHermitian.eigenvaluesInc_def]
  exact congrArg (isHermitian_chordLaplacian hL p q w).eigenvalues₀
    (Fin.ext (by simp only [Fin.val_rev, Fintype.card_fin]; omega))

private lemma eigenvalues_eq_eigInc_rev {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (i : Fin n) : ∃ k : ℕ, ∃ _ : k < n, hM.eigenvalues i = eigInc M k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j := e.symm i
  have hj : j.val < n := j.isLt.trans_eq (Fintype.card_fin n)
  refine ⟨n - 1 - j.val, by omega, ?_⟩
  have h1 : hM.eigenvalues i = hM.eigenvalues₀ j := by
    simpa only [j, e, Equiv.apply_symm_apply] using hM.eigenvalues_apply_equivOfCardEq j
  rw [h1, eigInc_eq_eigenvaluesInc hM (by omega), Matrix.IsHermitian.eigenvaluesInc_def]
  exact congrArg hM.eigenvalues₀ (Fin.ext (by simp only [Fin.val_rev, Fintype.card_fin]; omega))

private lemma eventually_posSemidef_chordLaplacian (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∀ᶠ w in 𝓝 w₀, (chordLaplacian N.laplacianMatrix p q w).PosSemidef := by
  set L := N.laplacianMatrix
  have h0_pos : 0 < eigInc (chordLaplacian L p q w₀) 1 := by
    have hN₀ := connected_add_chordNetwork hconn p q w₀ hw₀
    simpa [algConn_def, laplacianMatrix_add_chordNetwork] using algConn_pos_of_connected hn hN₀
  have hcont : Continuous (fun w ↦ eigInc (chordLaplacian L p q w) 1) :=
    continuous_chordLaplacian_eigInc N.isHermitian_laplacianMatrix p q ⟨1, by omega⟩
  filter_upwards [(hcont.tendsto w₀).eventually (Ioi_mem_nhds h0_pos)] with w hw_pos
  set Lw := chordLaplacian L p q w
  have hLw_h : Lw.IsHermitian := isHermitian_chordLaplacian N.isHermitian_laplacianMatrix p q w
  have hLw_one : Lw *ᵥ 1 = 0 := chordLaplacian_mulVec_one (N.laplacianMatrix_mulVec_const 1) p q w
  have h0_mem : (0 : ℝ) ∈ Set.range hLw_h.eigenvalues := by
    rw [← hLw_h.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff, map_zero, zero_sub,
      IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact (Matrix.exists_mulVec_eq_zero_iff).mp
      ⟨1, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩), hLw_one⟩
  obtain ⟨i₀, hi₀⟩ := h0_mem
  obtain ⟨m, hm_lt, hm_eq⟩ := eigenvalues_eq_eigInc_rev hLw_h i₀
  have hm0 : m = 0 := by
    by_contra hne
    have hpos := lt_of_lt_of_le hw_pos (eigInc_mono hLw_h (Nat.pos_of_ne_zero hne) hm_lt)
    exact hpos.ne' (hm_eq.symm.trans hi₀)
  have h0_eq : eigInc Lw 0 = 0 := by rw [← hm0, ← hm_eq, hi₀]
  rw [hLw_h.posSemidef_iff_eigenvalues_nonneg]; intro i
  obtain ⟨k, hk_lt, hk_eq⟩ := eigenvalues_eq_eigInc_rev hLw_h i
  change 0 ≤ hLw_h.eigenvalues i; rw [hk_eq, ← h0_eq]; exact eigInc_mono hLw_h (Nat.zero_le k) hk_lt

private lemma isCompact_unitZeroSum (n : ℕ) :
    IsCompact {x : Fin n → ℝ | (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1} := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i, x i)
        continuous_const).inter
      (isClosed_eq (by fun_prop : Continuous fun x : Fin n → ℝ ↦ x ⬝ᵥ x) continuous_const)
  · intro x ⟨_, hx⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : x i ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← hx]; simpa [dotProduct, sq] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]; exact abs_le_of_sq_le_sq' hle zero_le_one

private lemma isSimple_fiedler_sq_eq {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hone : M *ᵥ 1 = 0) (hpos : 0 < algConn M)
    (hsimple : 3 ≤ n → algConn M < eigInc M 2) (p q : Fin n) {v x : Fin n → ℝ}
    (hv_norm : v ⬝ᵥ v = 1) (hv_eig : M *ᵥ v = algConn M • v)
    (hx_norm : x ⬝ᵥ x = 1) (hx_eig : M *ᵥ x = algConn M • x) :
    (x p - x q) ^ 2 = (v p - v q) ^ 2 := by
  let u : Fin n → Fin n → ℝ := fun k ↦ (ascEigenvectorBasis hM.isHermitian k).ofLp
  have hu_orth := dotProduct_ascEigenvectorBasis hM.isHermitian
  have hu_eig := mulVec_ascEigenvectorBasis hM.isHermitian
  have hne_eig : ∀ k : Fin n, k ≠ ⟨1, by omega⟩ → eigInc M k.val ≠ algConn M := fun k hk1 ↦ by
    have hval : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
    rcases Nat.lt_trichotomy k.val 1 with hk0 | hk1' | hk2
    · have hk0' : k.val = 0 := by omega
      have h0 : eigInc M k.val = 0 := by
        rw [hk0']; exact eigInc_zero_of_mulVec_one (by omega) hM hone
      exact h0.symm ▸ hpos.ne
    · exact absurd hk1' hval
    · have hle := eigInc_mono hM.isHermitian (by omega : 2 ≤ k.val) k.isLt
      have hlt := hsimple (by omega)
      rw [algConn_def] at hlt ⊢; exact ne_of_gt (lt_of_lt_of_le hlt hle)
  have hx_col := eq_proj_smul_of_eigenvector hM.isHermitian hu_orth hu_eig hne_eig hx_eig
  have hv_col := eq_proj_smul_of_eigenvector hM.isHermitian hu_orth hu_eig hne_eig hv_eig
  have hb1 : u ⟨1, by omega⟩ ⬝ᵥ u ⟨1, by omega⟩ = 1 := by
    simpa [u] using hu_orth ⟨1, by omega⟩ ⟨1, by omega⟩
  have hcx_sq : (u ⟨1, by omega⟩ ⬝ᵥ x) ^ 2 = 1 := by
    have h1 : ((u ⟨1, by omega⟩ ⬝ᵥ x) • u ⟨1, by omega⟩) ⬝ᵥ
        ((u ⟨1, by omega⟩ ⬝ᵥ x) • u ⟨1, by omega⟩) = 1 := hx_col ▸ hx_norm
    simpa [dotProduct_smul, smul_dotProduct, smul_eq_mul, hb1, sq] using h1
  have hcv_sq : (u ⟨1, by omega⟩ ⬝ᵥ v) ^ 2 = 1 := by
    have h1 : ((u ⟨1, by omega⟩ ⬝ᵥ v) • u ⟨1, by omega⟩) ⬝ᵥ
        ((u ⟨1, by omega⟩ ⬝ᵥ v) • u ⟨1, by omega⟩) = 1 := hv_col ▸ hv_norm
    simpa [dotProduct_smul, smul_dotProduct, smul_eq_mul, hb1, sq] using h1
  have hxp : x p - x q = (u ⟨1, by omega⟩ ⬝ᵥ x) * (u ⟨1, by omega⟩ p - u ⟨1, by omega⟩ q) := by
    have hp := congrFun hx_col p; have hq := congrFun hx_col q
    simp only [Pi.smul_apply, smul_eq_mul] at hp hq; rw [hp, hq]; ring
  have hvp : v p - v q = (u ⟨1, by omega⟩ ⬝ᵥ v) * (u ⟨1, by omega⟩ p - u ⟨1, by omega⟩ q) := by
    have hp := congrFun hv_col p; have hq := congrFun hv_col q
    simp only [Pi.smul_apply, smul_eq_mul] at hp hq; rw [hp, hq]; ring
  rw [hxp, hvp, mul_pow, mul_pow, hcx_sq, hcv_sq]

/-- **Hellmann–Feynman derivative formula**: for a connected resistor network (`2 ≤ n`), `0 ≤ w₀`,
and `L₀ := chordLaplacian N.laplacianMatrix p q w₀`, if `algConn L₀` is simple
(`3 ≤ n → algConn L₀ < eigInc L₀ 2`) and `v` is a unit `algConn L₀`-eigenvector with
`∑ i, v i = 0`, then `w ↦ algConn (chordLaplacian N.laplacianMatrix p q w)` has derivative
`(v p - v q) ^ 2` at `w₀`. -/
theorem hasDerivAt_algConn_chordLaplacian (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (p q : Fin n) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hsimple : 3 ≤ n →
      algConn (chordLaplacian N.laplacianMatrix p q w₀) <
        eigInc (chordLaplacian N.laplacianMatrix p q w₀) 2)
    {v : Fin n → ℝ}
    (hv_eig : chordLaplacian N.laplacianMatrix p q w₀ *ᵥ v =
      algConn (chordLaplacian N.laplacianMatrix p q w₀) • v)
    (hv_norm : v ⬝ᵥ v = 1) (hv_sum : ∑ i : Fin n, v i = 0) :
    HasDerivAt (fun w ↦ algConn (chordLaplacian N.laplacianMatrix p q w)) ((v p - v q) ^ 2) w₀ := by
  set L := N.laplacianMatrix
  set f : ℝ → ℝ := fun w ↦ algConn (chordLaplacian L p q w)
  have hL0_psd : (chordLaplacian L p q w₀).PosSemidef :=
    posSemidef_chordLaplacian N.posSemidef_laplacianMatrix p q hw₀
  have hL0_one : chordLaplacian L p q w₀ *ᵥ 1 = 0 :=
    chordLaplacian_mulVec_one (N.laplacianMatrix_mulVec_const 1) p q w₀
  have hL0_pos : 0 < algConn (chordLaplacian L p q w₀) := by
    have hN₀ := connected_add_chordNetwork hconn p q w₀ hw₀
    simpa [laplacianMatrix_add_chordNetwork] using algConn_pos_of_connected hn hN₀
  have hslope_tendsto : Tendsto (slope f w₀) (𝓝[≠] w₀) (𝓝 ((v p - v q) ^ 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hval_tendsto : ∃ δ > 0, ∀ w, |w - w₀| < δ → (chordLaplacian L p q w).PosSemidef ∧
        ∀ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) → x ⬝ᵥ x = 1 →
          chordLaplacian L p q w *ᵥ x = f w • x →
          |(x p - x q) ^ 2 - (v p - v q) ^ 2| < ε := by
      by_contra hnot; push Not at hnot
      obtain ⟨δ₀, hδ₀, hpsd_ball⟩ := (Metric.nhds_basis_ball).eventually_iff.mp
        (eventually_posSemidef_chordLaplacian hn hconn p q hw₀)
      have hseq : ∀ m : ℕ, ∃ w : ℝ, |w - w₀| < min δ₀ (1 / ((m : ℝ) + 1)) ∧
          ∃ x : Fin n → ℝ, (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1 ∧
            chordLaplacian L p q w *ᵥ x = f w • x ∧
            ε ≤ |(x p - x q) ^ 2 - (v p - v q) ^ 2| := fun m ↦ by
        obtain ⟨w, hw_lt, hw_bad⟩ := hnot (min δ₀ (1 / ((m : ℝ) + 1))) (lt_min hδ₀ (by positivity))
        have hw_psd : (chordLaplacian L p q w).PosSemidef :=
          hpsd_ball (by rw [Metric.mem_ball, Real.dist_eq]; exact hw_lt.trans_le (min_le_left _ _))
        obtain ⟨x, hx1, hx2, hx3, hx4⟩ := by simpa [hw_psd] using hw_bad
        exact ⟨w, hw_lt, x, hx1, hx2, hx3, hx4⟩
      choose w_seq hw_dist x_seq hx_sum hx_norm hx_eig hx_bad using hseq
      obtain ⟨x_lim, hx_lim_mem, φ, hφ_mono, hx_tendsto⟩ :=
        (isCompact_unitZeroSum n).tendsto_subseq (fun m ↦ ⟨hx_sum m, hx_norm m⟩)
      have hw_tendsto : Tendsto (fun m ↦ w_seq (φ m)) atTop (𝓝 w₀) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
        refine ⟨M, fun m hm ↦ ?_⟩
        rw [Real.dist_eq]
        have hle : (M : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
        exact ((hw_dist (φ m)).trans_le (min_le_right _ _)).trans
          ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hM)
      have hf_cont : Continuous f := by
        simpa [f, algConn_def] using
          continuous_chordLaplacian_eigInc N.isHermitian_laplacianMatrix p q ⟨1, by omega⟩
      have hlhs : ∀ i : Fin n,
          Tendsto (fun m ↦ (chordLaplacian L p q (w_seq (φ m)) *ᵥ x_seq (φ m)) i) atTop
            (𝓝 ((chordLaplacian L p q w₀ *ᵥ x_lim) i)) := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine tendsto_finsetSum Finset.univ fun j _ ↦ Tendsto.mul ?_
          ((continuous_apply j).tendsto x_lim |>.comp hx_tendsto)
        simp only [chordLaplacian_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact tendsto_const_nhds.add (hw_tendsto.mul tendsto_const_nhds)
      have hrhs : ∀ i : Fin n,
          Tendsto (fun m ↦ (f (w_seq (φ m)) • x_seq (φ m)) i) atTop
            (𝓝 ((f w₀ • x_lim) i)) := fun i ↦
        ((hf_cont.tendsto w₀).comp hw_tendsto).mul
          ((continuous_apply i).tendsto x_lim |>.comp hx_tendsto)
      have hx_lim_eig : chordLaplacian L p q w₀ *ᵥ x_lim = f w₀ • x_lim := funext fun i ↦
        tendsto_nhds_unique (hlhs i)
          ((hrhs i).congr' (Eventually.of_forall fun m ↦ (congrFun (hx_eig (φ m)) i).symm))
      have hsq_eq := isSimple_fiedler_sq_eq hn hL0_psd hL0_one hL0_pos hsimple p q
        hv_norm hv_eig hx_lim_mem.2 hx_lim_eig
      have hdiff_tendsto : Tendsto
          (fun m ↦ |(x_seq (φ m) p - x_seq (φ m) q) ^ 2 - (v p - v q) ^ 2|) atTop (𝓝 0) := by
        have hp_t := (continuous_apply p).tendsto x_lim |>.comp hx_tendsto
        have hq_t := (continuous_apply q).tendsto x_lim |>.comp hx_tendsto
        have ht := (((hp_t.sub hq_t).pow 2).sub_const ((v p - v q) ^ 2)).abs
        rwa [hsq_eq, sub_self, abs_zero] at ht
      obtain ⟨m, hm⟩ := (hdiff_tendsto.eventually (Iio_mem_nhds hε)).exists
      exact absurd (hx_bad (φ m)) (not_le_of_gt hm)
    obtain ⟨δ, hδ, hball⟩ := hval_tendsto
    refine ⟨δ, hδ, fun {w} hw_ne hw_dist ↦ ?_⟩
    rw [Real.dist_eq] at hw_dist ⊢
    obtain ⟨hw_psd, hx_bound⟩ := hball w hw_dist
    obtain ⟨x_w, hx_sum, hx_norm, hx_eig⟩ := exists_unit_fiedler_eigenvector hn hw_psd
      (chordLaplacian_mulVec_one (N.laplacianMatrix_mulVec_const 1) p q w)
    have hbound_w := hx_bound x_w hx_sum hx_norm hx_eig
    have h_upper : f w - f w₀ ≤ (v p - v q) ^ 2 * (w - w₀) := by
      have hle := algConn_le_dotProduct_of_sum_zero hn hw_psd
        (chordLaplacian_mulVec_one (N.laplacianMatrix_mulVec_const 1) p q w) hv_sum hv_norm
      have heq0 : v ⬝ᵥ (chordLaplacian L p q w₀).mulVec v = f w₀ := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      rw [dotProduct_chordLaplacian_mulVec] at hle heq0; linarith
    have h_lower : (x_w p - x_w q) ^ 2 * (w - w₀) ≤ f w - f w₀ := by
      have hle := algConn_le_dotProduct_of_sum_zero hn hL0_psd hL0_one hx_sum hx_norm
      have heqw : x_w ⬝ᵥ (chordLaplacian L p q w).mulVec x_w = f w := by
        rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
      rw [dotProduct_chordLaplacian_mulVec] at hle heqw; linarith
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw_ne) with hlt | hgt
    · have hneg : w - w₀ < 0 := sub_neg.mpr hlt
      have hs1 : (v p - v q) ^ 2 ≤ (f w - f w₀) / (w - w₀) := (le_div_iff_of_neg hneg).mpr h_upper
      have hs2 : (f w - f w₀) / (w - w₀) ≤ (x_w p - x_w q) ^ 2 :=
        (div_le_iff_of_neg hneg).mpr h_lower
      rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
      exact lt_of_le_of_lt (by linarith) ((le_abs_self _).trans_lt hbound_w)
    · have hpos : 0 < w - w₀ := sub_pos.mpr hgt
      have hs1 : (x_w p - x_w q) ^ 2 ≤ (f w - f w₀) / (w - w₀) := (le_div_iff₀ hpos).mpr h_lower
      have hs2 : (f w - f w₀) / (w - w₀) ≤ (v p - v q) ^ 2 := (div_le_iff₀ hpos).mpr h_upper
      rw [abs_of_nonpos (sub_nonpos.mpr hs2), neg_sub]
      exact lt_of_le_of_lt (by linarith) ((neg_le_abs _).trans_lt hbound_w)
  exact hasDerivAt_iff_tendsto_slope.mpr hslope_tendsto

/-- **Penalty limit as `w → ∞`**: for `3 ≤ n`, `L.PosSemidef`, and `L *ᵥ 1 = 0`,
`algConn (chordLaplacian L p q w)` converges as `w → ∞` to the constrained minimum of `xᵀ L x`
over unit vectors `x ⊥ 1` satisfying `x p = x q`. -/
theorem tendsto_algConn_chordLaplacian_atTop (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) (hone : L *ᵥ 1 = 0) (p q : Fin n) :
    Tendsto (fun w ↦ algConn (chordLaplacian L p q w)) atTop
      (𝓝 (sInf {r : ℝ | ∃ x : Fin n → ℝ,
        (∑ i : Fin n, x i = 0) ∧ x p = x q ∧ x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ L.mulVec x})) := by
  set S_con : Set ℝ := {r : ℝ | ∃ x : Fin n → ℝ,
    (∑ i : Fin n, x i = 0) ∧ x p = x q ∧ x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ L.mulVec x}
  set lamInf := sInf S_con
  have hS_ne : S_con.Nonempty := by
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun x ↦ (∑ i : Fin n, x i, x p - x q)
        map_add' := fun x y ↦ by ext <;> simp [Finset.sum_add_distrib]; ring
        map_smul' := fun c x ↦ by ext <;> simp [smul_eq_mul, ← Finset.mul_sum]; ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
      have hrk := φ.finrank_range_add_finrank_ker
      have hr_le : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
        simpa using Submodule.finrank_le (LinearMap.range φ)
      have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by
        rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
      omega
    obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
    have hz_pos : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h0 ↦ hz_ne <|
        Subtype.ext <| funext fun i ↦ mul_self_eq_zero.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h0.symm i
            (Finset.mem_univ i)
    let x : Fin n → ℝ := (Real.sqrt (z ⬝ᵥ z))⁻¹ • z
    have hker_eq := LinearMap.mem_ker.mp hz_mem
    refine ⟨x ⬝ᵥ L.mulVec x, x, ?_, ?_, ?_, rfl⟩
    · simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        show ∑ i : Fin n, z i = 0 from congrArg Prod.fst hker_eq, mul_zero]
    · simp only [x, Pi.smul_apply, smul_eq_mul,
        show z p = z q from sub_eq_zero.mp (congrArg Prod.snd hker_eq)]
    · simp only [x, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
        Real.sq_sqrt hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
  have hS_bdd : BddBelow S_con :=
    ⟨0, by rintro _ ⟨x, _, _, _, rfl⟩; simpa using hL.dotProduct_mulVec_nonneg x⟩
  have h_le_inf : ∀ w : ℝ, 0 ≤ w → algConn (chordLaplacian L p q w) ≤ lamInf := fun w hw ↦ by
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx_sum, hxpq, hx_norm, rfl⟩
    have h1 := algConn_le_dotProduct_of_sum_zero (by omega)
      (posSemidef_chordLaplacian hL p q hw) (chordLaplacian_mulVec_one hone p q w) hx_sum hx_norm
    rwa [dotProduct_chordLaplacian_mulVec, hxpq, sub_self, zero_pow two_ne_zero, mul_zero,
      add_zero] at h1
  have hmono := monotoneOn_algConn_chordLaplacian hL.isHermitian p q
  rw [Metric.tendsto_atTop]; intro ε hε
  suffices h : ∃ m : ℕ, lamInf - ε < algConn (chordLaplacian L p q (m : ℝ)) by
    obtain ⟨m, hm⟩ := h
    refine ⟨(m : ℝ), fun w hw ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (h_le_inf w ((Nat.cast_nonneg m).trans hw))),
      neg_sub]
    linarith [hmono (Nat.cast_nonneg m) ((Nat.cast_nonneg m).trans hw) hw]
  by_contra hnot; push Not at hnot
  have hseq : ∀ m : ℕ, ∃ x : Fin n → ℝ,
      (∑ i : Fin n, x i = 0) ∧ x ⬝ᵥ x = 1 ∧
        x ⬝ᵥ L.mulVec x + (m : ℝ) * (x p - x q) ^ 2 ≤ lamInf - ε ∧
        (m : ℝ) * (x p - x q) ^ 2 ≤ lamInf := fun m ↦ by
    obtain ⟨x, hx_sum, hx_norm, hx_eig⟩ := exists_unit_fiedler_eigenvector (by omega)
      (posSemidef_chordLaplacian hL p q (Nat.cast_nonneg m))
      (chordLaplacian_mulVec_one hone p q (m : ℝ))
    have hquad : x ⬝ᵥ L.mulVec x + (m : ℝ) * (x p - x q) ^ 2 =
        algConn (chordLaplacian L p q (m : ℝ)) := by
      rw [← dotProduct_chordLaplacian_mulVec, hx_eig, dotProduct_smul, smul_eq_mul, hx_norm,
        mul_one]
    have hxLx_nn : 0 ≤ x ⬝ᵥ L.mulVec x := by simpa using hL.dotProduct_mulVec_nonneg x
    refine ⟨x, hx_sum, hx_norm, hquad.symm ▸ hnot m, ?_⟩
    linarith [h_le_inf (m : ℝ) (Nat.cast_nonneg m)]
  choose x_seq hx_sum hx_norm hx_le hx_pen using hseq
  obtain ⟨x_lim, hx_lim_mem, φ, hφ_mono, hx_tendsto⟩ :=
    (isCompact_unitZeroSum n).tendsto_subseq (fun m ↦ ⟨hx_sum m, hx_norm m⟩)
  have hdiff_tendsto : Tendsto (fun m ↦ (x_seq (φ m) p - x_seq (φ m) q) ^ 2) atTop (𝓝 0) := by
    have hφ_tendsto : Tendsto (fun m ↦ lamInf / (φ m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ_tendsto
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hpos : (0 : ℝ) < (φ m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hm.trans (hφ_mono.id_le m))
    rw [le_div_iff₀ hpos, mul_comm]; exact hx_pen (φ m)
  have hlim_pq : x_lim p = x_lim q := by
    have hp_t := (continuous_apply p).tendsto x_lim |>.comp hx_tendsto
    have hq_t := (continuous_apply q).tendsto x_lim |>.comp hx_tendsto
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (tendsto_nhds_unique ((hp_t.sub hq_t).pow 2) hdiff_tendsto))
  have hinf_le : lamInf ≤ x_lim ⬝ᵥ L.mulVec x_lim :=
    csInf_le hS_bdd ⟨x_lim, hx_lim_mem.1, hlim_pq, hx_lim_mem.2, rfl⟩
  have hquad_tendsto : Tendsto (fun m ↦ x_seq (φ m) ⬝ᵥ L.mulVec (x_seq (φ m))) atTop
      (𝓝 (x_lim ⬝ᵥ L.mulVec x_lim)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).tendsto x_lim |>.comp hx_tendsto).mul
        (tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_const_nhds.mul ((continuous_apply j).tendsto x_lim |>.comp hx_tendsto))
  have hquad_le : x_lim ⬝ᵥ L.mulVec x_lim ≤ lamInf - ε :=
    le_of_tendsto hquad_tendsto (Eventually.of_forall fun m ↦ by
      have hm_nn : 0 ≤ (φ m : ℝ) * (x_seq (φ m) p - x_seq (φ m) q) ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith [hx_le (φ m)])
  linarith

end VariationalAndDerivative

/-! ### 5. Higher-Mode Resolvent Tail, Two-Mode Comparison, and Near-Optimality -/

section TwoModeComparison

variable {n : ℕ}

/-- **Higher-mode resolvent tail bound**: for `4 ≤ n`, connected `N`, `ρ₀ ∈ (0, 1)`, and
`μ ∈ [λ₁(L), λ₂(L))`, if `λ₂(L) ≤ ρ₀ * λ₃(L)`, then
`∑_{k ≥ 3} (δ_{p, q} · u_k)² / (λ_k(L) - μ) ≤ (1 - ρ₀)⁻¹ * T_{3+}(p, q)`. -/
theorem higherModeTail_resolvent_le (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {ρ₀ μ : ℝ} (hρ : ρ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : eigInc N.laplacianMatrix 2 ≤ ρ₀ * eigInc N.laplacianMatrix 3)
    (hμ : μ ∈ Set.Ico (eigInc N.laplacianMatrix 1) (eigInc N.laplacianMatrix 2))
    (u : Fin n → Fin n → ℝ) :
    ∑ k : Fin n with 3 ≤ k.val,
        (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc N.laplacianMatrix k.val - μ) ≤
      (1 - ρ₀)⁻¹ * higherModeTail (fun k : Fin n ↦ eigInc N.laplacianMatrix k.val) u p q := by
  set L := N.laplacianMatrix
  have h3_pos : 0 < eigInc L 3 := eigInc_pos_of_connected hconn (by omega) (by omega)
  rw [higherModeTail_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_mono : eigInc L 3 ≤ eigInc L k.val :=
    eigInc_mono N.isHermitian_laplacianMatrix (Finset.mem_filter.mp hk).2 k.isLt
  have hk_pos : 0 < eigInc L k.val := lt_of_lt_of_le h3_pos hk_mono
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr hρ.2
  have hden_ge : (1 - ρ₀) * eigInc L k.val ≤ eigInc L k.val - μ := by
    linarith [hμ.2, hgap.trans (mul_le_mul_of_nonneg_left hk_mono hρ.1.le)]
  rw [dotProduct_comm (unitDemand p q) (u k), ← modalBeta_eq_dotProduct_unitDemand]
  calc modalBeta u p q k ^ 2 / (eigInc L k.val - μ)
      ≤ modalBeta u p q k ^ 2 / ((1 - ρ₀) * eigInc L k.val) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1ρ hk_pos) hden_ge
    _ = (1 - ρ₀)⁻¹ * (modalBeta u p q k ^ 2 / eigInc L k.val) := by
        field_simp [h1ρ.ne', hk_pos.ne']

/-- **Two-mode secular comparison theorem**: for a connected resistor network on `4 ≤ n` vertices
with simple Fiedler eigenvalue `λ₁ < λ₂`, spectral gap `λ₂ ≤ ρ₀ λ₃` (`ρ₀ ∈ (0, 1)`), quadratic
scale bound `λ₂ ≤ L₀ / n²`, chord weight `w ≥ w₀ > 0`, dominance
`γ (w⁻¹ + T_{3+} / (1 - ρ₀)) ≤ θ₀ β₁²` (`θ₀ ∈ (0, 1)`), and second-mode suppression
`β₂² ≤ ε β₁²` (`ε ≥ 0`), the ceiling deficit satisfies
`0 ≤ γ - Δ_{p, q}(w) ≤ (γ / (1 - θ₀)) * ε` and
`γ - Δ_{p, q}(w) ≤ (L₀ / (w₀ * (1 - θ₀))) * (w / n) * ε`. -/
theorem two_mode_secular_comparison (hn : 4 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w ρ₀ L₀ w₀ θ₀ ε : ℝ}
    (hgap_pos : eigInc N.laplacianMatrix 1 < eigInc N.laplacianMatrix 2)
    (hρ : ρ₀ ∈ Set.Ioo (0 : ℝ) 1) (hL₀ : 0 < L₀) (hw₀ : 0 < w₀) (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1)
    {u : Fin n → Fin n → ℝ}
    (hu_orth : ∀ i j : Fin n, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ k : Fin n, N.laplacianMatrix *ᵥ u k = eigInc N.laplacianMatrix k.val • u k)
    (hgap3 : eigInc N.laplacianMatrix 2 ≤ ρ₀ * eigInc N.laplacianMatrix 3)
    (hL₂ : eigInc N.laplacianMatrix 2 ≤ L₀ / (n : ℝ) ^ 2) (hw_ge : w₀ ≤ w)
    (hdom : spectralGap N.laplacianMatrix *
        (w⁻¹ + higherModeTail (fun k : Fin n ↦ eigInc N.laplacianMatrix k.val) u p q / (1 - ρ₀)) ≤
      θ₀ * modalBeta u p q ⟨1, by omega⟩ ^ 2)
    (hε_nn : 0 ≤ ε)
    (hβ₂ : modalBeta u p q ⟨2, by omega⟩ ^ 2 ≤ ε * modalBeta u p q ⟨1, by omega⟩ ^ 2) :
    (0 ≤ spectralGap N.laplacianMatrix - deltaGain N.laplacianMatrix p q w ∧
      spectralGap N.laplacianMatrix - deltaGain N.laplacianMatrix p q w ≤
        spectralGap N.laplacianMatrix / (1 - θ₀) * ε) ∧
    (0 < L₀ / (w₀ * (1 - θ₀)) ∧
      spectralGap N.laplacianMatrix - deltaGain N.laplacianMatrix p q w ≤
        (L₀ / (w₀ * (1 - θ₀))) * (w / (n : ℝ)) * ε) := by
  set L := N.laplacianMatrix
  set γ := spectralGap L
  set β₁ := modalBeta u p q ⟨1, by omega⟩
  set β₂ := modalBeta u p q ⟨2, by omega⟩
  set T₃ := higherModeTail (fun k : Fin n ↦ eigInc L k.val) u p q
  have hγ_pos : 0 < γ := by dsimp only [γ]; rw [spectralGap_def]; linarith
  have hw_pos : 0 < w := lt_of_lt_of_le hw₀ hw_ge
  have h1θ : 0 < 1 - θ₀ := sub_pos.mpr hθ₀.2
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr hρ.2
  have hT₃_nn : 0 ≤ T₃ :=
    higherModeTail_nonneg (fun k _ ↦ eigInc_nonneg N.posSemidef_laplacianMatrix _) u p q
  have hβ₁_pos : 0 < β₁ ^ 2 :=
    pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos hγ_pos (add_pos_of_pos_of_nonneg (inv_pos.mpr hw_pos) (div_nonneg hT₃_nn h1ρ.le)))
      hdom) hθ₀.1.le
  have hbounds := deltaGain_bounds (by omega) N.isHermitian_laplacianMatrix p q hw_pos.le
  set μ := algConn (chordLaplacian L p q w)
  set d := γ - deltaGain L p q w
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hbounds.2
  have hd_eq : d = eigInc L 2 - μ := by
    change spectralGap L - deltaGain L p q w = eigInc L 2 - algConn (chordLaplacian L p q w)
    rw [spectralGap_def, deltaGain_def, algConn_def, algConn_def]; ring
  have hL_herm := N.isHermitian_laplacianMatrix
  have heig0 : eigInc L 0 = 0 :=
    eigInc_zero_of_mulVec_one (by omega) N.posSemidef_laplacianMatrix
      (N.laplacianMatrix_mulVec_const 1)
  have h1_pos : 0 < eigInc L 1 := eigInc_pos_of_connected hconn le_rfl (by omega)
  have hbound_gamma : d ≤ γ / (1 - θ₀) * ε := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0]; exact mul_nonneg (div_nonneg hγ_pos.le h1θ.le) hε_nn
    · have hμ_lt : μ < eigInc L 2 := by linarith
      have hμ_ge : eigInc L 1 ≤ μ := by
        have hinter := (chordLaplacian_interlacing (by omega) hconn p q hw_pos.le).2.2.1
        rwa [← algConn_def] at hinter
      have hμ_gt : eigInc L 1 < μ := by
        refine lt_of_le_of_ne hμ_ge fun heq ↦ ?_
        have hdich := secular_dichotomy_of_pos (by omega) hconn p q hw_pos hu_orth hu_eig
          ⟨1, by omega⟩
        dsimp only at hdich
        change (∃ v : Fin n → ℝ, v ≠ 0 ∧ L *ᵥ v = μ • v ∧ unitDemand p q ⬝ᵥ v = 0) ∨
          ((IsUnit (L - μ • 1) ∧ _) ∧ ((∀ k : Fin n, eigInc L k.val ≠ μ) ∧ _)) at hdich
        rcases hdich with ⟨v, hv_ne, hv_eig, hv_orth⟩ | ⟨_, hne, _⟩
        · have hne_eig : ∀ k : Fin n, k ≠ ⟨1, by omega⟩ → eigInc L k.val ≠ μ := fun k hk1 ↦ by
            have hval : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
            rcases Nat.lt_trichotomy k.val 1 with hk0 | hk1' | hk2
            · have hk0_eig : eigInc L k.val = 0 := by rw [show k.val = 0 by omega, heig0]
              linarith
            · exact absurd hk1' hval
            · have hle := eigInc_mono hL_herm (by omega : 2 ≤ k.val) k.isLt; linarith
          have hv_col := eq_proj_smul_of_eigenvector hL_herm hu_orth hu_eig hne_eig hv_eig
          have hc_ne : u ⟨1, by omega⟩ ⬝ᵥ v ≠ 0 := fun h0 ↦ by
            rw [h0, zero_smul] at hv_col; exact hv_ne hv_col
          have hβ_zero : β₁ = 0 := by
            dsimp only [β₁]; rw [modalBeta_eq_dotProduct_unitDemand]
            have hdot : unitDemand p q ⬝ᵥ v =
                (u ⟨1, by omega⟩ ⬝ᵥ v) * (u ⟨1, by omega⟩ ⬝ᵥ unitDemand p q) := by
              conv_lhs => rw [hv_col]
              rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (unitDemand p q) _]
            rw [hv_orth] at hdot
            exact (mul_eq_zero.mp hdot.symm).resolve_left hc_ne
          rw [hβ_zero, zero_pow two_ne_zero] at hβ₁_pos; exact lt_irrefl 0 hβ₁_pos
        · exact hne ⟨1, by omega⟩ heq
      have hμ_avoid : ∀ k : Fin n, eigInc L k.val ≠ μ := fun k ↦ by
        rcases Nat.lt_trichotomy k.val 1 with hk0 | hk1 | hk2
        · have hk0_eig : eigInc L k.val = 0 := by rw [show k.val = 0 by omega, heig0]
          linarith
        · rw [hk1]; exact hμ_gt.ne
        · have hle := eigInc_mono hL_herm (by omega : 2 ≤ k.val) k.isLt; linarith
      have hdich := secular_dichotomy_of_pos (by omega) hconn p q hw_pos hu_orth hu_eig
        ⟨1, by omega⟩
      dsimp only at hdich
      change (∃ v : Fin n → ℝ, v ≠ 0 ∧ L *ᵥ v = μ • v ∧ unitDemand p q ⬝ᵥ v = 0) ∨
        ((IsUnit (L - μ • 1) ∧ _) ∧ ((∀ k : Fin n, eigInc L k.val ≠ μ) ∧
          1 + w * ∑ k : Fin n with 1 ≤ k.val,
            (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ) = 0)) at hdich
      have hsec : 1 + w * ∑ k : Fin n with 1 ≤ k.val,
          (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ) = 0 := by
        rcases hdich with ⟨v, hv_ne, hv_eig, _⟩ | ⟨_, _, hsec'⟩
        · exfalso
          have hcoef_zero : ∀ k : Fin n, u k ⬝ᵥ v = 0 := fun k ↦
            eigenvector_dotProduct_eq_zero hL_herm (hμ_avoid k) (hu_eig k) hv_eig
          have hv0 : v = 0 := by rw [eq_sum_orthonormal hu_orth v]; simp [hcoef_zero]
          exact hv_ne hv0
        · exact hsec'
      set H := ∑ k : Fin n with 3 ≤ k.val,
        (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ)
      have hsum_split :
          ∑ k : Fin n with 1 ≤ k.val, (unitDemand p q ⬝ᵥ u k) ^ 2 / (eigInc L k.val - μ) =
            β₁ ^ 2 / (eigInc L 1 - μ) + β₂ ^ 2 / (eigInc L 2 - μ) + H := by
        have hfilt1 : (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val) =
            insert (⟨1, by omega⟩ : Fin n)
              (insert (⟨2, by omega⟩ : Fin n) (Finset.univ.filter fun k : Fin n ↦ 3 ≤ k.val)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          dotProduct_comm (unitDemand p q) (u ⟨1, by omega⟩),
          dotProduct_comm (unitDemand p q) (u ⟨2, by omega⟩),
          ← modalBeta_eq_dotProduct_unitDemand, ← modalBeta_eq_dotProduct_unitDemand]
        ring
      have hH_le : H ≤ T₃ / (1 - ρ₀) := by
        rw [div_eq_inv_mul]
        exact higherModeTail_resolvent_le hn hconn p q hρ hgap3 ⟨hμ_ge, hμ_lt⟩ u
      have hH_nn : 0 ≤ H := Finset.sum_nonneg fun k hk ↦ by
        have hk3 : 3 ≤ k.val := (Finset.mem_filter.mp hk).2
        have hlt : μ < eigInc L k.val :=
          lt_of_lt_of_le hμ_lt (eigInc_mono hL_herm (by omega : 2 ≤ k.val) k.isLt)
        exact div_nonneg (sq_nonneg _) (sub_pos.mpr hlt).le
      have hγd : γ - d = μ - eigInc L 1 := by
        change spectralGap L - (spectralGap L - deltaGain L p q w) =
          algConn (chordLaplacian L p q w) - eigInc L 1
        rw [deltaGain_def, algConn_def, algConn_def]; ring
      have hγd_pos : 0 < γ - d := by linarith
      have hγd_le : γ - d ≤ γ := by linarith
      have hrearr : β₁ ^ 2 / (γ - d) = w⁻¹ + β₂ ^ 2 / d + H := by
        rw [hsum_split, show eigInc L 1 - μ = -(γ - d) by linarith,
          show eigInc L 2 - μ = d by linarith, div_neg] at hsec
        have hdiv := congrArg (· / w) hsec; simp only [zero_div] at hdiv
        field_simp [hw_pos.ne'] at hdiv ⊢; linarith
      have hmul_eq : d * β₁ ^ 2 = (γ - d) * β₂ ^ 2 + d * (γ - d) * (w⁻¹ + H) := by
        have hm := congrArg (· * (d * (γ - d))) hrearr
        field_simp [hd_pos.ne', hγd_pos.ne'] at hm ⊢; linarith
      have hstep : d * β₁ ^ 2 ≤ γ * β₂ ^ 2 + d * (θ₀ * β₁ ^ 2) := by
        have hwH_nn : 0 ≤ w⁻¹ + H := add_nonneg (inv_nonneg.mpr hw_pos.le) hH_nn
        have ht1 : (γ - d) * β₂ ^ 2 ≤ γ * β₂ ^ 2 := mul_le_mul_of_nonneg_right hγd_le (sq_nonneg _)
        have ht2 : d * (γ - d) * (w⁻¹ + H) ≤ d * γ * (w⁻¹ + T₃ / (1 - ρ₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hγd_le hd_pos.le)
            (add_le_add_right hH_le w⁻¹) hwH_nn (mul_nonneg hd_pos.le hγ_pos.le)
        have ht3 : d * γ * (w⁻¹ + T₃ / (1 - ρ₀)) ≤ d * (θ₀ * β₁ ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdom hd_pos.le
        linarith
      have h1θ_d : (1 - θ₀) * d ≤ γ * ε := by
        have hle1 : (1 - θ₀) * d * β₁ ^ 2 ≤ γ * (ε * β₁ ^ 2) :=
          (by linarith : (1 - θ₀) * d * β₁ ^ 2 ≤ γ * β₂ ^ 2).trans
            (mul_le_mul_of_nonneg_left hβ₂ hγ_pos.le)
        exact le_of_mul_le_mul_right (by linarith : ((1 - θ₀) * d) * β₁ ^ 2 ≤ (γ * ε) * β₁ ^ 2)
          hβ₁_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ h1θ]; linarith
  have hC_pos : 0 < L₀ / (w₀ * (1 - θ₀)) := by positivity
  have hγ_le_wn : γ ≤ (L₀ / w₀) * (w / (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hγ_le_n2 : γ ≤ L₀ / (n : ℝ) ^ 2 := by
      dsimp only [γ]; rw [spectralGap_def]; linarith [h1_pos]
    have hn2_le : L₀ / (n : ℝ) ^ 2 ≤ L₀ / (n : ℝ) :=
      div_le_div_of_nonneg_left hL₀.le hn_pos (by nlinarith)
    calc γ ≤ L₀ / (n : ℝ) := hγ_le_n2.trans hn2_le
      _ ≤ (L₀ / (n : ℝ)) * (w / w₀) :=
          le_mul_of_one_le_right (div_nonneg hL₀.le hn_pos.le) ((one_le_div hw₀).mpr hw_ge)
      _ = (L₀ / w₀) * (w / (n : ℝ)) := by ring
  have hbound_wn : d ≤ (L₀ / (w₀ * (1 - θ₀))) * (w / (n : ℝ)) * ε := by
    calc d ≤ γ / (1 - θ₀) * ε := hbound_gamma
      _ ≤ ((L₀ / w₀) * (w / (n : ℝ))) / (1 - θ₀) * ε := by gcongr
      _ = (L₀ / (w₀ * (1 - θ₀))) * (w / (n : ℝ)) * ε := by
        simp only [div_eq_mul_inv, mul_inv]; ring
  exact ⟨⟨hd_nn, hbound_gamma⟩, ⟨hC_pos, hbound_wn⟩⟩

/-- **From ceiling deficit to near-optimality**: for any Hermitian matrix `L` of order `4 ≤ n`,
any admissible chord `s(p, q) ∈ admissibleChords n`, and any `w ≥ 0`,
`0 ≤ max_{e ∈ admissibleChords n} deltaGainSym2 L w e - deltaGain L p q w ≤`
`spectralGap L - deltaGain L p q w`. -/
theorem sup_deltaGain_sub_le_ceiling_deficit (hn : 4 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) {p q : Fin n} (hpq : s(p, q) ∈ admissibleChords n) {w : ℝ}
    (hw : 0 ≤ w) :
    0 ≤ (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L w) -
        deltaGain L p q w ∧
      (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L w) -
        deltaGain L p q w ≤ spectralGap L - deltaGain L p q w := by
  have hle_sup : deltaGain L p q w ≤
      (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L w) := by
    rw [← deltaGainSym2_mk L w p q]; exact Finset.le_sup' (deltaGainSym2 L w) hpq
  have hsup_le : (admissibleChords n).sup' (admissibleChords_nonempty hn) (deltaGainSym2 L w) ≤
      spectralGap L := by
    rw [Finset.sup'_le_iff]; intro e _
    induction e using Sym2.ind with
    | _ u v => rw [deltaGainSym2_mk]; exact (deltaGain_bounds (by omega) hL u v hw).2
  exact ⟨sub_nonneg.mpr hle_sup, sub_le_sub_right hsup_le _⟩

end TwoModeComparison

end Papers.arxiv_2605_24479

end
