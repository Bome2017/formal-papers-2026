module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Hung Tran, "A Projection Identity for
   Simplices: Sharp Inequalities, Converse Results, and Affine Projections", arXiv:2609.01226
   (v1), https://arxiv.org/abs/2609.01226. Original paper copyright (c) 2026 Quang Hung Tran,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2609_01226.GramSpectrum

/-!
# Spectral Interval Collapse and Non-Orthogonal Simplex Benchmark

This module formalizes the spectral-interval collapse lemma of Section 4 ("General simplices and
the Gram spectrum") of Quang Hung Tran, *A Projection Identity for Simplices: Sharp Inequalities,
Converse Results, and Affine Projections* (`arXiv:2609.01226v1`), together with a concrete `n = 3`
non-orthogonal simplex witness showing strict containment `σ₁⁻ < 1 < σ₁⁺`.

## Main declarations

* `Papers.«arxiv-2609.01226».frameEigenvalues_eq_one_iff_isRightEdgeSystem`: all frame eigenvalues
  equal `1` if and only if `u` is a right edge system.
* `Papers.«arxiv-2609.01226».spectralSumLower_le_finrank_and_le_spectralSumUpper`,
  `Papers.«arxiv-2609.01226».spectralSumUpper_eq_finrank_iff_eigenvalues_eq_one`,
  `Papers.«arxiv-2609.01226».spectralSumUpper_eq_finrank_iff_isRightEdgeSystem`,
  `Papers.«arxiv-2609.01226».spectralSumLower_eq_finrank_iff_eigenvalues_eq_one`,
  `Papers.«arxiv-2609.01226».spectralSumLower_eq_finrank_iff_isRightEdgeSystem`: collapse of the
  spectral interval `[σ_k⁻, σ_k⁺]` to `k` if and only if all eigenvalues equal `1` (right simplex).
* `Papers.«arxiv-2609.01226».nonOrthogonalTetraEdges`,
  `Papers.«arxiv-2609.01226».linearIndependent_nonOrthogonalTetraEdges`,
  `Papers.«arxiv-2609.01226».not_isRightEdgeSystem_nonOrthogonalTetraEdges`,
  `Papers.«arxiv-2609.01226».spectralSum_strict_nonOrthogonalTetraEdges`: concrete `n = 3`
  non-orthogonal simplex benchmark exhibiting `σ₁⁻ < 1 < σ₁⁺`.

## Source correspondence

`projection_identity_simplices.tex` (Section 4,
`arXiv:2609.01226v1`):
* `\label{lem:interval}` (lines 431–447) → `spectralSumLower_le_finrank_and_le_spectralSumUpper`,
  `spectralSumUpper_eq_finrank_iff_eigenvalues_eq_one`,
  `spectralSumUpper_eq_finrank_iff_isRightEdgeSystem`,
  `spectralSumLower_eq_finrank_iff_eigenvalues_eq_one`,
  `spectralSumLower_eq_finrank_iff_isRightEdgeSystem`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Helper Lemmas -/

section Helpers

private lemma card_filter_lt_eq'' {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)).card = k := by
  have heq : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma disjoint_filter_lt_ge'' (n k : ℕ) :
    Disjoint (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k))
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
  omega

private lemma union_filter_lt_ge'' (n k : ℕ) :
    Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) ∪
      Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)) = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_or_ge (j : ℕ) k

private lemma card_filter_ge_eq'' {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))).card : ℝ) = (n : ℝ) - (k : ℝ) := by
  have hcard_tot :
      (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)).card +
        (Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))).card = n := by
    rw [← Finset.card_union_of_disjoint (disjoint_filter_lt_ge'' n k), union_filter_lt_ge'' n k,
      Finset.card_fin]
  rw [card_filter_lt_eq'' hk] at hcard_tot
  have hcast :
      ((k + (Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))).card : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard_tot
  rw [Nat.cast_add] at hcast
  linarith

end Helpers

/-! ### Spectral Interval Lemma and Orthogonality Characterization -/

section SpectralInterval

/-- For nonzero edge vectors `u`, all frame eigenvalues equal `1` if and only if `u` is a right
edge system. -/
theorem frameEigenvalues_eq_one_iff_isRightEdgeSystem {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    (∀ j : Fin n, frameEigenvalues u j = 1) ↔ IsRightEdgeSystem u := by
  rw [← frameEnd_eq_id_iff hu]
  constructor
  · intro heig
    let b := (isSymmetric_frameEnd u).eigenvectorBasis finrank_euclideanSpace_fin
    apply b.toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis,
      (isSymmetric_frameEnd u).apply_eigenvectorBasis finrank_euclideanSpace_fin j,
      ← frameEigenvalues_def u, heig j, RCLike.ofReal_real_eq_id, id_eq, one_smul,
      LinearMap.id_apply]
  · intro hid
    have hconst : Antitone (fun _ : Fin n ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
    have heig : ∀ j : Fin n,
        frameEnd u (EuclideanSpace.basisFun (Fin n) ℝ j) =
          (1 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ j := fun j ↦ by
      rw [hid, LinearMap.id_apply, one_smul]
    have hfun := (isSymmetric_frameEnd u).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
      (EuclideanSpace.basisFun (Fin n) ℝ) hconst heig
    intro j
    rw [frameEigenvalues_def, hfun]

/-- **Spectral interval bounds**: for any simplex `u` and `1 ≤ k < n`, `σ_k⁻ ≤ k ≤ σ_k⁺`. -/
theorem spectralSumLower_le_finrank_and_le_spectralSumUpper {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    spectralSumLower u k ≤ (k : ℝ) ∧ (k : ℝ) ≤ spectralSumUpper u k := by
  have hupper : ∀ {m : ℕ}, 1 ≤ m → m < n → (m : ℝ) ≤ spectralSumUpper u m := by
    intro m hm_lo hm_hi
    let Slt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m)
    let Sge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ))
    let m0 : Fin n := ⟨m - 1, by omega⟩
    let m1 : Fin n := ⟨m, hm_hi⟩
    have hdisj : Disjoint Slt Sge := disjoint_filter_lt_ge'' n m
    have hunion : Slt ∪ Sge = Finset.univ := union_filter_lt_ge'' n m
    have hsum_split : spectralSumUpper u m + ∑ j ∈ Sge, frameEigenvalues u j = (n : ℝ) := by
      rw [spectralSumUpper_def, ← Finset.sum_union hdisj, hunion]
      exact sum_frameEigenvalues hu.ne_zero
    have hcard_lt : (Slt.card : ℝ) = (m : ℝ) := by
      rw [card_filter_lt_eq'' hm_hi.le]
    have hcard_ge : (Sge.card : ℝ) = (n : ℝ) - (m : ℝ) := card_filter_ge_eq'' hm_hi.le
    have hlt_bound : (m : ℝ) * frameEigenvalues u m0 ≤ spectralSumUpper u m := by
      rw [spectralSumUpper_def, ← hcard_lt, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show j.1 ≤ m - 1 by omega))
    have hge_bound :
        (n : ℝ) - spectralSumUpper u m ≤ ((n : ℝ) - (m : ℝ)) * frameEigenvalues u m1 := by
      have hsum_ge : ∑ j ∈ Sge, frameEigenvalues u j = (n : ℝ) - spectralSumUpper u m := by
        linarith
      rw [← hsum_ge, ← hcard_ge, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show m ≤ j.1 by omega))
    have hm1_le_m0 : frameEigenvalues u m1 ≤ frameEigenvalues u m0 :=
      frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show m - 1 ≤ m by omega))
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnm_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm_hi.le
      linarith
    have hmul1 : (m : ℝ) * ((n : ℝ) - (m : ℝ)) * frameEigenvalues u m0 ≤
        ((n : ℝ) - (m : ℝ)) * spectralSumUpper u m := by
      have h := mul_le_mul_of_nonneg_left hlt_bound hnm_nonneg
      linarith
    have hmul2 : (m : ℝ) * ((n : ℝ) - spectralSumUpper u m) ≤
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * frameEigenvalues u m1 := by
      have h := mul_le_mul_of_nonneg_left hge_bound hm_nonneg
      linarith
    have hmul3 : (m : ℝ) * ((n : ℝ) - (m : ℝ)) * frameEigenvalues u m1 ≤
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * frameEigenvalues u m0 :=
      mul_le_mul_of_nonneg_left hm1_le_m0 (mul_nonneg hm_nonneg hnm_nonneg)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hn1 : 1 ≤ n := by omega
      exact_mod_cast hn1
    have hn_le : (n : ℝ) * (m : ℝ) ≤ (n : ℝ) * spectralSumUpper u m := by
      linarith
    exact le_of_mul_le_mul_left hn_le hn_pos
  have hk_upper := hupper hk_lo hk_hi
  have hk_compl := hupper (m := n - k) (by omega) (by omega)
  have hcompl := spectralSumUpper_add_spectralSumLower_compl hu.ne_zero (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk_hi.le] at hcompl
  have hcast_sub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk_hi.le]
  rw [hcast_sub] at hk_compl
  exact ⟨by linarith, hk_upper⟩

/-- **Upper spectral collapse (eigenvalue form)**: for a simplex `u` and `1 ≤ k < n`,
`σ_k⁺ = k` if and only if all frame/Gram eigenvalues equal `1`. -/
theorem spectralSumUpper_eq_finrank_iff_eigenvalues_eq_one {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    spectralSumUpper u k = (k : ℝ) ↔ ∀ j : Fin n, frameEigenvalues u j = 1 := by
  let Slt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)
  let Sge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))
  constructor
  · intro heq
    let k0 : Fin n := ⟨k - 1, by omega⟩
    let k1 : Fin n := ⟨k, hk_hi⟩
    have hdisj : Disjoint Slt Sge := disjoint_filter_lt_ge'' n k
    have hunion : Slt ∪ Sge = Finset.univ := union_filter_lt_ge'' n k
    have hcard_lt : (Slt.card : ℝ) = (k : ℝ) := by rw [card_filter_lt_eq'' hk_hi.le]
    have hcard_ge : (Sge.card : ℝ) = (n : ℝ) - (k : ℝ) := card_filter_ge_eq'' hk_hi.le
    have hsum_ge : ∑ j ∈ Sge, frameEigenvalues u j = (n : ℝ) - (k : ℝ) := by
      have htot := sum_frameEigenvalues hu.ne_zero
      rw [← hunion, Finset.sum_union hdisj, ← spectralSumUpper_def, heq] at htot
      linarith
    have hk0_le_1 : frameEigenvalues u k0 ≤ 1 := by
      have hlt : (Slt.card : ℝ) * frameEigenvalues u k0 ≤ spectralSumUpper u k := by
        rw [spectralSumUpper_def, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show j.1 ≤ k - 1 by omega))
      rw [hcard_lt, heq] at hlt
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_lo
      nlinarith
    have h1_le_k1 : 1 ≤ frameEigenvalues u k1 := by
      have hge : ∑ j ∈ Sge, frameEigenvalues u j ≤ (Sge.card : ℝ) * frameEigenvalues u k1 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show k ≤ j.1 by omega))
      rw [hsum_ge, hcard_ge] at hge
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
        have hlt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_hi
        linarith
      nlinarith
    have hk1_le_k0 : frameEigenvalues u k1 ≤ frameEigenvalues u k0 :=
      frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show k - 1 ≤ k by omega))
    have hk0_eq : frameEigenvalues u k0 = 1 := le_antisymm hk0_le_1 (h1_le_k1.trans hk1_le_k0)
    have hk1_eq : frameEigenvalues u k1 = 1 := le_antisymm (hk1_le_k0.trans hk0_le_1) h1_le_k1
    have hdiff_lt : ∑ j ∈ Slt, (frameEigenvalues u j - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← spectralSumUpper_def, heq, Finset.sum_const, nsmul_eq_mul,
        mul_one, hcard_lt, sub_self]
    have hdiff_ge : ∑ j ∈ Sge, (1 - frameEigenvalues u j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_ge, hsum_ge,
        sub_self]
    have hnonneg_lt : ∀ j ∈ Slt, 0 ≤ frameEigenvalues u j - 1 := fun j hj ↦ by
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : frameEigenvalues u k0 ≤ frameEigenvalues u j :=
        frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show j.1 ≤ k - 1 by omega))
      linarith
    have hnonneg_ge : ∀ j ∈ Sge, 0 ≤ 1 - frameEigenvalues u j := fun j hj ↦ by
      simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : frameEigenvalues u j ≤ frameEigenvalues u k1 :=
        frameEigenvalues_antitone u (Fin.mk_le_mk.mpr (show k ≤ j.1 by omega))
      linarith
    intro j
    by_cases hj : (j : ℕ) < k
    · have hjS : j ∈ Slt := by simp [Slt, hj]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_lt).mp hdiff_lt j hjS
      linarith
    · have hjS : j ∈ Sge := by simp [Sge]; omega
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_ge).mp hdiff_ge j hjS
      linarith
  · intro hall
    rw [spectralSumUpper_def]
    simp_rw [hall]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt_eq'' hk_hi.le]

/-- **Upper spectral collapse (geometric form)**: for a simplex `u` and `1 ≤ k < n`,
`σ_k⁺ = k` if and only if `u` is a right edge system. -/
theorem spectralSumUpper_eq_finrank_iff_isRightEdgeSystem {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    spectralSumUpper u k = (k : ℝ) ↔ IsRightEdgeSystem u :=
  (spectralSumUpper_eq_finrank_iff_eigenvalues_eq_one hu hk_lo hk_hi).trans
    (frameEigenvalues_eq_one_iff_isRightEdgeSystem hu.ne_zero)

/-- **Lower spectral collapse (eigenvalue form)**: for a simplex `u` and `1 ≤ k < n`,
`σ_k⁻ = k` if and only if all frame/Gram eigenvalues equal `1`. -/
theorem spectralSumLower_eq_finrank_iff_eigenvalues_eq_one {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    spectralSumLower u k = (k : ℝ) ↔ ∀ j : Fin n, frameEigenvalues u j = 1 := by
  have hcompl := spectralSumUpper_add_spectralSumLower_compl hu.ne_zero (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk_hi.le] at hcompl
  have heq_iff :
      spectralSumLower u k = (k : ℝ) ↔ spectralSumUpper u (n - k) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_hi.le]
    constructor <;> intro h <;> linarith
  exact heq_iff.trans
    (spectralSumUpper_eq_finrank_iff_eigenvalues_eq_one hu (k := n - k) (by omega) (by omega))

/-- **Lower spectral collapse (geometric form)**: for a simplex `u` and `1 ≤ k < n`,
`σ_k⁻ = k` if and only if `u` is a right edge system. -/
theorem spectralSumLower_eq_finrank_iff_isRightEdgeSystem {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u)
    (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    spectralSumLower u k = (k : ℝ) ↔ IsRightEdgeSystem u :=
  (spectralSumLower_eq_finrank_iff_eigenvalues_eq_one hu hk_lo hk_hi).trans
    (frameEigenvalues_eq_one_iff_isRightEdgeSystem hu.ne_zero)

end SpectralInterval

/-! ### Non-Vacuity Benchmark (`n = 3`, Non-Orthogonal Simplex) -/

section Benchmark

/-- A concrete non-orthogonal simplex edge family in `ℝ³` with edges
`(1, 0, 0)`, `(1, 1, 0)`, `(0, 0, 1)`. -/
noncomputable def nonOrthogonalTetraEdges : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 1, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]

/-- The edge family `nonOrthogonalTetraEdges` is linearly independent in `ℝ³`. -/
theorem linearIndependent_nonOrthogonalTetraEdges :
    LinearIndependent ℝ nonOrthogonalTetraEdges := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : ∑ j : Fin 3, g j • nonOrthogonalTetraEdges j = 0 := hg
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hsum
  have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hsum
  have hc2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hsum
  simp only [Fin.sum_univ_three, Fin.isValue, nonOrthogonalTetraEdges, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc0 hc1 hc2
  have hg2 : g 2 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- The edge family `nonOrthogonalTetraEdges` is not a right edge system. -/
theorem not_isRightEdgeSystem_nonOrthogonalTetraEdges :
    ¬ IsRightEdgeSystem nonOrthogonalTetraEdges := by
  intro hr
  have h01 : ⟪nonOrthogonalTetraEdges 0, nonOrthogonalTetraEdges 1⟫_ℝ = 0 :=
    hr.pairwise_inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)
  have hval : ⟪nonOrthogonalTetraEdges 0, nonOrthogonalTetraEdges 1⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [nonOrthogonalTetraEdges, RCLike.inner_apply]
  linarith

/-- For the concrete non-orthogonal simplex `nonOrthogonalTetraEdges` in `ℝ³`, the spectral
interval `[σ₁⁻, σ₁⁺]` strictly contains `1`: `σ₁⁻ < 1 < σ₁⁺`. -/
theorem spectralSum_strict_nonOrthogonalTetraEdges :
    spectralSumLower nonOrthogonalTetraEdges 1 < 1 ∧
      1 < spectralSumUpper nonOrthogonalTetraEdges 1 := by
  have hu := linearIndependent_nonOrthogonalTetraEdges
  have hnot := not_isRightEdgeSystem_nonOrthogonalTetraEdges
  obtain ⟨hlo, hhi⟩ := spectralSumLower_le_finrank_and_le_spectralSumUpper hu
    (k := 1) le_rfl (by decide)
  have hne_lo : spectralSumLower nonOrthogonalTetraEdges 1 ≠ 1 := by
    intro heq
    exact hnot ((spectralSumLower_eq_finrank_iff_isRightEdgeSystem hu le_rfl (by decide)).mp
      (by simpa using heq))
  have hne_hi : spectralSumUpper nonOrthogonalTetraEdges 1 ≠ 1 := by
    intro heq
    exact hnot ((spectralSumUpper_eq_finrank_iff_isRightEdgeSystem hu le_rfl (by decide)).mp
      (by simpa using heq))
  exact ⟨lt_of_le_of_ne (by simpa using hlo) hne_lo,
    lt_of_le_of_ne (by simpa using hhi) hne_hi.symm⟩

end Benchmark

end Papers.arxiv_2609_01226

end
