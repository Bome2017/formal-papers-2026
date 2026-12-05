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

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Ky Fan Equality Characterization and Attainment for the Frame Spectrum

This module formalizes the invariant-subspace equality characterizations and universal attainment
theorems of Section 4 ("General simplices and the Gram spectrum") of Quang Hung Tran,
*A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*
(`arXiv:2609.01226v1`).

## Main declarations

* `Papers.«arxiv-2609.01226».isSymmetric_frameEnd_restrict`,
  `Papers.«arxiv-2609.01226».subspaceProjTrace_eq_spectralSumUpper_iff`,
  `Papers.«arxiv-2609.01226».subspaceProjTrace_eq_spectralSumLower_iff`: exact equality
  characterizations (`L` is `frameEnd u`-invariant and the restricted eigenvalues match the top or
  bottom `k` eigenvalues of `frameEnd u` counted with multiplicity).
* `Papers.«arxiv-2609.01226».exists_subspace_subspaceProjTrace_eq_spectralSumUpper`,
  `Papers.«arxiv-2609.01226».exists_subspace_subspaceProjTrace_eq_spectralSumLower`: existence of
  `k`-dimensional subspaces attaining `σ_k⁺` and `σ_k⁻`.
* `Papers.«arxiv-2609.01226».exists_subspace_gram_dist_origin_sq_eq_spectralSumUpper`,
  `Papers.«arxiv-2609.01226».exists_subspace_gram_dist_origin_sq_eq_spectralSumLower`,
  `Papers.«arxiv-2609.01226».exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumUpper`,
  `Papers.«arxiv-2609.01226».exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumLower`:
  universal attainment of all four `λ = 0` and `λ = 1` spectral bounds.

## Source correspondence

`projection_identity_simplices.tex` (Section 4,
`arXiv:2609.01226v1`):
* `\label{thm:kyfan}` (equality and attainment, lines 399–412) → `isSymmetric_frameEnd_restrict`,
  `subspaceProjTrace_eq_spectralSumUpper_iff`, `subspaceProjTrace_eq_spectralSumLower_iff`,
  `exists_subspace_subspaceProjTrace_eq_spectralSumUpper`,
  `exists_subspace_subspaceProjTrace_eq_spectralSumLower`.
* `\label{cor:gramcases}` (attainment part, lines 414–423) →
  `exists_subspace_gram_dist_origin_sq_eq_spectralSumUpper`,
  `exists_subspace_gram_dist_origin_sq_eq_spectralSumLower`,
  `exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumUpper`,
  `exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumLower`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Helper Lemmas -/

section Helpers

private lemma trace_starProjection_eq_finrank_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℝ E) :
    LinearMap.trace ℝ E L.starProjection.toLinearMap = (Module.finrank ℝ L : ℝ) := by
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range
    (f := (L.starProjection.toLinearMap : Module.End ℝ E)) (a := (1 : ℝ))
    (by
      ext1 x
      change L.starProjection (L.starProjection x) = (1 : ℝ) • L.starProjection x
      rw [one_smul]
      exact Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x))
  rw [one_mul, L.range_starProjection] at htr
  exact htr

private lemma inner_starProjection_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℝ E) [L.HasOrthogonalProjection] (x : E) :
    ⟪x, L.starProjection x⟫_ℝ = ‖L.starProjection x‖ ^ 2 := by
  have h := L.re_inner_starProjection_eq_normSq x
  rw [RCLike.re_to_real, real_inner_comm] at h
  rw [Submodule.starProjection_apply, Submodule.norm_coe]
  exact h

private lemma trace_starProjection_comp_eq_sum_eigenvalues_mul_sq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : Submodule ℝ E) :
    LinearMap.trace ℝ E (L.starProjection.toLinearMap ∘ₗ T) =
      ∑ j : Fin n, hT.eigenvalues hn j *
        ‖L.starProjection (hT.eigenvectorBasis hn j)‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ⟪b j, L.starProjection (T (b j))⟫_ℝ = _
  rw [hT.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq, map_smul,
    real_inner_smul_right, inner_starProjection_self]

private lemma sum_norm_starProjection_eigenbasis_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : Submodule ℝ E) :
    ∑ j : Fin n, ‖L.starProjection (hT.eigenvectorBasis hn j)‖ ^ 2 =
      (Module.finrank ℝ L : ℝ) := by
  let b := hT.eigenvectorBasis hn
  rw [← trace_starProjection_eq_finrank_general L, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (inner_starProjection_self L (b j)).symm

private lemma card_filter_lt_eq' {n k : ℕ} (hk : k ≤ n) :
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

private lemma disjoint_filter_lt_ge' (n k : ℕ) :
    Disjoint (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k))
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
  omega

private lemma union_filter_lt_ge' (n k : ℕ) :
    Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) ∪
      Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ)) = Finset.univ := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_or_ge (j : ℕ) k

private lemma filter_downward_closed_eq {n : ℕ} {A : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ A → i ∈ A) :
    ∀ j : Fin n, j ∈ A ↔ (j : ℕ) < A.card := by
  have hsub : A ⊆ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A.card) := by
    intro j hjA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (j : ℕ)) ⊆ A := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hdown i j (Fin.mk_le_mk.mpr hi) hjA
    have hcard :
        (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (j : ℕ))).card = j.1 + 1 := by
      have heq : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (j : ℕ)) =
          Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < j.1 + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [heq, card_filter_lt_eq' j.2]
    have hle_card := Finset.card_le_card hle
    omega
  have hcard_eq :
      (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A.card)).card = A.card :=
    card_filter_lt_eq' (by simpa [Finset.card_fin] using Finset.card_le_univ A)
  have hfull : A = Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A.card) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)
  intro j
  nth_rw 1 [hfull]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma trace_starProjection_comp_eq_sum_eigenvalues_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n k : ℕ} (hn : Module.finrank ℝ E = n)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L = k) (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    LinearMap.trace ℝ E (L.starProjection.toLinearMap ∘ₗ T) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), hT.eigenvalues hn j ↔
      ∃ hinv : ∀ x ∈ L, T x ∈ L, ∀ j : Fin k,
        (hT.restrict_invariant hinv).eigenvalues hL j =
          hT.eigenvalues hn ⟨j.1, lt_trans j.2 hk_hi⟩ := by
  let b := hT.eigenvectorBasis hn
  let μ := hT.eigenvalues hn
  constructor
  · intro heq
    let p : Fin n → ℝ := fun j ↦ ‖L.starProjection (b j)‖ ^ 2
    let k0 : Fin n := ⟨k - 1, by omega⟩
    let c : ℝ := μ k0
    let Slt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)
    let Sge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ (j : ℕ))
    have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ sq_nonneg _
    have hp_le_one : ∀ j, p j ≤ 1 := fun j ↦ by
      have hnorm : ‖L.starProjection (b j)‖ ≤ 1 := by
        simpa [b.orthonormal.1 j] using L.norm_starProjection_apply_le (b j)
      nlinarith [norm_nonneg (L.starProjection (b j))]
    have hp_sum : ∑ j : Fin n, p j = (k : ℝ) := by
      rw [← hL]
      exact sum_norm_starProjection_eigenbasis_sq hT hn L
    have hdisj : Disjoint Slt Sge := disjoint_filter_lt_ge' n k
    have hunion : Slt ∪ Sge = Finset.univ := union_filter_lt_ge' n k
    have hcard_Slt : (Slt.card : ℝ) = (k : ℝ) := by
      rw [card_filter_lt_eq' hk_hi.le]
    have hmass : ∑ j ∈ Slt, (1 - p j) = ∑ j ∈ Sge, p j := by
      have hsplit : ∑ j ∈ Slt, p j + ∑ j ∈ Sge, p j = (k : ℝ) := by
        rw [← Finset.sum_union hdisj, hunion, hp_sum]
      have h1 : ∑ j ∈ Slt, (1 : ℝ) = (k : ℝ) := by simp [hcard_Slt]
      rw [Finset.sum_sub_distrib, h1]
      linarith
    have hgap :
        ∑ j ∈ Slt, (μ j - c) * (1 - p j) + ∑ j ∈ Sge, (c - μ j) * p j = 0 := by
      have htr : ∑ j : Fin n, μ j * p j = ∑ j ∈ Slt, μ j := by
        rw [← trace_starProjection_comp_eq_sum_eigenvalues_mul_sq_norm hT hn L]
        exact heq
      have hsplit_tr :
          ∑ j ∈ Slt, μ j * p j + ∑ j ∈ Sge, μ j * p j = ∑ j ∈ Slt, μ j := by
        rw [← Finset.sum_union hdisj, hunion, htr]
      have hcmass : ∑ j ∈ Slt, c * (1 - p j) - ∑ j ∈ Sge, c * p j = 0 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hmass, sub_self]
      calc
        ∑ j ∈ Slt, (μ j - c) * (1 - p j) + ∑ j ∈ Sge, (c - μ j) * p j
            = (∑ j ∈ Slt, μ j * (1 - p j) - ∑ j ∈ Sge, μ j * p j) -
                (∑ j ∈ Slt, c * (1 - p j) - ∑ j ∈ Sge, c * p j) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              ring
        _ = (∑ j ∈ Slt, μ j - (∑ j ∈ Slt, μ j * p j + ∑ j ∈ Sge, μ j * p j)) - 0 := by
              rw [hcmass]
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
              ring
        _ = 0 := by rw [hsplit_tr, sub_self, sub_zero]
    have hterm_lt : ∀ j ∈ Slt, 0 ≤ (μ j - c) * (1 - p j) := by
      intro j hj
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_le : j ≤ k0 := Fin.mk_le_mk.mpr (by omega)
      exact mul_nonneg (sub_nonneg.mpr (hT.eigenvalues_antitone hn hj_le))
        (sub_nonneg.mpr (hp_le_one j))
    have hterm_ge : ∀ j ∈ Sge, 0 ≤ (c - μ j) * p j := by
      intro j hj
      simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hk0_le : k0 ≤ j := Fin.mk_le_mk.mpr (by omega)
      exact mul_nonneg (sub_nonneg.mpr (hT.eigenvalues_antitone hn hk0_le)) (hp_nonneg j)
    have hsum_lt0 : ∑ j ∈ Slt, (μ j - c) * (1 - p j) = 0 := by
      have hs1 : 0 ≤ ∑ j ∈ Slt, (μ j - c) * (1 - p j) := Finset.sum_nonneg hterm_lt
      have hs2 : 0 ≤ ∑ j ∈ Sge, (c - μ j) * p j := Finset.sum_nonneg hterm_ge
      linarith
    have hsum_ge0 : ∑ j ∈ Sge, (c - μ j) * p j = 0 := by
      linarith
    have hb_mem_L : ∀ j : Fin n, c < μ j → b j ∈ L := by
      intro j hjc
      have hjSlt : j ∈ Slt := by
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot
        have hk0_le : k0 ≤ j := Fin.mk_le_mk.mpr (by omega)
        exact absurd (hT.eigenvalues_antitone hn hk0_le) (not_le.mpr hjc)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm_lt).mp hsum_lt0 j hjSlt
      have hp1 : p j = 1 := by
        rcases mul_eq_zero.mp hz with hdiff | h1p
        · exfalso; linarith
        · linarith
      have hnorm_eq : ‖L.starProjection (b j)‖ = ‖b j‖ := by
        rw [b.orthonormal.1 j]
        have hsq1 : ‖L.starProjection (b j)‖ ^ 2 = 1 := hp1
        nlinarith [norm_nonneg (L.starProjection (b j))]
      exact (L.mem_iff_norm_starProjection (b j)).mpr hnorm_eq
    have hb_mem_orth : ∀ j : Fin n, μ j < c → b j ∈ Lᗮ := by
      intro j hjc
      have hjSge : j ∈ Sge := by
        simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot
        have hj_le : j ≤ k0 := Fin.mk_le_mk.mpr (by omega)
        exact absurd (hT.eigenvalues_antitone hn hj_le) (not_le.mpr hjc)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm_ge).mp hsum_ge0 j hjSge
      have hp0 : p j = 0 := by
        rcases mul_eq_zero.mp hz with hdiff | hp0
        · exfalso; linarith
        · exact hp0
      have hproj0 : L.starProjection (b j) = 0 := by
        rw [← norm_eq_zero]
        exact sq_eq_zero_iff.mp hp0
      have hsub_orth := L.sub_starProjection_mem_orthogonal (b j)
      rwa [hproj0, sub_zero] at hsub_orth
    let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ c < μ j)
    have hA_down : ∀ i j : Fin n, i ≤ j → j ∈ A → i ∈ A := by
      intro i j hij hjA
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hjA ⊢
      exact lt_of_lt_of_le hjA (hT.eigenvalues_antitone hn hij)
    have hA_mem_iff : ∀ j : Fin n, j ∈ A ↔ (j : ℕ) < A.card :=
      filter_downward_closed_eq hA_down
    have hA_card_lt : A.card < k := by
      by_contra hnot
      have hk0_mem : k0 ∈ A := (hA_mem_iff k0).mpr (by dsimp [k0]; omega)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, c] at hk0_mem
      exact lt_irrefl (μ k0) hk0_mem
    have hT_split : ∀ x ∈ L,
        T x = (∑ j ∈ A, (μ j * ⟪b j, x⟫_ℝ) • b j) +
          c • (x - ∑ j ∈ A, ⟪b j, x⟫_ℝ • b j) := by
      intro x hxL
      have hx_rep : x = ∑ j : Fin n, ⟪b j, x⟫_ℝ • b j := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' x).symm
      have hTx : T x = ∑ j : Fin n, (μ j * ⟪b j, x⟫_ℝ) • b j := by
        conv_lhs => rw [hx_rep]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, show b j = hT.eigenvectorBasis hn j from rfl,
          hT.apply_eigenvectorBasis hn j, RCLike.ofReal_real_eq_id, id_eq, smul_smul, mul_comm]
      have htail :
          ∑ j ∈ Finset.univ \ A, (μ j * ⟪b j, x⟫_ℝ) • b j =
            ∑ j ∈ Finset.univ \ A, (c * ⟪b j, x⟫_ℝ) • b j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_sdiff] at hj
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rcases lt_or_eq_of_le hj with hltc | heqc
        · have h0 : ⟪b j, x⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact hb_mem_orth j hltc x hxL
          simp [h0]
        · rw [heqc]
      have hdisjA : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
      have hunionA : A ∪ (Finset.univ \ A) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ A)
      have hsum_split1 :
          ∑ j : Fin n, (μ j * ⟪b j, x⟫_ℝ) • b j =
            (∑ j ∈ A, (μ j * ⟪b j, x⟫_ℝ) • b j) +
              ∑ j ∈ Finset.univ \ A, (μ j * ⟪b j, x⟫_ℝ) • b j := by
        rw [← Finset.sum_union hdisjA, hunionA]
      have hsum_split2 :
          x - ∑ j ∈ A, ⟪b j, x⟫_ℝ • b j =
            ∑ j ∈ Finset.univ \ A, ⟪b j, x⟫_ℝ • b j := by
        conv_lhs =>
          lhs
          rw [hx_rep, ← hunionA, Finset.sum_union hdisjA]
        rw [add_sub_cancel_left]
      rw [hTx, hsum_split1, htail, hsum_split2, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    have hinv : ∀ x ∈ L, T x ∈ L := by
      intro x hxL
      rw [hT_split x hxL]
      have hxA : ∑ j ∈ A, ⟪b j, x⟫_ℝ • b j ∈ L :=
        Submodule.sum_mem L fun j hjA ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hjA
          exact L.smul_mem _ (hb_mem_L j hjA)
      refine L.add_mem (Submodule.sum_mem L fun j hjA ↦ ?_) (L.smul_mem c (L.sub_mem hxL hxA))
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hjA
      exact L.smul_mem _ (hb_mem_L j hjA)
    refine ⟨hinv, fun j ↦ ?_⟩
    have hbA : ∀ i : Fin A.card, b ⟨i.1, by omega⟩ ∈ L := fun i ↦ by
      refine hb_mem_L ⟨i.1, by omega⟩ ?_
      have hiA : (⟨i.1, by omega⟩ : Fin n) ∈ A := (hA_mem_iff _).mpr i.2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
      exact hiA
    let vA : Fin A.card → L := fun i ↦ ⟨b ⟨i.1, by omega⟩, hbA i⟩
    have hvA_on : Orthonormal ℝ vA := by
      rw [orthonormal_iff_ite]
      intro i₁ i₂
      change ⟪b ⟨i₁.1, by omega⟩, b ⟨i₂.1, by omega⟩⟫_ℝ = if i₁ = i₂ then 1 else 0
      rw [orthonormal_iff_ite.mp b.orthonormal ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩]
      simp [Fin.ext_iff]
    let W : Submodule ℝ L := Submodule.span ℝ (Set.range vA)
    have hW_dim : Module.finrank ℝ W = A.card := by
      rw [finrank_span_eq_card hvA_on.linearIndependent, Fintype.card_fin]
    have hW_orth_dim : Module.finrank ℝ Wᗮ = k - A.card := by
      have hadd := Submodule.finrank_add_finrank_orthogonal W
      rw [hL, hW_dim] at hadd
      omega
    let b_orth : OrthonormalBasis (Fin (k - A.card)) ℝ Wᗮ :=
      (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth_dim)
    let w : Fin k → L := fun i ↦
      if hi : (i : ℕ) < A.card then vA ⟨i.1, hi⟩
      else (b_orth ⟨i.1 - A.card, by omega⟩ : L)
    have hw_on : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      intro i₁ i₂
      by_cases h1 : (i₁ : ℕ) < A.card <;> by_cases h2 : (i₂ : ℕ) < A.card
      · simp only [w, h1, h2, ↓reduceDIte]
        rw [orthonormal_iff_ite.mp hvA_on ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩]
        simp [Fin.ext_iff]
      · simp only [w, h1, h2, ↓reduceDIte]
        have hmem1 : vA ⟨i₁.1, h1⟩ ∈ W := Submodule.subset_span ⟨⟨i₁.1, h1⟩, rfl⟩
        have hmem2 : (b_orth ⟨i₂.1 - A.card, by omega⟩ : L) ∈ Wᗮ := (b_orth _).2
        have h0 : ⟪vA ⟨i₁.1, h1⟩, (b_orth ⟨i₂.1 - A.card, by omega⟩ : L)⟫_ℝ = 0 :=
          hmem2 _ hmem1
        have hne : i₁ ≠ i₂ := fun heq' ↦ h2 (heq' ▸ h1)
        simp [h0, hne]
      · simp only [w, h1, h2, ↓reduceDIte]
        have hmem1 : (b_orth ⟨i₁.1 - A.card, by omega⟩ : L) ∈ Wᗮ := (b_orth _).2
        have hmem2 : vA ⟨i₂.1, h2⟩ ∈ W := Submodule.subset_span ⟨⟨i₂.1, h2⟩, rfl⟩
        have h0 : ⟪(b_orth ⟨i₁.1 - A.card, by omega⟩ : L), vA ⟨i₂.1, h2⟩⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hmem1 _ hmem2
        have hne : i₁ ≠ i₂ := fun heq' ↦ h1 (heq'.symm ▸ h2)
        simp [h0, hne]
      · simp only [w, h1, h2, ↓reduceDIte]
        have horth := orthonormal_iff_ite.mp b_orth.orthonormal
          ⟨i₁.1 - A.card, by omega⟩ ⟨i₂.1 - A.card, by omega⟩
        have hcoe_inner :
            ⟪(b_orth ⟨i₁.1 - A.card, by omega⟩ : L),
                (b_orth ⟨i₂.1 - A.card, by omega⟩ : L)⟫_ℝ =
              ⟪b_orth ⟨i₁.1 - A.card, by omega⟩, b_orth ⟨i₂.1 - A.card, by omega⟩⟫_ℝ :=
          rfl
        rw [hcoe_inner, horth]
        simp only [Fin.ext_iff]
        split_ifs with hsub_eq hfull_eq
        · rfl
        · exfalso; apply hfull_eq; omega
        · exfalso; apply hsub_eq; omega
        · rfl
    have hw_top : ⊤ ≤ Submodule.span ℝ (Set.range w) :=
      (hw_on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hL])).ge
    let WL : OrthonormalBasis (Fin k) ℝ L := OrthonormalBasis.mk hw_on hw_top
    have hWL_apply (i : Fin k) : WL i = w i := by
      simp [WL]
    have hμ_sub_anti : Antitone (fun i : Fin k ↦ μ ⟨i.1, lt_trans i.2 hk_hi⟩) :=
      fun _ _ hij ↦ hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hij)
    have hWL_eig : ∀ i : Fin k,
        (T.restrict hinv) (WL i) = μ ⟨i.1, lt_trans i.2 hk_hi⟩ • WL i := by
      intro i
      rw [hWL_apply]
      by_cases hi : (i : ℕ) < A.card
      · simp only [w, hi, ↓reduceDIte]
        apply Subtype.ext
        change T (b ⟨i.1, by omega⟩) = μ ⟨i.1, lt_trans i.2 hk_hi⟩ • b ⟨i.1, by omega⟩
        rw [hT.apply_eigenvectorBasis hn ⟨i.1, by omega⟩]
        congr 2
      · simp only [w, hi, ↓reduceDIte]
        let y : L := (b_orth ⟨i.1 - A.card, by omega⟩ : L)
        have hy_mem : y ∈ Wᗮ := (b_orth _).2
        have hzero_A : ∑ r ∈ A, ⟪b r, (y : E)⟫_ℝ • b r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_lt : (r : ℕ) < A.card := (hA_mem_iff r).mp hr
          have hr_mem : vA ⟨r.1, hr_lt⟩ ∈ W := Submodule.subset_span ⟨⟨r.1, hr_lt⟩, rfl⟩
          have hr0 : ⟪b r, (y : E)⟫_ℝ = 0 := by
            have h1 : ⟪vA ⟨r.1, hr_lt⟩, y⟫_ℝ = 0 := hy_mem _ hr_mem
            simpa [vA, Submodule.coe_inner] using h1
          rw [hr0, zero_smul]
        have hTy_val : T (y : E) = c • (y : E) := by
          rw [hT_split (y : E) y.2]
          have hzero_A' : ∑ r ∈ A, (μ r * ⟪b r, (y : E)⟫_ℝ) • b r = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hr_lt : (r : ℕ) < A.card := (hA_mem_iff r).mp hr
            have hr_mem : vA ⟨r.1, hr_lt⟩ ∈ W := Submodule.subset_span ⟨⟨r.1, hr_lt⟩, rfl⟩
            have hr0 : ⟪b r, (y : E)⟫_ℝ = 0 := by
              have h1 : ⟪vA ⟨r.1, hr_lt⟩, y⟫_ℝ = 0 := hy_mem _ hr_mem
              simpa [vA, Submodule.coe_inner] using h1
            rw [hr0, mul_zero, zero_smul]
          rw [hzero_A', hzero_A, zero_add, sub_zero]
        have hμ_eq_c : μ ⟨i.1, lt_trans i.2 hk_hi⟩ = c := by
          have hnotA : (⟨i.1, lt_trans i.2 hk_hi⟩ : Fin n) ∉ A := by
            rw [hA_mem_iff]
            exact hi
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotA
          have hik0 : (⟨i.1, lt_trans i.2 hk_hi⟩ : Fin n) ≤ k0 :=
            Fin.mk_le_mk.mpr (show i.1 ≤ k - 1 by omega)
          exact le_antisymm hnotA (hT.eigenvalues_antitone hn hik0)
        apply Subtype.ext
        change T (y : E) = μ ⟨i.1, lt_trans i.2 hk_hi⟩ • (y : E)
        rw [hTy_val, hμ_eq_c]
    exact congrFun
      ((hT.restrict_invariant hinv).eigenvalues_eq_of_eigenbasis hL WL hμ_sub_anti hWL_eig) j
  · rintro ⟨hinv, heig⟩
    have hcomp_eq :
        L.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ L.subtype = T.restrict hinv := by
      ext1 ⟨x, hx⟩
      apply Subtype.ext
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
        LinearMap.restrict_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (hinv x hx)
    calc
      LinearMap.trace ℝ E (L.starProjection.toLinearMap ∘ₗ T)
          = LinearMap.trace ℝ E
              (L.starProjection.toLinearMap ∘ₗ T ∘ₗ L.starProjection.toLinearMap) :=
            (LinearMap.trace_starProjection_comp_starProjection T L).symm
      _ = LinearMap.trace ℝ L (L.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ L.subtype) :=
            (LinearMap.trace_orthogonalProjectionOnto_comp_subtype T L).symm
      _ = LinearMap.trace ℝ L (T.restrict hinv) := by rw [hcomp_eq]
      _ = ∑ j : Fin k, (hT.restrict_invariant hinv).eigenvalues hL j := by
            simpa only [RCLike.re_to_real] using
              (hT.restrict_invariant hinv).re_trace_eq_sum_eigenvalues hL
      _ = ∑ j : Fin k, μ ⟨j.1, lt_trans j.2 hk_hi⟩ :=
            Finset.sum_congr rfl fun j _ ↦ heig j
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), μ j := by
            refine Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.1, lt_trans j.2 hk_hi⟩ : Fin n))
              (fun j _ ↦ by simp) (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

end Helpers

/-! ### Invariant-Subspace Equality Characterizations and Attainment -/

section EqualityAndAttainment

/-- If `L` is invariant under `frameEnd u`, then the restriction of `frameEnd u` to `L` is
symmetric. -/
theorem isSymmetric_frameEnd_restrict {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hinv : ∀ x ∈ L, frameEnd u x ∈ L) :
    ((frameEnd u).restrict hinv).IsSymmetric :=
  (isSymmetric_frameEnd u).restrict_invariant hinv

/-- **Upper Ky Fan equality characterization**: for `1 ≤ k < n` and a `k`-dimensional subspace `L`,
`tr(Q M) = σ_k⁺` if and only if `L` is `frameEnd u`-invariant and the sorted eigenvalues of
`(frameEnd u)|_L` are `μ₀, …, μ_{k-1}` counted with multiplicity. -/
theorem subspaceProjTrace_eq_spectralSumUpper_iff {n k : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    subspaceProjTrace u L = spectralSumUpper u k ↔
      ∃ hinv : ∀ x ∈ L, frameEnd u x ∈ L, ∀ j : Fin k,
        (isSymmetric_frameEnd_restrict u hinv).eigenvalues hL j =
          frameEigenvalues u ⟨j.1, lt_trans j.2 hk_hi⟩ := by
  rw [subspaceProjTrace_def, spectralSumUpper_def]
  simp_rw [frameEigenvalues_def]
  exact trace_starProjection_comp_eq_sum_eigenvalues_iff
    (isSymmetric_frameEnd u) finrank_euclideanSpace_fin hL hk_lo hk_hi

/-- **Lower Ky Fan equality characterization**: for `1 ≤ k < n` and a `k`-dimensional subspace `L`,
`tr(Q M) = σ_k⁻` if and only if `L` is `frameEnd u`-invariant and the sorted eigenvalues of
`(frameEnd u)|_L` are `μ_{n-k}, …, μ_{n-1}` counted with multiplicity. -/
theorem subspaceProjTrace_eq_spectralSumLower_iff {n k : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = k) (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    subspaceProjTrace u L = spectralSumLower u k ↔
      ∃ hinv : ∀ x ∈ L, frameEnd u x ∈ L, ∀ j : Fin k,
        (isSymmetric_frameEnd_restrict u hinv).eigenvalues hL j =
          frameEigenvalues u ⟨n - k + j.1, by omega⟩ := by
  have hT := isSymmetric_frameEnd u
  have hneg_tr :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (L.starProjection.toLinearMap ∘ₗ (-frameEnd u)) =
        -subspaceProjTrace u L := by
    rw [subspaceProjTrace_def, LinearMap.comp_neg, LinearMap.map_neg]
  have hneg_sum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
          hT.neg.eigenvalues finrank_euclideanSpace_fin j =
        -spectralSumLower u k := by
    rw [spectralSumLower_def]
    simp_rw [hT.eigenvalues_neg finrank_euclideanSpace_fin]
    rw [Finset.sum_neg_distrib]
  have hneg_iff := trace_starProjection_comp_eq_sum_eigenvalues_iff
    hT.neg finrank_euclideanSpace_fin hL hk_lo hk_hi
  have hlhs :
      subspaceProjTrace u L = spectralSumLower u k ↔
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (L.starProjection.toLinearMap ∘ₗ (-frameEnd u)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
            hT.neg.eigenvalues finrank_euclideanSpace_fin j := by
    rw [hneg_tr, hneg_sum]
    exact neg_inj.symm
  rw [hlhs, hneg_iff]
  constructor
  · rintro ⟨hinv_neg, heig_neg⟩
    have hinv : ∀ x ∈ L, frameEnd u x ∈ L := fun x hx ↦ by
      have hneg_mem := hinv_neg x hx
      simpa only [LinearMap.neg_apply, neg_mem_iff] using hneg_mem
    refine ⟨hinv, fun j ↦ ?_⟩
    have hrest_neg : (-frameEnd u).restrict hinv_neg = -(frameEnd u).restrict hinv := by
      ext1 ⟨x, hx⟩
      rfl
    have heig_j := heig_neg j.rev
    rw [LinearMap.IsSymmetric.eigenvalues_congr hrest_neg
      (hT.neg.restrict_invariant hinv_neg) (hT.restrict_invariant hinv).neg,
      (hT.restrict_invariant hinv).eigenvalues_neg hL j.rev,
      LinearMap.IsSymmetric.eigenvaluesAsc_rev,
      hT.eigenvalues_neg finrank_euclideanSpace_fin,
      LinearMap.IsSymmetric.eigenvaluesAsc_def] at heig_j
    have hneg_eq := neg_inj.mp heig_j
    rw [hneg_eq, frameEigenvalues_def]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · rintro ⟨hinv, heig⟩
    have hinv_neg : ∀ x ∈ L, (-frameEnd u) x ∈ L := fun x hx ↦
      L.neg_mem (hinv x hx)
    refine ⟨hinv_neg, fun j ↦ ?_⟩
    have hrest_neg : (-frameEnd u).restrict hinv_neg = -(frameEnd u).restrict hinv := by
      ext1 ⟨x, hx⟩
      rfl
    rw [LinearMap.IsSymmetric.eigenvalues_congr hrest_neg
      (hT.neg.restrict_invariant hinv_neg) (hT.restrict_invariant hinv).neg,
      (hT.restrict_invariant hinv).eigenvalues_neg hL j,
      LinearMap.IsSymmetric.eigenvaluesAsc_def,
      hT.eigenvalues_neg finrank_euclideanSpace_fin,
      LinearMap.IsSymmetric.eigenvaluesAsc_def]
    have heig_rev := heig j.rev
    rw [frameEigenvalues_def] at heig_rev
    have heig_rev' :
        (hT.restrict_invariant hinv).eigenvalues hL j.rev =
          hT.eigenvalues finrank_euclideanSpace_fin ⟨n - k + j.rev.1, by omega⟩ :=
      heig_rev
    rw [heig_rev']
    congr 2
    ext
    simp only [Fin.val_rev]
    omega

private lemma exists_subspace_eigenbasis_trace {n k : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (σ : Fin k → Fin n) (hσ : Function.Injective σ) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧
        subspaceProjTrace u L = ∑ j : Fin k, frameEigenvalues u (σ j) := by
  let b := (isSymmetric_frameEnd u).eigenvectorBasis finrank_euclideanSpace_fin
  let v : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ b (σ j)
  have hv_on : Orthonormal ℝ v := b.orthonormal.comp σ hσ
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hL : Module.finrank ℝ L = k := by
    rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_fin]
  let v' : Fin k → L := fun j ↦ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hv'_on : Orthonormal ℝ v' :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [v', Submodule.coe_inner] using orthonormal_iff_ite.mp hv_on i j
  have hv'_top : ⊤ ≤ Submodule.span ℝ (Set.range v') :=
    (hv'_on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hL])).ge
  let bL : OrthonormalBasis (Fin k) ℝ L := OrthonormalBasis.mk hv'_on hv'_top
  have hbL_coe (j : Fin k) : (bL j : EuclideanSpace ℝ (Fin n)) = v j := by
    simp [bL, v']
  refine ⟨L, hL, ?_⟩
  calc
    subspaceProjTrace u L
        = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (L.starProjection.toLinearMap ∘ₗ frameEnd u ∘ₗ L.starProjection.toLinearMap) := by
          rw [subspaceProjTrace_def, LinearMap.trace_starProjection_comp_starProjection]
    _ = ∑ j : Fin k, ⟪frameEnd u (bL j), (bL j : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
          (isSymmetric_frameEnd u).trace_starProjection_comp_eq_sum_inner L bL
    _ = ∑ j : Fin k, frameEigenvalues u (σ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbL_coe j]
          dsimp [v]
          rw [(isSymmetric_frameEnd u).apply_eigenvectorBasis finrank_euclideanSpace_fin (σ j),
            RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
            b.orthonormal.1 (σ j), one_pow, mul_one, ← frameEigenvalues_def u]

/-- For every `u` and `k ≤ n`, there exists a `k`-dimensional subspace attaining the upper
Ky Fan bound `σ_k⁺`. -/
theorem exists_subspace_subspaceProjTrace_eq_spectralSumUpper {n k : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧ subspaceProjTrace u L = spectralSumUpper u k := by
  obtain ⟨L, hL, htr⟩ := exists_subspace_eigenbasis_trace u (Fin.castLE hk)
    (Fin.castLE_injective hk)
  refine ⟨L, hL, htr.trans ?_⟩
  rw [spectralSumUpper_def]
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ Fin.castLE hk j)
    (fun j _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- For every `u` and `k ≤ n`, there exists a `k`-dimensional subspace attaining the lower
Ky Fan bound `σ_k⁻`. -/
theorem exists_subspace_subspaceProjTrace_eq_spectralSumLower {n k : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧ subspaceProjTrace u L = spectralSumLower u k := by
  let σ : Fin k → Fin n := fun j ↦ (Fin.castLE hk j).rev
  have hσ : Function.Injective σ := Fin.rev_injective.comp (Fin.castLE_injective hk)
  obtain ⟨L, hL, htr⟩ := exists_subspace_eigenbasis_trace u σ hσ
  refine ⟨L, hL, htr.trans ?_⟩
  rw [spectralSumLower_def]
  refine Finset.sum_bij (fun (j : Fin k) _ ↦ Fin.castLE hk j)
    (fun j _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · rw [LinearMap.IsSymmetric.eigenvaluesAsc_def, frameEigenvalues_def]

/-- Attainment of the upper bound `σ_k⁺` in the `λ = 0` normalized projection sum. -/
theorem exists_subspace_gram_dist_origin_sq_eq_spectralSumUpper {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧
        ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
          spectralSumUpper u k := by
  obtain ⟨L, hL, htr⟩ := exists_subspace_subspaceProjTrace_eq_spectralSumUpper u hk
  refine ⟨L, hL, ?_⟩
  have hid := master_projection_identity hu.ne_zero L 0
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_zero, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_mul]
    at hid
  rw [hid, htr]

/-- Attainment of the lower bound `σ_k⁻` in the `λ = 0` normalized projection sum. -/
theorem exists_subspace_gram_dist_origin_sq_eq_spectralSumLower {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧
        ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
          spectralSumLower u k := by
  obtain ⟨L, hL, htr⟩ := exists_subspace_subspaceProjTrace_eq_spectralSumLower u hk
  refine ⟨L, hL, ?_⟩
  have hid := master_projection_identity hu.ne_zero L 0
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_zero, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_mul]
    at hid
  rw [hid, htr]

/-- Attainment of the lower bound `n - σ_k⁺` in the `λ = 1` normalized projection sum. -/
theorem exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumUpper {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧
        ∑ i, dist (u i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
          (n : ℝ) - spectralSumUpper u k := by
  obtain ⟨L, hL, htr⟩ := exists_subspace_subspaceProjTrace_eq_spectralSumUpper u hk
  refine ⟨L, hL, ?_⟩
  have hid := master_projection_identity hu.ne_zero L 1
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_one] at hid
  linarith

/-- Attainment of the upper bound `n - σ_k⁻` in the `λ = 1` normalized projection sum. -/
theorem exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumLower {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ L = k ∧
        ∑ i, dist (u i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 =
          (n : ℝ) - spectralSumLower u k := by
  obtain ⟨L, hL, htr⟩ := exists_subspace_subspaceProjTrace_eq_spectralSumLower u hk
  refine ⟨L, hL, ?_⟩
  have hid := master_projection_identity hu.ne_zero L 1
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_one] at hid
  linarith

end EqualityAndAttainment

end Papers.arxiv_2609_01226

end
