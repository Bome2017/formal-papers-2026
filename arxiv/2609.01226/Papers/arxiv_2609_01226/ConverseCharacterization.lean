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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_01226.GramSpectrum
public import Papers.arxiv_2609_01226.RightSimplexCases
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# Converse Characterization of Right Simplices and Schur–Horn Frame Realization

This module formalizes Section 5.1 ("Characterisation of right simplices") and develops the
traceless symmetric operator and Schur–Horn unit-frame realization infrastructure for Sections 5.2
and 5.3 of Quang Hung Tran, *A Projection Identity for Simplices: Sharp Inequalities, Converse
Results, and Affine Projections* (`arXiv:2609.01226v1`).

## Main declarations

* `Papers.«arxiv-2609.01226».pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum`,
  `Papers.«arxiv-2609.01226».pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum`,
  `Papers.«arxiv-2609.01226».tfae_isRightEdgeSystem_converse`,
  `Papers.«arxiv-2609.01226».linearIndependent_of_forall_subspace_normalizedProjDistSqSum`,
  `Papers.«arxiv-2609.01226».linearIndependent_of_forall_line_dist_origin_sq_sum`: three-way
  converse equivalence characterizing mutual orthogonality of `n` nonzero vectors in `ℝ^n` via
  constancy of the `k`-dimensional normalized projection distance sum (for fixed `1 ≤ k < n` and
  `λ ≠ 1 / 2`) or the `k = 1`, `λ = 0` line sum, together with automatic linear independence.
* `Papers.«arxiv-2609.01226».symEndSubmodule`,
  `Papers.«arxiv-2609.01226».tracelessSymEndSubmodule`,
  `Papers.«arxiv-2609.01226».finrank_symEndSubmodule`,
  `Papers.«arxiv-2609.01226».finrank_tracelessSymEndSubmodule`,
  `Papers.«arxiv-2609.01226».trace_comp_self_eq_zero_iff_of_isSymmetric`: symmetric and
  trace-zero symmetric endomorphisms on `ℝ^n`, their exact dimensions `n * (n + 1) / 2` and
  `n * (n + 1) / 2 - 1`, and nondegeneracy of the trace pairing `tr(T ∘ₗ T)`.
* `Papers.«arxiv-2609.01226».exists_unit_frame_of_posDef_trace_eq`,
  `Papers.«arxiv-2609.01226».exists_unit_frame_id_add_smul`: Schur–Horn realization of any
  positive definite symmetric endomorphism of trace `n` as the frame operator of `n` linearly
  independent unit vectors in `ℝ^n`.

## Source correspondence

`projection_identity_simplices.tex` (Section 5,
`\label{sec:converse}`, `arXiv:2609.01226v1`):
* Section 5.1 (`\label{thm:converse}`, lines 465–496) →
  `pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum`,
  `pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum`, `tfae_isRightEdgeSystem_converse`,
  `linearIndependent_of_forall_subspace_normalizedProjDistSqSum`,
  `linearIndependent_of_forall_line_dist_origin_sq_sum`.
* Section 5.2–5.3 symmetric-operator and Schur–Horn machinery (lines 520–531, 639–645) →
  `symEndSubmodule`, `tracelessSymEndSubmodule`, `finrank_symEndSubmodule`,
  `finrank_tracelessSymEndSubmodule`, `trace_comp_self_eq_zero_iff_of_isSymmetric`,
  `exists_unit_frame_of_posDef_trace_eq`, `exists_unit_frame_id_add_smul`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Helper Lemmas for Converse Equivalences -/

section Helpers

/-- If every `k`-element subset of `Fin n` has the same `f`-sum (`1 ≤ k < n`), then `f` is
constant on `Fin n`. -/
theorem forall_eq_of_card_sum_eq {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) {f : Fin n → ℝ}
    {c : ℝ} (hsum : ∀ S : Finset (Fin n), S.card = k → ∑ j ∈ S, f j = c) (i j : Fin n) :
    f i = f j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · let T : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hT_card : T.card = n - 2 := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      omega
    have hle : k - 1 ≤ T.card := by omega
    obtain ⟨S₀, hS₀T, hS₀_card⟩ := Finset.exists_subset_card_eq hle
    have hi_not : i ∉ S₀ := fun hiS ↦ by
      have hiT := hS₀T hiS
      dsimp [T] at hiT
      rw [Finset.mem_erase, Finset.mem_erase] at hiT
      exact hiT.2.1 rfl
    have hj_not : j ∉ S₀ := fun hjS ↦ by
      have hjT := hS₀T hjS
      dsimp [T] at hjT
      rw [Finset.mem_erase] at hjT
      exact hjT.1 rfl
    have hSi : ∑ r ∈ insert i S₀, f r = c :=
      hsum (insert i S₀) (by rw [Finset.card_insert_of_notMem hi_not, hS₀_card]; omega)
    have hSj : ∑ r ∈ insert j S₀, f r = c :=
      hsum (insert j S₀) (by rw [Finset.card_insert_of_notMem hj_not, hS₀_card]; omega)
    rw [Finset.sum_insert hi_not] at hSi
    rw [Finset.sum_insert hj_not] at hSj
    linarith

/-- For a symmetric operator `T` and a unit vector `w`, `tr(P_{ℝ w} ∘ₗ T) = ⟪w, T w⟫_ℝ`. -/
theorem trace_span_singleton_comp {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        ((ℝ ∙ w).starProjection.toLinearMap ∘ₗ T) =
      ⟪w, T w⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm (i : Fin n) :
      ⟪b i, ((ℝ ∙ w).starProjection.toLinearMap ∘ₗ T) (b i)⟫_ℝ =
        ⟪T w, b i⟫_ℝ * ⟪b i, w⟫_ℝ := by
    change ⟪b i, (ℝ ∙ w).starProjection (T (b i))⟫_ℝ = ⟪T w, b i⟫_ℝ * ⟪b i, w⟫_ℝ
    rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, hw, one_pow, div_one,
      real_inner_smul_right, hT w (b i)]
  simp_rw [hterm]
  rw [b.sum_inner_mul_inner (T w) w]
  exact (real_inner_comm (T w) w).symm

/-- A symmetric endomorphism whose quadratic form vanishes everywhere is zero. -/
theorem eq_zero_of_isSymmetric_inner_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hquad : ∀ x : E, ⟪x, T x⟫_ℝ = 0) : T = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  refine ext_inner_left ℝ fun y ↦ ?_
  have hxy := hquad (x + y)
  have hx := hquad x
  have hy := hquad y
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hx, hy] at hxy
  have hsym : ⟪x, T y⟫_ℝ = ⟪y, T x⟫_ℝ := by
    rw [← hT x y, real_inner_comm]
  rw [inner_zero_right]
  linarith

/-- For a symmetric operator `T : ℝ^n →ₗ ℝ^n` and an orthonormal eigenbasis `b`, the trace of
`P_L ∘ₗ T` on the span `L` of `{b i | i ∈ S}` equals `∑ i ∈ S, μ i`. -/
theorem trace_starProjection_span_eigenbasis_subset {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric)
    (S : Finset (Fin n)) :
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : S ↦ b j.1)
    Module.finrank ℝ L = S.card ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L.starProjection.toLinearMap ∘ₗ T) =
        ∑ j ∈ S, hT.eigenvalues finrank_euclideanSpace_fin j := by
  intro b L
  let v : S → EuclideanSpace ℝ (Fin n) := fun j ↦ b j.1
  have hv_on : Orthonormal ℝ v := b.orthonormal.comp Subtype.val Subtype.val_injective
  have hL : Module.finrank ℝ L = S.card := by
    rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_coe]
  let v' : S → L := fun j ↦ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hv'_on : Orthonormal ℝ v' :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [v', Submodule.coe_inner] using orthonormal_iff_ite.mp hv_on i j
  have hv'_top : ⊤ ≤ Submodule.span ℝ (Set.range v') :=
    (hv'_on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hL])).ge
  let bL : OrthonormalBasis S ℝ L := OrthonormalBasis.mk hv'_on hv'_top
  have hbL_coe (j : S) : (bL j : EuclideanSpace ℝ (Fin n)) = v j := by
    simp [bL, v']
  refine ⟨hL, ?_⟩
  calc
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L.starProjection.toLinearMap ∘ₗ T)
        = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (L.starProjection.toLinearMap ∘ₗ T ∘ₗ L.starProjection.toLinearMap) :=
          (LinearMap.trace_starProjection_comp_starProjection T L).symm
    _ = ∑ j : S, ⟪T (bL j), (bL j : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
          hT.trace_starProjection_comp_eq_sum_inner L bL
    _ = ∑ j : S, hT.eigenvalues finrank_euclideanSpace_fin j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hbL_coe j]
          dsimp [v]
          rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j.1, RCLike.ofReal_real_eq_id,
            id_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 j.1,
            one_pow, mul_one]
    _ = ∑ j ∈ S, hT.eigenvalues finrank_euclideanSpace_fin j := by
          exact Finset.sum_coe_sort S (hT.eigenvalues finrank_euclideanSpace_fin)

end Helpers

/-! ### Converse Characterization of Right Simplices -/

section ConverseTheorem

private lemma pairwise_inner_eq_zero_iff_forall_subspace_trace {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    (Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ↔
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = k → subspaceProjTrace u L = (k : ℝ) := by
  constructor
  · intro horth L hL
    have hr : IsRightEdgeSystem u := ⟨hu, horth⟩
    rw [subspaceProjTrace_of_isRightEdgeSystem hr L, hL]
  · intro hall
    have heig_const : ∀ i j : Fin n, frameEigenvalues u i = frameEigenvalues u j := by
      refine forall_eq_of_card_sum_eq hk_lo hk_hi (c := (k : ℝ)) fun S hS ↦ ?_
      have hsp := trace_starProjection_span_eigenbasis_subset (isSymmetric_frameEnd u) S
      rw [hS] at hsp
      have htr := hall _ hsp.1
      rw [subspaceProjTrace_def] at htr
      have hsp2 := hsp.2
      simp_rw [frameEigenvalues_def]
      linarith
    let j₀ : Fin n := ⟨0, by omega⟩
    have heig_one : ∀ j : Fin n, frameEigenvalues u j = 1 := by
      have hsum := sum_frameEigenvalues hu
      have hconst_sum : ∑ j : Fin n, frameEigenvalues u j = (n : ℝ) * frameEigenvalues u j₀ := by
        calc
          ∑ j : Fin n, frameEigenvalues u j
              = ∑ _j : Fin n, frameEigenvalues u j₀ :=
                Finset.sum_congr rfl fun j _ ↦ heig_const j j₀
          _ = (n : ℝ) * frameEigenvalues u j₀ := by simp
      rw [hconst_sum] at hsum
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have hn : 1 ≤ n := by omega
        exact_mod_cast hn
      have hj₀ : frameEigenvalues u j₀ = 1 := by nlinarith
      intro j
      rw [heig_const j j₀, hj₀]
    have hid : frameEnd u = LinearMap.id := by
      let b := (isSymmetric_frameEnd u).eigenvectorBasis finrank_euclideanSpace_fin
      apply b.toBasis.ext
      intro j
      rw [OrthonormalBasis.coe_toBasis,
        (isSymmetric_frameEnd u).apply_eigenvectorBasis finrank_euclideanSpace_fin j,
        ← frameEigenvalues_def u, heig_one j, RCLike.ofReal_real_eq_id, id_eq, one_smul,
        LinearMap.id_apply]
    exact ((frameEnd_eq_id_iff hu).mp hid).pairwise_inner_eq_zero

private lemma pairwise_inner_eq_zero_iff_forall_line_trace {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    (Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ↔
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        Module.finrank ℝ L = 1 → subspaceProjTrace u L = 1 := by
  constructor
  · intro horth L hL
    have hr : IsRightEdgeSystem u := ⟨hu, horth⟩
    rw [subspaceProjTrace_of_isRightEdgeSystem hr L, hL, Nat.cast_one]
  · intro hall
    let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := frameEnd u - LinearMap.id
    have hX_symm : X.IsSymmetric := (isSymmetric_frameEnd u).sub LinearMap.IsSymmetric.id
    have hX_quad : ∀ x : EuclideanSpace ℝ (Fin n), ⟪x, X x⟫_ℝ = 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · let w : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
        have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hx
        have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; norm_num)
        have hL : Module.finrank ℝ (ℝ ∙ w) = 1 := finrank_span_singleton hw_ne
        have htr := hall (ℝ ∙ w) hL
        rw [subspaceProjTrace_def, trace_span_singleton_comp (isSymmetric_frameEnd u) hw_norm]
          at htr
        have hXw : ⟪w, X w⟫_ℝ = 0 := by
          change ⟪w, frameEnd u w - LinearMap.id w⟫_ℝ = 0
          rw [LinearMap.id_apply, inner_sub_right, htr,
            real_inner_self_eq_norm_sq, hw_norm, one_pow, sub_self]
        have hx_eq : x = ‖x‖ • w := by
          dsimp [w]
          rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
        conv_lhs => rw [hx_eq]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, hXw, mul_zero, mul_zero]
    have hX0 : X = 0 := eq_zero_of_isSymmetric_inner_self_eq_zero hX_symm hX_quad
    have hid : frameEnd u = LinearMap.id := sub_eq_zero.mp hX0
    exact ((frameEnd_eq_id_iff hu).mp hid).pairwise_inner_eq_zero

/-- **Converse characterization via general `k`-dimensional subspaces**: for `n` nonzero vectors
`u_0, ..., u_{n-1}` in `ℝ^n`, fixed `1 ≤ k < n`, and fixed `λ ≠ 1 / 2`, the vectors are mutually
orthogonal if and only if the normalized squared projection distance sum equals `n λ^2 - 2 k λ + k`
for every `k`-dimensional subspace `L`. -/
theorem pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {lam : ℝ} (hlam : lam ≠ 1 / 2) :
    (Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ↔
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k →
        normalizedProjDistSqSum u L lam = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ) := by
  have h12 : 1 - 2 * lam ≠ 0 := fun h ↦ hlam (by linarith)
  rw [pairwise_inner_eq_zero_iff_forall_subspace_trace hu hk_lo hk_hi]
  refine forall₂_congr fun L _ ↦ ?_
  rw [master_projection_identity hu L lam]
  constructor
  · intro htr
    rw [htr]
    ring
  · intro heq
    have hmul : (1 - 2 * lam) * subspaceProjTrace u L = (1 - 2 * lam) * (k : ℝ) := by linarith
    exact mul_left_cancel₀ h12 hmul

/-- **Converse characterization via lines (`k = 1`, `λ = 0`)**: for `n` nonzero vectors
`u_0, ..., u_{n-1}` in `ℝ^n`, the vectors are mutually orthogonal if and only if
`∑ i, dist 0 (Q u_i)^2 / dist 0 (u_i)^2 = 1` for every `1`-dimensional subspace `L`. -/
theorem pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    (Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ↔
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = 1 →
        ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 = 1 := by
  rw [pairwise_inner_eq_zero_iff_forall_line_trace hu]
  refine forall₂_congr fun L _ ↦ ?_
  have hid := master_projection_identity hu L 0
  rw [normalizedProjDistSqSum_def] at hid
  simp only [scaledEdgePt_zero, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_mul]
    at hid
  rw [hid]

/-- **Three-way converse characterization of right simplices**: for `n` nonzero vectors
`u_0, ..., u_{n-1}` in `ℝ^n`, fixed `1 ≤ k < n`, and fixed `λ ≠ 1 / 2`, the conditions (i) mutual
orthogonality, (ii) constant normalized squared distance sum `n λ^2 - 2 k λ + k` on all
`k`-dimensional subspaces, and (iii) `∑ i, dist 0 (Q u_i)^2 / dist 0 (u_i)^2 = 1` on all lines
through the origin are mutually equivalent. -/
theorem tfae_isRightEdgeSystem_converse {n k : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) (hk_lo : 1 ≤ k) (hk_hi : k < n) {lam : ℝ} (hlam : lam ≠ 1 / 2) :
    [ Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0,
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k →
        normalizedProjDistSqSum u L lam = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ),
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = 1 →
        ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 = 1 ].TFAE := by
  have h12 := pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum hu hk_lo hk_hi hlam
  have h13 := pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum hu
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Nonzero vectors whose normalized projection distance sum is `n λ^2 - 2 k λ + k` on every
`k`-dimensional subspace (`1 ≤ k < n`, `λ ≠ 1 / 2`) are automatically linearly independent. -/
theorem linearIndependent_of_forall_subspace_normalizedProjDistSqSum {n k : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) (hk_lo : 1 ≤ k) (hk_hi : k < n)
    {lam : ℝ} (hlam : lam ≠ 1 / 2)
    (hconst : ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k →
      normalizedProjDistSqSum u L lam = (n : ℝ) * lam ^ 2 - 2 * (k : ℝ) * lam + (k : ℝ)) :
    LinearIndependent ℝ u :=
  IsRightEdgeSystem.linearIndependent
    ⟨hu, (pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum
      hu hk_lo hk_hi hlam).mpr hconst⟩

/-- Nonzero vectors satisfying `∑ i, dist 0 (Q u_i)^2 / dist 0 (u_i)^2 = 1` on every line
through the origin are automatically linearly independent. -/
theorem linearIndependent_of_forall_line_dist_origin_sq_sum {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0)
    (hconst : ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = 1 →
      ∑ i, dist 0 (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 = 1) :
    LinearIndependent ℝ u :=
  IsRightEdgeSystem.linearIndependent
    ⟨hu, (pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum hu).mpr hconst⟩

end ConverseTheorem

/-! ### Symmetric and Trace-Zero Symmetric Endomorphism Spaces -/

section SymmetricEndomorphisms

/-- The real vector subspace of symmetric endomorphisms on `ℝ^n`. -/
def symEndSubmodule (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) where
  carrier := {T | T.IsSymmetric}
  zero_mem' := LinearMap.IsSymmetric.zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul (conj_trivial c)

@[simp]
theorem mem_symEndSubmodule {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} :
    T ∈ symEndSubmodule n ↔ T.IsSymmetric :=
  Iff.rfl

/-- The real vector subspace `Sym_0(n)` of trace-zero symmetric endomorphisms on `ℝ^n`. -/
noncomputable def tracelessSymEndSubmodule (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) where
  carrier := {T | T.IsSymmetric ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) T = 0}
  zero_mem' := ⟨LinearMap.IsSymmetric.zero, map_zero _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨ha.1.smul (conj_trivial c), by simp [ha.2]⟩

@[simp]
theorem mem_tracelessSymEndSubmodule {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} :
    T ∈ tracelessSymEndSubmodule n ↔
      T.IsSymmetric ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) T = 0 :=
  Iff.rfl

/-- The orthogonal projection `Q_L` minus `(k / n) I` lies in `tracelessSymEndSubmodule n` whenever
`Module.finrank ℝ L = k` and `n ≠ 0`. -/
theorem starProjection_sub_smul_id_mem_tracelessSymEnd {n k : ℕ} (hn : n ≠ 0)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = k) :
    L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id ∈
      tracelessSymEndSubmodule n := by
  refine ⟨L.starProjection_isSymmetric.sub (LinearMap.IsSymmetric.id.smul (conj_trivial _)), ?_⟩
  have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) LinearMap.id = (n : ℝ) := by
    simp
  have htr_L : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L.starProjection.toLinearMap =
      (k : ℝ) := by
    have htr_id_proj := subspaceProjTrace_of_isRightEdgeSystem
      (u := EuclideanSpace.basisFun (Fin n) ℝ)
      ⟨fun i hi ↦ by
          have h1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
          simp [hi] at h1,
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2⟩ L
    have hfe : frameEnd (EuclideanSpace.basisFun (Fin n) ℝ) = LinearMap.id :=
      (frameEnd_eq_id_iff fun i hi ↦ by
        have h1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
        simp [hi] at h1).mpr
        ⟨fun i hi ↦ by
            have h1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
            simp [hi] at h1,
          (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2⟩
    rw [subspaceProjTrace_def, hfe, LinearMap.comp_id, hL] at htr_id_proj
    exact htr_id_proj
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [map_sub, map_smul, smul_eq_mul, htr_L, htr_id, div_mul_cancel₀ _ hn_cast, sub_self]

/-- Symmetric endomorphisms on `ℝ^n` have dimension `n * (n + 1) / 2`. -/
theorem finrank_symEndSubmodule (n : ℕ) :
    Module.finrank ℝ (symEndSubmodule n) = n * (n + 1) / 2 := by
  let symMat : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := {M | M.IsSymm}
      zero_mem' := Matrix.isSymm_zero
      add_mem' := fun ha hb ↦ ha.add hb
      smul_mem' := fun c _ ha ↦ ha.smul c }
  have hsymm_iff (M : Matrix (Fin n) (Fin n) ℝ) :
      M.toEuclideanLin.IsSymmetric ↔ M.IsSymm := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    rfl
  let e1 : symEndSubmodule n ≃ₗ[ℝ] symMat :=
    { toFun := fun T ↦ ⟨Matrix.toEuclideanLin.symm T.1, by
        have hT : T.1.IsSymmetric := T.2
        change (Matrix.toEuclideanLin.symm T.1).IsSymm
        rw [← hsymm_iff, Matrix.toEuclideanLin.apply_symm_apply]
        exact hT⟩
      invFun := fun M ↦ ⟨M.1.toEuclideanLin, (hsymm_iff M.1).mpr M.2⟩
      left_inv := fun T ↦ Subtype.ext (Matrix.toEuclideanLin.apply_symm_apply T.1)
      right_inv := fun M ↦ Subtype.ext (Matrix.toEuclideanLin.symm_apply_apply M.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let e2 : symMat ≃ₗ[ℝ] (Sym2 (Fin n) → ℝ) :=
    { toFun := fun M s ↦
        Sym2.lift ⟨fun i j ↦ M.1 i j, fun i j ↦ M.2.apply j i⟩ s
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ f s(i, j),
        Matrix.IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
      left_inv := fun M ↦ Subtype.ext <| by
        ext i j
        simp
      right_inv := fun f ↦ by
        ext s
        induction s using Sym2.ind with
        | _ i j => simp
      map_add' := fun A B ↦ by
        ext s
        induction s using Sym2.ind with
        | _ i j => simp
      map_smul' := fun c A ↦ by
        ext s
        induction s using Sym2.ind with
        | _ i j => simp }
  rw [(e1.trans e2).finrank_eq, Module.finrank_pi_fintype ℝ, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Trace-zero symmetric endomorphisms on `ℝ^n` have dimension `n * (n + 1) / 2 - 1`. -/
theorem finrank_tracelessSymEndSubmodule (n : ℕ) :
    Module.finrank ℝ (tracelessSymEndSubmodule n) = n * (n + 1) / 2 - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hle : tracelessSymEndSubmodule 0 ≤ symEndSubmodule 0 := fun _ h ↦ h.1
    have h0 := Submodule.finrank_mono hle
    rw [finrank_symEndSubmodule 0] at h0
    omega
  · let trMap : symEndSubmodule n →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))).comp (symEndSubmodule n).subtype
    let eKer : tracelessSymEndSubmodule n ≃ₗ[ℝ] LinearMap.ker trMap :=
      { toFun := fun T ↦ ⟨⟨T.1, T.2.1⟩, T.2.2⟩
        invFun := fun T ↦ ⟨T.1.1, T.1.2, T.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsurj : Function.Surjective trMap := by
      intro c
      have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      refine ⟨(c / (n : ℝ)) • ⟨LinearMap.id, LinearMap.IsSymmetric.id⟩, ?_⟩
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((c / (n : ℝ)) • LinearMap.id) = c
      rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul,
        div_mul_cancel₀ _ hn_cast]
    have hrange : LinearMap.range trMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hdim := LinearMap.finrank_range_add_finrank_ker trMap
    rw [hrange, finrank_top, Module.finrank_self, finrank_symEndSubmodule n,
      ← eKer.finrank_eq] at hdim
    omega

/-- Nondegeneracy of the trace pairing on symmetric endomorphisms: for symmetric `T`,
`tr(T ∘ₗ T) = 0` if and only if `T = 0`. -/
theorem trace_comp_self_eq_zero_iff_of_isSymmetric {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (T ∘ₗ T) = 0 ↔ T = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hhs :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (T ∘ₗ T) = ∑ i : Fin n, ‖T (b i)‖ ^ 2 := by
    have htr := T.trace_adjoint_comp_self_eq_sum_norm_apply_sq b
    rw [hT.adjoint_eq, RCLike.ofReal_real_eq_id, id_eq] at htr
    exact htr
  rw [hhs]
  constructor
  · intro hsum
    have hi : ∀ i : Fin n, T (b i) = 0 := fun i ↦ by
      have hsq : ‖T (b i)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    apply b.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, hi i, LinearMap.zero_apply]
  · rintro rfl
    simp

end SymmetricEndomorphisms

/-! ### Schur–Horn Realization of Positive Definite Unit Frames -/

section SchurHornRealization

private lemma le_prefixSum_of_antitone_sum_eq {n : ℕ} {μ : Fin n → ℝ} (hμ : Antitone μ)
    (htr : ∑ i : Fin n, μ i = (n : ℝ)) (k : ℕ) :
    TauCeti.prefixSum k (fun _ : Fin n ↦ (1 : ℝ)) ≤ TauCeti.prefixSum k μ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  by_cases hkn : n ≤ k
  · rw [TauCeti.prefixSum_of_le hkn, TauCeti.prefixSum_of_le hkn, htr]
    simp
  have hk_lo : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hk_hi : k < n := lt_of_not_ge hkn
  let Slt : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  let Sge : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ))
  let k0 : Fin n := ⟨k - 1, by omega⟩
  let k1 : Fin n := ⟨k, hk_hi⟩
  have hdisj : Disjoint Slt Sge := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Slt, Sge, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Slt ∪ Sge = Finset.univ := by
    ext i
    simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (i : ℕ) k
  have hSlt_eq : Slt = Finset.univ.map ⟨Fin.castLE hk_hi.le, Fin.castLE_injective hk_hi.le⟩ := by
    ext i
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  have hcard_lt : (Slt.card : ℝ) = (k : ℝ) := by
    rw [hSlt_eq, Finset.card_map, Finset.card_fin]
  have hcard_tot : Slt.card + Sge.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hcard_ge : (Sge.card : ℝ) = (n : ℝ) - (k : ℝ) := by
    have : ((k + Sge.card : ℕ) : ℝ) = (n : ℝ) := by
      rw [← show Slt.card = k by rw [hSlt_eq, Finset.card_map, Finset.card_fin]]
      exact_mod_cast hcard_tot
    rw [Nat.cast_add] at this
    linarith
  have hpref : TauCeti.prefixSum k μ = ∑ i ∈ Slt, μ i := TauCeti.prefixSum_def k μ
  have hones : TauCeti.prefixSum k (fun _ : Fin n ↦ (1 : ℝ)) = (k : ℝ) := by
    rw [TauCeti.prefixSum_def, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_lt]
  have hsum_split : ∑ i ∈ Slt, μ i + ∑ i ∈ Sge, μ i = (n : ℝ) := by
    rw [← Finset.sum_union hdisj, hunion, htr]
  have hlt_bound : (k : ℝ) * μ k0 ≤ ∑ i ∈ Slt, μ i := by
    rw [← hcard_lt, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hμ (Fin.mk_le_mk.mpr (show i.1 ≤ k - 1 by omega))
  have hge_bound : (n : ℝ) - ∑ i ∈ Slt, μ i ≤ ((n : ℝ) - (k : ℝ)) * μ k1 := by
    have hsum_ge : ∑ i ∈ Sge, μ i = (n : ℝ) - ∑ i ∈ Slt, μ i := by linarith
    rw [← hsum_ge, ← hcard_ge, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Sge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hμ (Fin.mk_le_mk.mpr (show k ≤ i.1 by omega))
  have hk1_le_k0 : μ k1 ≤ μ k0 := hμ (Fin.mk_le_mk.mpr (show k - 1 ≤ k by omega))
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnk_nonneg : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have hle : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_hi.le
    linarith
  have hmul1 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) * μ k0 ≤ ((n : ℝ) - (k : ℝ)) * ∑ i ∈ Slt, μ i := by
    have h := mul_le_mul_of_nonneg_left hlt_bound hnk_nonneg
    linarith
  have hmul2 : (k : ℝ) * ((n : ℝ) - ∑ i ∈ Slt, μ i) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) * μ k1 := by
    have h := mul_le_mul_of_nonneg_left hge_bound hk_nonneg
    linarith
  have hmul3 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) * μ k1 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) * μ k0 :=
    mul_le_mul_of_nonneg_left hk1_le_k0 (mul_nonneg hk_nonneg hnk_nonneg)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1
  have hn_le : (n : ℝ) * (k : ℝ) ≤ (n : ℝ) * ∑ i ∈ Slt, μ i := by linarith
  rw [hones, hpref]
  exact le_of_mul_le_mul_left hn_le hn_pos

/-- **Schur–Horn unit-frame realization**: every positive definite symmetric endomorphism `T` on
`ℝ^n` of trace `n` is the frame operator `frameEnd u` of a linearly independent family of `n` unit
vectors `u_0, ..., u_{n-1} ∈ ℝ^n`. -/
theorem exists_unit_frame_of_posDef_trace_eq {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hT : T.IsSymmetric)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, T x⟫_ℝ)
    (htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) T = (n : ℝ)) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧ frameEnd u = T := by
  let d : Fin n → ℝ := fun _ ↦ 1
  let μ : Fin n → ℝ := hT.eigenvalues finrank_euclideanSpace_fin
  have hsort : d ∘ Tuple.sortDesc d = d := by
    ext i
    rfl
  have hsum_eig : ∑ i : Fin n, μ i = (n : ℝ) := by
    have hre := hT.re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin
    rw [RCLike.re_to_real, htr] at hre
    exact hre.symm
  have hpref : ∀ k : ℕ, TauCeti.prefixSum k (d ∘ Tuple.sortDesc d) ≤ TauCeti.prefixSum k μ := by
    intro k
    rw [hsort]
    exact le_prefixSum_of_antitone_sum_eq (hT.eigenvalues_antitone finrank_euclideanSpace_fin)
      hsum_eig k
  have hsum_d : ∑ i : Fin n, d i = ∑ i : Fin n, μ i := by
    rw [hsum_eig]
    simp [d]
  obtain ⟨w, hw⟩ :=
    (hT.exists_orthonormalBasis_re_inner_apply_self_eq_iff finrank_euclideanSpace_fin).mpr
      ⟨fun k ↦ hpref k, hsum_d⟩
  have hTpos : T.IsPositive := ⟨hT, fun x ↦ by
    rw [RCLike.re_to_real, real_inner_comm]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le⟩
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hx0
    have h0 := hpos x hx0
    rw [hx, inner_zero_right] at h0
    exact lt_irrefl 0 h0
  have hker_sqrt : LinearMap.ker hTpos.sqrt = ⊥ := by
    rw [hTpos.ker_sqrt, hkerT]
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ hTpos.sqrt (w i)
  have hu_norm (i : Fin n) : ‖u i‖ = 1 := by
    have hsq : ‖u i‖ ^ 2 = 1 := by
      dsimp [u]
      rw [hTpos.norm_sqrt_apply_sq (w i)]
      exact hw i
    nlinarith [norm_nonneg (u i)]
  have hu_li : LinearIndependent ℝ u :=
    w.toBasis.linearIndependent.map' hTpos.sqrt hker_sqrt
  have hu_unit (i : Fin n) : unitEdge u i = u i := by
    rw [unitEdge_def, hu_norm i, inv_one, one_smul]
  have hframe : frameEnd u = T := by
    ext1 x
    rw [frameEnd_apply]
    simp_rw [hu_unit]
    have hstep : ∑ i : Fin n, ⟪hTpos.sqrt (w i), x⟫_ℝ • hTpos.sqrt (w i) =
        hTpos.sqrt (∑ i : Fin n, ⟪w i, hTpos.sqrt x⟫_ℝ • w i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hTpos.sqrt_isSymmetric (w i) x]
    have hrepr : ∑ i : Fin n, ⟪w i, hTpos.sqrt x⟫_ℝ • w i = hTpos.sqrt x := by
      simpa only [OrthonormalBasis.repr_apply_apply] using w.sum_repr' (hTpos.sqrt x)
    rw [hstep, hrepr, ← LinearMap.comp_apply, hTpos.sqrt_sq]
  exact ⟨u, hu_norm, hu_li, hframe⟩

/-- Any trace-zero symmetric endomorphism `X` on `ℝ^n` admits `t > 0` such that
`LinearMap.id + t • X` is positive definite of trace `n` and hence realized by a linearly
independent family of `n` unit vectors. -/
theorem exists_unit_frame_id_add_smul {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} (hX : X.IsSymmetric)
    (hXtr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0) :
    ∃ (t : ℝ) (u : Fin n → EuclideanSpace ℝ (Fin n)),
      0 < t ∧ (∀ i, ‖u i‖ = 1) ∧ LinearIndependent ℝ u ∧
        frameEnd u = LinearMap.id + t • X := by
  let t : ℝ := (2 * ‖X.toContinuousLinearMap‖ + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.id + t • X
  have hT : T.IsSymmetric := LinearMap.IsSymmetric.id.add (hX.smul (conj_trivial t))
  have hT_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, T x⟫_ℝ := by
    intro x hx
    have hx_norm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    have hbound : |⟪x, X x⟫_ℝ| ≤ ‖X.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
      calc
        |⟪x, X x⟫_ℝ| ≤ ‖x‖ * ‖X x‖ := abs_real_inner_le_norm x (X x)
        _ ≤ ‖x‖ * (‖X.toContinuousLinearMap‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (X.toContinuousLinearMap.le_opNorm x) (norm_nonneg x)
        _ = ‖X.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring
    have hneg_ge : -(t * ‖X.toContinuousLinearMap‖) * ‖x‖ ^ 2 ≤ t * ⟪x, X x⟫_ℝ := by
      have h1 := (abs_le.mp hbound).1
      nlinarith
    have hhalf : t * ‖X.toContinuousLinearMap‖ ≤ 1 / 2 := by
      dsimp [t]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [norm_nonneg X.toContinuousLinearMap]
    have hinner_T : ⟪x, T x⟫_ℝ = ‖x‖ ^ 2 + t * ⟪x, X x⟫_ℝ := by
      change ⟪x, LinearMap.id x + (t • X) x⟫_ℝ = ‖x‖ ^ 2 + t * ⟪x, X x⟫_ℝ
      rw [LinearMap.id_apply, LinearMap.smul_apply, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right]
    nlinarith
  have hT_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) T = (n : ℝ) := by
    dsimp [T]
    rw [map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, hXtr, smul_zero,
      add_zero]
  obtain ⟨u, hu_norm, hu_li, hframe⟩ := exists_unit_frame_of_posDef_trace_eq hT hT_pos hT_tr
  exact ⟨t, u, ht_pos, hu_norm, hu_li, hframe⟩

end SchurHornRealization

end Papers.arxiv_2609_01226

end
