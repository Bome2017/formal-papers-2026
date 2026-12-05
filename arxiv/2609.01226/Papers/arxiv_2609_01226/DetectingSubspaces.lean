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

public import Papers.arxiv_2609_01226.ConverseCharacterization

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Minimum Number of Subspaces Detecting Orthogonality

This module formalizes Section 5.2 ("How many subspaces detect orthogonality?") of Quang Hung Tran,
*A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*
(`arXiv:2609.01226v1`).

For any fixed subspace dimension `1 ≤ k < n`, the exact minimum number of `k`-dimensional
subspaces `L_0, ..., L_{N-1} ⊆ ℝ^n` such that `∑ i, ‖Q_j e_i‖ ^ 2 = k` for all `j` forces
arbitrary unit vectors `e_0, ..., e_{n-1}` to be an orthonormal basis is `N = n * (n + 1) / 2 - 1`
(one less than `dim Sym_n(ℝ)`). For `k = 1`, we also construct the explicit detecting family of
`n - 1` coordinate lines `ε_0, ..., ε_{n-2}` and `n * (n - 1) / 2` bisector lines
`(ε_i + ε_j) / √2` (`i < j`).

## Main declarations

* `Papers.«arxiv-2609.01226».IsOrthogonalityDetectingFamily`: predicate expressing that a finite
  family of `k`-dimensional subspaces forces any family of `n` unit vectors satisfying
  `∑ i, ‖Q_j e_i‖ ^ 2 = k` to be orthonormal.
* `Papers.«arxiv-2609.01226».no_orthogonalityDetectingFamily_of_lt`: necessity of at least
  `n * (n + 1) / 2 - 1` subspaces for `1 ≤ k < n` (using Schur–Horn frame realization of
  `I + t X`).
* `Papers.«arxiv-2609.01226».span_starProjection_sub_smul_id_eq_top`: spanning of `Sym_0(n)` by
  the traceless operators `Q_L - (k / n) I`.
* `Papers.«arxiv-2609.01226».exists_orthogonalityDetectingFamily`,
  `Papers.«arxiv-2609.01226».isLeast_orthogonalityDetecting_card`: sufficiency and exact
  minimality `IsLeast {N | ...} (n * (n + 1) / 2 - 1)`.
* `Papers.«arxiv-2609.01226».explicitLineDetectingFamily`,
  `Papers.«arxiv-2609.01226».isOrthogonalityDetectingFamily_explicitLineDetectingFamily`: explicit
  `k = 1` detecting family of size `n * (n + 1) / 2 - 1`.

## Source correspondence

`projection_identity_simplices.tex` (Section 5.2,
`\label{sec:converse}`, `arXiv:2609.01226v1`):
* `\label{prop:howmany}` (lines 502–551) → `IsOrthogonalityDetectingFamily`,
  `no_orthogonalityDetectingFamily_of_lt`, `span_starProjection_sub_smul_id_eq_top`,
  `exists_orthogonalityDetectingFamily`, `isLeast_orthogonalityDetecting_card`.
* Explicit `k = 1` detecting family (lines 553–556) → `explicitLineDetectingFamily`,
  `isOrthogonalityDetectingFamily_explicitLineDetectingFamily`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Orthogonality-Detecting Families and Lower Bound -/

section DetectingSubspaces

/-- A family `L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin n))` of `k`-dimensional subspaces
*detects orthogonality* if any family of `n` unit vectors `e_0, ..., e_{n-1}` satisfying
`∑ i, ‖Q_j e_i‖ ^ 2 = k` for every `j` must be orthonormal. -/
def IsOrthogonalityDetectingFamily {n : ℕ} (k : ℕ) {N : ℕ}
    (L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ j, Module.finrank ℝ (L j) = k) ∧
    ∀ e : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖e i‖ = 1) →
      (∀ j, ∑ i, ‖(L j).starProjection (e i)‖ ^ 2 = (k : ℝ)) →
      Orthonormal ℝ e

@[simp, grind =]
theorem isOrthogonalityDetectingFamily_iff {n k N : ℕ}
    {L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    IsOrthogonalityDetectingFamily k L ↔
      (∀ j, Module.finrank ℝ (L j) = k) ∧
        ∀ e : Fin n → EuclideanSpace ℝ (Fin n),
          (∀ i, ‖e i‖ = 1) →
          (∀ j, ∑ i, ‖(L j).starProjection (e i)‖ ^ 2 = (k : ℝ)) →
          Orthonormal ℝ e :=
  Iff.rfl

private lemma unitEdge_eq_self_of_norm_eq_one {n : ℕ} {e : Fin n → EuclideanSpace ℝ (Fin n)}
    (he : ∀ i, ‖e i‖ = 1) (i : Fin n) : unitEdge e i = e i := by
  rw [unitEdge_def, he i, inv_one, one_smul]

private lemma sum_norm_starProjection_sq_eq_subspaceProjTrace {n : ℕ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} (he : ∀ i, ‖e i‖ = 1)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i, ‖L.starProjection (e i)‖ ^ 2 = subspaceProjTrace e L := by
  rw [← sum_norm_starProjection_unitEdge_sq e L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitEdge_eq_self_of_norm_eq_one he i]

private lemma trace_starProjection_eq_finrank_real {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L.starProjection.toLinearMap =
      (Module.finrank ℝ L : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hne : ∀ i, b i ≠ 0 := fun i h0 ↦ by
    have h1 := b.orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  have hr : IsRightEdgeSystem b := ⟨hne, b.orthonormal.2⟩
  have hfe : frameEnd b = LinearMap.id := (frameEnd_eq_id_iff hne).mpr hr
  have htr := subspaceProjTrace_of_isRightEdgeSystem hr L
  rwa [subspaceProjTrace_def, hfe, LinearMap.comp_id] at htr

/-- **Lower bound (`N ≤ D - 2` cannot detect orthogonality)**: if
`N < n * (n + 1) / 2 - 1`, no family of `N` subspaces of dimension `k` can detect orthogonality.
Note that for `k = 0` or `k ≥ n`, no finite family of subspaces detects orthogonality either. -/
theorem no_orthogonalityDetectingFamily_of_lt {n k N : ℕ}
    (hN : N < n * (n + 1) / 2 - 1) (L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ¬ IsOrthogonalityDetectingFamily k L := by
  rintro ⟨hL_dim, hdet⟩
  let Φ : tracelessSymEndSubmodule n →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun X j ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((L j).starProjection.toLinearMap ∘ₗ X.1)
      map_add' := fun X Y ↦ by
        ext j
        simp [LinearMap.comp_add]
      map_smul' := fun c X ↦ by
        ext j
        simp [LinearMap.comp_smul] }
  have hdim_dom : Module.finrank ℝ (tracelessSymEndSubmodule n) = n * (n + 1) / 2 - 1 :=
    finrank_tracelessSymEndSubmodule n
  have hdim_cod : Module.finrank ℝ (Fin N → ℝ) = N := by
    simp
  have hlt : Module.finrank ℝ (LinearMap.range Φ) <
      Module.finrank ℝ (tracelessSymEndSubmodule n) := by
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (Fin N → ℝ) :=
      Submodule.finrank_le (LinearMap.range Φ)
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hnull := Φ.finrank_range_add_finrank_ker
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    omega
  obtain ⟨X_sub, hX_mem, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := X_sub.1
  have hX_symm : X.IsSymmetric := X_sub.2.1
  have hX_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0 := X_sub.2.2
  have hX_ne0 : X ≠ 0 := fun h0 ↦ hX_ne (Subtype.ext h0)
  have hX_orth : ∀ j : Fin N,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((L j).starProjection.toLinearMap ∘ₗ X) = 0 :=
    fun j ↦ congrFun ((LinearMap.mem_ker.mp hX_mem)) j
  obtain ⟨t, e, ht_pos, he_norm, _, hframe⟩ :=
    exists_unit_frame_id_add_smul hX_symm hX_tr
  have he_ne : ∀ i, e i ≠ 0 := fun i h0 ↦ by
    have h1 := he_norm i
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  have he_cond : ∀ j : Fin N, ∑ i, ‖(L j).starProjection (e i)‖ ^ 2 = (k : ℝ) := by
    intro j
    rw [sum_norm_starProjection_sq_eq_subspaceProjTrace he_norm (L j), subspaceProjTrace_def,
      hframe, LinearMap.comp_add, map_add, LinearMap.comp_smul, map_smul, LinearMap.comp_id,
      trace_starProjection_eq_finrank_real (L j), hL_dim j, hX_orth j, smul_zero, add_zero]
  have he_on : Orthonormal ℝ e := hdet e he_norm he_cond
  have he_right : IsRightEdgeSystem e := ⟨he_ne, he_on.2⟩
  have hframe_id : frameEnd e = LinearMap.id := (frameEnd_eq_id_iff he_ne).mpr he_right
  have htX0 : t • X = 0 := by
    have h1 : LinearMap.id + t • X = LinearMap.id +
        (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      rw [← hframe, hframe_id, add_zero]
    exact add_left_cancel h1
  rcases smul_eq_zero.mp htX0 with ht0 | hX0
  · exact ht_pos.ne' ht0
  · exact hX_ne0 hX0

/-! ### Spanning of `Sym_0(n)` and Existence of Optimal Detecting Families -/

private lemma exists_fin_basis_of_span_aux {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (hfin : Finite ι)
    {S : Set V} (hb : ∀ i : ι, b i ∈ S) {d : ℕ} (hd : Module.finrank ℝ V = d) :
    ∃ b' : Module.Basis (Fin d) ℝ V, ∀ j : Fin d, b' j ∈ S := by
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = d := by rw [← Module.finrank_eq_card_basis b, hd]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨b.reindex e, fun j ↦ by simpa [Module.Basis.reindex_apply] using hb (e.symm j)⟩

/-- The traceless symmetric operators `Q_L - (k / n) I` (`dim L = k`) span `Sym_0(n)` whenever
`1 ≤ k < n`. -/
theorem span_starProjection_sub_smul_id_eq_top {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    Submodule.span ℝ
      { A : tracelessSymEndSubmodule n |
        ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          Module.finrank ℝ L = k ∧
          A.1 = L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id } = ⊤ := by
  let S : Set (tracelessSymEndSubmodule n) :=
    { A | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k ∧
        A.1 = L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id }
  let W : Submodule ℝ (tracelessSymEndSubmodule n) := Submodule.span ℝ S
  by_contra hne
  have hlt_sub : W < ⊤ := lt_of_le_of_ne le_top hne
  have hlt_dim : Module.finrank ℝ W < Module.finrank ℝ (tracelessSymEndSubmodule n) := by
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_sub
  let Ψ : tracelessSymEndSubmodule n →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
    { toFun := fun X ↦
        { toFun := fun A ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X.1 ∘ₗ A.1.1)
          map_add' := fun A B ↦ by simp [LinearMap.comp_add]
          map_smul' := fun c A ↦ by simp [LinearMap.comp_smul] }
      map_add' := fun X Y ↦ by
        ext A
        simp [LinearMap.add_comp]
      map_smul' := fun c X ↦ by
        ext A
        simp [LinearMap.smul_comp] }
  have hlt_range : Module.finrank ℝ (LinearMap.range Ψ) <
      Module.finrank ℝ (tracelessSymEndSubmodule n) := by
    have hle := Submodule.finrank_le (LinearMap.range Ψ)
    have hdim_dual : Module.finrank ℝ (W →ₗ[ℝ] ℝ) = Module.finrank ℝ W := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Ψ) := by
    have hnull := Ψ.finrank_range_add_finrank_ker
    omega
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    omega
  obtain ⟨X_sub, hX_mem, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := X_sub.1
  have hX_symm : X.IsSymmetric := X_sub.2.1
  have hX_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0 := X_sub.2.2
  have hX_ne0 : X ≠ 0 := fun h0 ↦ hX_ne (Subtype.ext h0)
  have hX_proj : ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k →
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L.starProjection.toLinearMap ∘ₗ X) = 0 := by
    intro L hL
    have hn0 : n ≠ 0 := by omega
    let A : tracelessSymEndSubmodule n :=
      ⟨L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id,
        starProjection_sub_smul_id_mem_tracelessSymEnd hn0 hL⟩
    have hAW : A ∈ W := Submodule.subset_span ⟨L, hL, rfl⟩
    have hzero : Ψ X_sub ⟨A, hAW⟩ = 0 := by
      rw [LinearMap.mem_ker.mp hX_mem]
      rfl
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (X ∘ₗ (L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id)) = 0 at hzero
    rw [LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.comp_id, map_sub, map_smul, hX_tr,
      smul_zero, sub_zero, LinearMap.trace_comp_comm'] at hzero
    exact hzero
  have heig_const : ∀ i j : Fin n,
      hX_symm.eigenvalues finrank_euclideanSpace_fin i =
        hX_symm.eigenvalues finrank_euclideanSpace_fin j := by
    refine forall_eq_of_card_sum_eq hk_lo hk_hi (c := (0 : ℝ)) fun T hT ↦ ?_
    have hsp := trace_starProjection_span_eigenbasis_subset hX_symm T
    rw [hT] at hsp
    rw [← hsp.2]
    exact hX_proj _ hsp.1
  let j₀ : Fin n := ⟨0, by omega⟩
  have hsum_eig : ∑ j : Fin n, hX_symm.eigenvalues finrank_euclideanSpace_fin j = 0 := by
    have hre := hX_symm.re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin
    rw [RCLike.re_to_real, hX_tr] at hre
    exact hre.symm
  have heig_zero : ∀ j : Fin n, hX_symm.eigenvalues finrank_euclideanSpace_fin j = 0 := by
    have hconst_sum :
        ∑ j : Fin n, hX_symm.eigenvalues finrank_euclideanSpace_fin j =
          (n : ℝ) * hX_symm.eigenvalues finrank_euclideanSpace_fin j₀ := by
      calc
        ∑ j : Fin n, hX_symm.eigenvalues finrank_euclideanSpace_fin j
            = ∑ _j : Fin n, hX_symm.eigenvalues finrank_euclideanSpace_fin j₀ :=
              Finset.sum_congr rfl fun j _ ↦ heig_const j j₀
        _ = (n : ℝ) * hX_symm.eigenvalues finrank_euclideanSpace_fin j₀ := by simp
    rw [hconst_sum] at hsum_eig
    have hn_ne : (n : ℝ) ≠ 0 := by
      have hn1 : 1 ≤ n := by omega
      exact_mod_cast (show n ≠ 0 by omega)
    have hj₀ : hX_symm.eigenvalues finrank_euclideanSpace_fin j₀ = 0 :=
      (mul_eq_zero.mp hsum_eig).resolve_left hn_ne
    intro j
    rw [heig_const j j₀, hj₀]
  have hX0 : X = 0 := by
    let b := hX_symm.eigenvectorBasis finrank_euclideanSpace_fin
    apply b.toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis,
      hX_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin j, heig_zero j,
      RCLike.ofReal_zero, zero_smul, LinearMap.zero_apply]
  exact hX_ne0 hX0

/-- **Sufficiency (`N = D - 1` subspaces exist)**: for any `1 ≤ k < n`, there exists a family of
`n * (n + 1) / 2 - 1` subspaces of dimension `k` detecting orthogonality. -/
theorem exists_orthogonalityDetectingFamily {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    ∃ L : Fin (n * (n + 1) / 2 - 1) → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsOrthogonalityDetectingFamily k L := by
  let S : Set (tracelessSymEndSubmodule n) :=
    { A | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ L = k ∧
        A.1 = L.starProjection.toLinearMap - ((k : ℝ) / (n : ℝ)) • LinearMap.id }
  have hspan : ⊤ ≤ Submodule.span ℝ S :=
    (span_starProjection_sub_smul_id_eq_top hk_lo hk_hi).ge
  let b₀ := Module.Basis.ofSpan hspan
  have hfin := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ _)
  have hb₀ : ∀ i, b₀ i ∈ S := fun i ↦ Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  obtain ⟨b', hb'_mem⟩ :=
    exists_fin_basis_of_span_aux b₀ hfin hb₀ (finrank_tracelessSymEndSubmodule n)
  choose L hL_dim hL_eq using hb'_mem
  refine ⟨L, hL_dim, fun e he_norm he_cond ↦ ?_⟩
  have he_ne : ∀ i, e i ≠ 0 := fun i h0 ↦ by
    have h1 := he_norm i
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  let X : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := frameEnd e - LinearMap.id
  have hX_symm : X.IsSymmetric := (isSymmetric_frameEnd e).sub LinearMap.IsSymmetric.id
  have hX_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) X = 0 := by
    dsimp [X]
    rw [map_sub, trace_frameEnd he_ne, LinearMap.trace_id, finrank_euclideanSpace_fin, sub_self]
  let X_sub : tracelessSymEndSubmodule n := ⟨X, hX_symm, hX_tr⟩
  have hX_basis : ∀ j : Fin (n * (n + 1) / 2 - 1),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X ∘ₗ (b' j).1) = 0 := by
    intro j
    rw [hL_eq j, LinearMap.comp_sub, LinearMap.comp_smul, LinearMap.comp_id, map_sub, map_smul,
      hX_tr, smul_zero, sub_zero, LinearMap.trace_comp_comm']
    dsimp [X]
    rw [LinearMap.comp_sub, LinearMap.comp_id, map_sub, trace_starProjection_eq_finrank_real (L j),
      hL_dim j, ← subspaceProjTrace_def, ← sum_norm_starProjection_sq_eq_subspaceProjTrace he_norm,
      he_cond j, sub_self]
  have hX_all : ∀ Y : tracelessSymEndSubmodule n,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X ∘ₗ Y.1) = 0 := by
    intro Y
    have hY_span : Y ∈ Submodule.span ℝ (Set.range b') := by
      rw [b'.span_eq]
      exact Submodule.mem_top
    induction hY_span using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hX_basis j
    | zero => simp
    | add a b' _ _ ha hb =>
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X ∘ₗ (a.1 + b'.1)) = 0
      rw [LinearMap.comp_add, map_add, ha, hb, add_zero]
    | smul c a _ ha =>
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X ∘ₗ (c • a.1)) = 0
      rw [LinearMap.comp_smul, map_smul, ha, smul_zero]
  have hX_self : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (X ∘ₗ X) = 0 := hX_all X_sub
  have hX0 : X = 0 := (trace_comp_self_eq_zero_iff_of_isSymmetric hX_symm).mp hX_self
  have hframe_id : frameEnd e = LinearMap.id := sub_eq_zero.mp hX0
  have hr : IsRightEdgeSystem e := (frameEnd_eq_id_iff he_ne).mp hframe_id
  exact ⟨he_norm, fun i j hij ↦ by
    have h0 := hr.pairwise_inner_eq_zero hij
    simpa only [unitEdge_eq_self_of_norm_eq_one he_norm] using h0⟩

/-- **Exact minimum number of subspaces detecting orthogonality**: for `1 ≤ k < n`, the least
integer `N` admitting an orthogonality-detecting family of `N` subspaces of dimension `k` is
`n * (n + 1) / 2 - 1`. -/
theorem isLeast_orthogonalityDetecting_card {n k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k < n) :
    IsLeast
      { N : ℕ | ∃ L : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        IsOrthogonalityDetectingFamily k L }
      (n * (n + 1) / 2 - 1) := by
  refine ⟨exists_orthogonalityDetectingFamily hk_lo hk_hi, ?_⟩
  rintro N ⟨L, hdet⟩
  by_contra hlt
  exact no_orthogonalityDetectingFamily_of_lt (not_le.mp hlt) L hdet

end DetectingSubspaces

/-! ### Explicit Detecting Family of Lines (`k = 1`) -/

section ExplicitLineFamily

private lemma card_pair_lt_eq (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n * (n - 1) / 2 := by
  let Slt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun q hq ↦ ?_)
    · simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [Slt, hq], Prod.ext rfl rfl⟩
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : Slt ∪ Sgt = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_offDiag,
      true_and]
    exact ⟨fun h ↦ h.elim ne_of_lt fun h' ↦ (ne_of_lt h').symm, ne_iff_lt_or_gt.mp⟩
  have htot : Slt.card + Sgt.card = n * n - n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card, Finset.card_fin]
  have hmul : 2 * Slt.card = n * (n - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by decide)]

/-- Cardinality of the explicit `k = 1` line-detecting index type (`(n - 1) + n * (n - 1) / 2 =
n * (n + 1) / 2 - 1`). -/
theorem card_explicitLineIndex {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Fin (n - 1) ⊕ { p : Fin n × Fin n // p.1 < p.2 }) = n * (n + 1) / 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, card_pair_lt_eq n]
  have hsum_even : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      simp only [Nat.add_sub_cancel]
      ring
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : n * (n - 1) / 2 = q := by omega
  have hq3 : n * (n + 1) / 2 = q + n := by
    rw [hsum_even, hq]
    omega
  rw [hq2, hq3]
  omega

/-- The explicit detecting family of `n * (n + 1) / 2 - 1` lines through the origin attached to an
orthonormal basis `ε`: the `n - 1` coordinate lines `ℝ ∙ ε i` (`0 ≤ i < n - 1`) together with the
`n * (n - 1) / 2` bisector lines `ℝ ∙ ((ε i + ε j) / √2)` (`0 ≤ i < j < n`). -/
noncomputable def explicitLineDetectingFamily {n : ℕ} (hn : 2 ≤ n)
    (ε : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Fin (n * (n + 1) / 2 - 1) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  fun idx ↦
    Sum.elim
      (fun i : Fin (n - 1) ↦ ℝ ∙ ε ⟨i.1, by omega⟩)
      (fun p : { p : Fin n × Fin n // p.1 < p.2 } ↦ ℝ ∙ ((1 / √2 : ℝ) • (ε p.1.1 + ε p.1.2)))
      ((Fintype.equivFinOfCardEq (card_explicitLineIndex hn)).symm idx)

/-- The explicit `k = 1` line family `explicitLineDetectingFamily hn ε` detects orthogonality. -/
theorem isOrthogonalityDetectingFamily_explicitLineDetectingFamily {n : ℕ} (hn : 2 ≤ n)
    (ε : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    IsOrthogonalityDetectingFamily 1 (explicitLineDetectingFamily hn ε) := by
  let eqv := Fintype.equivFinOfCardEq (card_explicitLineIndex hn)
  have hε_ne : ∀ i : Fin n, ε i ≠ 0 := fun i h0 ↦ by
    have h1 := ε.orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  have hpair_norm : ∀ i j : Fin n, i < j →
      ‖(1 / √2 : ℝ) • (ε i + ε j)‖ = 1 := by
    intro i j hij
    have hsq : ‖(1 / √2 : ℝ) • (ε i + ε j)‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
        Real.sq_sqrt (by norm_num), norm_add_sq_real, ε.orthonormal.1 i, ε.orthonormal.1 j,
        ε.orthonormal.2 hij.ne, mul_zero, add_zero]
      norm_num
    nlinarith [norm_nonneg ((1 / √2 : ℝ) • (ε i + ε j))]
  refine ⟨fun idx ↦ ?_, fun e he_norm he_cond ↦ ?_⟩
  · have hdim : ∀ s : Fin (n - 1) ⊕ { p : Fin n × Fin n // p.1 < p.2 },
        Module.finrank ℝ
          ((Sum.elim
            (fun i : Fin (n - 1) ↦ ℝ ∙ ε ⟨i.1, by omega⟩)
            (fun p : { p : Fin n × Fin n // p.1 < p.2 } ↦
              ℝ ∙ ((1 / √2 : ℝ) • (ε p.1.1 + ε p.1.2))) s :
            Submodule ℝ (EuclideanSpace ℝ (Fin n)))) = 1 := by
      rintro (i | p)
      · exact finrank_span_singleton (hε_ne _)
      · have hne : (1 / √2 : ℝ) • (ε p.1.1 + ε p.1.2) ≠ 0 := by
          rw [← norm_ne_zero_iff, hpair_norm p.1.1 p.1.2 p.2]
          norm_num
        exact finrank_span_singleton hne
    exact hdim (eqv.symm idx)
  · let M := frameEnd e
    have hM_symm : M.IsSymmetric := isSymmetric_frameEnd e
    have he_ne : ∀ i, e i ≠ 0 := fun i h0 ↦ by
      have h1 := he_norm i
      rw [h0, norm_zero] at h1
      exact one_ne_zero h1.symm
    have hM_tr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) M = (n : ℝ) :=
      trace_frameEnd he_ne
    have hdiag_lt : ∀ i : Fin (n - 1),
        ⟪ε ⟨i.1, by omega⟩, M (ε ⟨i.1, by omega⟩)⟫_ℝ = 1 := by
      intro i
      let idx := eqv (Sum.inl i)
      have hL : explicitLineDetectingFamily hn ε idx = ℝ ∙ ε ⟨i.1, by omega⟩ := by
        dsimp [explicitLineDetectingFamily]
        rw [Equiv.symm_apply_apply eqv]
        rfl
      have hcond := he_cond idx
      rw [sum_norm_starProjection_sq_eq_subspaceProjTrace he_norm, hL, subspaceProjTrace_def,
        trace_span_singleton_comp hM_symm (ε.orthonormal.1 _)] at hcond
      simpa using hcond
    have hdiag_last :
        ⟪ε ⟨n - 1, by omega⟩, M (ε ⟨n - 1, by omega⟩)⟫_ℝ = 1 := by
      have hsum : ∑ i : Fin n, ⟪ε i, M (ε i)⟫_ℝ = (n : ℝ) := by
        rw [← LinearMap.trace_eq_sum_inner M ε]
        exact hM_tr
      let last : Fin n := ⟨n - 1, by omega⟩
      have hsplit : ∑ i : Fin n, ⟪ε i, M (ε i)⟫_ℝ =
          ⟪ε last, M (ε last)⟫_ℝ + ∑ i ∈ Finset.univ.erase last, ⟪ε i, M (ε i)⟫_ℝ :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ ⟪ε i, M (ε i)⟫_ℝ) (Finset.mem_univ last)).symm
      have hrest : ∑ i ∈ Finset.univ.erase last, ⟪ε i, M (ε i)⟫_ℝ = (n - 1 : ℕ) := by
        have hbij' :
            ∑ i : Fin (n - 1), ⟪ε ⟨i.1, by omega⟩, M (ε ⟨i.1, by omega⟩)⟫_ℝ =
              ∑ i ∈ Finset.univ.erase last, ⟪ε i, M (ε i)⟫_ℝ := by
          refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin n))
            (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [last]; omega),
              Finset.mem_univ _⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun i hi ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true] at hi
              have hil : i.1 < n - 1 := by
                have : i.1 ≠ n - 1 := fun heq ↦ hi (Fin.ext heq)
                omega
              exact ⟨⟨i.1, hil⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ ↦ rfl)
        rw [← hbij']
        simp_rw [hdiag_lt]
        simp
      rw [hsplit, hrest, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsum
      linarith
    have hdiag : ∀ i : Fin n, ⟪ε i, M (ε i)⟫_ℝ = 1 := fun i ↦ by
      by_cases hi : i.1 < n - 1
      · exact hdiag_lt ⟨i.1, hi⟩
      · have hi_eq : i.1 = n - 1 := by omega
        have heq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_eq
        rw [heq]
        exact hdiag_last
    have hoff_lt : ∀ i j : Fin n, i < j → ⟪ε i, M (ε j)⟫_ℝ = 0 := by
      intro i j hij
      let p : { q : Fin n × Fin n // q.1 < q.2 } := ⟨(i, j), hij⟩
      let idx := eqv (Sum.inr p)
      let w : EuclideanSpace ℝ (Fin n) := (1 / √2 : ℝ) • (ε i + ε j)
      have hw_norm : ‖w‖ = 1 := hpair_norm i j hij
      have hL : explicitLineDetectingFamily hn ε idx = ℝ ∙ w := by
        dsimp [explicitLineDetectingFamily, w]
        rw [Equiv.symm_apply_apply eqv]
        rfl
      have hcond := he_cond idx
      rw [sum_norm_starProjection_sq_eq_subspaceProjTrace he_norm, hL, subspaceProjTrace_def,
        trace_span_singleton_comp hM_symm hw_norm] at hcond
      have hexp : ⟪w, M w⟫_ℝ = 1 + ⟪ε i, M (ε j)⟫_ℝ := by
        dsimp [w]
        rw [map_smul, map_add, real_inner_smul_left, real_inner_smul_right, inner_add_left,
          inner_add_right, inner_add_right, hdiag i, hdiag j, ← hM_symm (ε j) (ε i),
          real_inner_comm (ε i) (M (ε j))]
        have hsq2 : (1 / √2 : ℝ) * (1 / √2 : ℝ) = 1 / 2 := by
          rw [← sq, one_div_pow, Real.sq_sqrt (by norm_num)]
        have hl : (1 / √2 : ℝ) * ((1 / √2 : ℝ) * (1 + ⟪ε i, M (ε j)⟫_ℝ +
            (⟪ε i, M (ε j)⟫_ℝ + 1))) = 1 + ⟪ε i, M (ε j)⟫_ℝ := by
          rw [← mul_assoc, hsq2]
          ring
        exact hl
      rw [hexp, Nat.cast_one] at hcond
      linarith
    have hM_inner : ∀ i j : Fin n, ⟪ε i, M (ε j)⟫_ℝ = ⟪ε i, ε j⟫_ℝ := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [hoff_lt i j hij, ε.orthonormal.2 hij.ne]
      · rw [hdiag i, real_inner_self_eq_norm_sq, ε.orthonormal.1 i, one_pow]
      · rw [← hM_symm (ε i) (ε j), real_inner_comm (ε j) (M (ε i)), hoff_lt j i hij,
          ε.orthonormal.2 hij.ne']
    have hM_id : M = LinearMap.id := by
      apply ε.toBasis.ext
      intro j
      apply ext_inner_left ℝ
      intro x
      have hx : x = ∑ i : Fin n, ⟪ε i, x⟫_ℝ • ε i := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (ε.sum_repr' x).symm
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.id_apply, sum_inner,
        real_inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM_inner i j]
    have hr : IsRightEdgeSystem e := (frameEnd_eq_id_iff he_ne).mp hM_id
    exact ⟨he_norm, fun i j hij ↦ by
      have h0 := hr.pairwise_inner_eq_zero hij
      simpa only [unitEdge_eq_self_of_norm_eq_one he_norm] using h0⟩

end ExplicitLineFamily

end Papers.arxiv_2609_01226

end
