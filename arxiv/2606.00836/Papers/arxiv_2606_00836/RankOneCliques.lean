module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Nguyen, Tung T. Nguyen, "On gcd-graphs
   over matrix rings", arXiv:2606.00836, https://arxiv.org/abs/2606.00836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00836.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-One Outer Products and Clique Number of the Rank-One Gcd-Graph

Formalization of Section 3.5 of Dung Nguyen and
Tung T. Nguyen, *On gcd-graphs over matrix rings*
(`involve-final.tex`), developing the rank-one outer product
characterization over arbitrary fields, column and row space alignment for sets of rank-one
matrices whose pairwise differences have rank one, and the exact clique number $|F|^n$ of the
rank-one matrix gcd-graph $\Gamma(M_n(F), [1])$ over finite fields.

## Main declarations

* **Rank-one outer product characterization**: `Matrix.rank_eq_one_iff_exists_vecMulVec`,
  `Matrix.range_mulVecLin_vecMulVec`, `Matrix.range_mulVecLin_transpose_vecMulVec`,
  `Matrix.rank_sub_vecMulVec_eq_two`, `Matrix.range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub`.
* **Column and row space alignment**: `Matrix.exists_common_colSpace_or_rowSpace_of_rank_one_diff`,
  `Matrix.forall_colSpace_eq_or_rowSpace_eq_of_rank_one_diff`,
  `Matrix.exists_vecMulVec_left_or_right_of_rank_one_diff`.
* **Clique number of the rank-one gcd-graph**:
  `Matrix.card_le_pow_of_isClique_gcdGraph_singleton_one`,
  `Matrix.cliqueNum_gcdGraph_singleton_one`, `Matrix.cliqueNum_gcdGraph_fin_two_zmod_two_one`.

## Source correspondence

* `involve-final.tex`:
  - Section 3.5:
  - Rank-one outer product decomposition:
    `Matrix.rank_eq_one_iff_exists_vecMulVec`, `Matrix.range_mulVecLin_vecMulVec`,
    `Matrix.range_mulVecLin_transpose_vecMulVec`, `Matrix.rank_sub_vecMulVec_eq_two`,
    `Matrix.range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub`.
  - Lemma 3.17:
    `Matrix.exists_common_colSpace_or_rowSpace_of_rank_one_diff`,
    `Matrix.forall_colSpace_eq_or_rowSpace_eq_of_rank_one_diff`,
    `Matrix.exists_vecMulVec_left_or_right_of_rank_one_diff`.
  - Theorem 3.18:
    `Matrix.card_le_pow_of_isClique_gcdGraph_singleton_one`,
    `Matrix.cliqueNum_gcdGraph_singleton_one`, `Matrix.cliqueNum_gcdGraph_fin_two_zmod_two_one`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00836

namespace Matrix

open _root_.Matrix

/-! ### Section 1: Rank-One Outer Product Characterization -/

section RankOneOuterProduct

private lemma vecMulVec_mulVec_comm {m n F : Type*} [Fintype n] [CommSemiring F]
    (u : m → F) (v w : n → F) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma linearIndependent_pair_of_span_ne {V F : Type*} [Field F] [AddCommGroup V]
    [Module F V] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : Submodule.span F {x} ≠ Submodule.span F {y}) :
    LinearIndependent F ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  by_cases ha0 : a = 0
  · rw [ha0, zero_smul] at ha
    exact hy ha.symm
  · apply hne
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, ← inv_smul_smul₀ ha0 x, ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
    · rw [Submodule.span_singleton_le_iff_mem, ← ha]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))

/-- An `m × n` matrix over a field `F` has rank `1` if and only if it is an outer product
`Matrix.vecMulVec u v` of two nonzero vectors `u : m → F` and `v : n → F`. -/
theorem rank_eq_one_iff_exists_vecMulVec {m n F : Type*} [Fintype n] [Field F]
    (A : Matrix m n F) :
    A.rank = 1 ↔ ∃ (u : m → F) (v : n → F), u ≠ 0 ∧ v ≠ 0 ∧ A = vecMulVec u v := by
  constructor
  · intro hA
    obtain ⟨L, R, hLR⟩ := A.exists_eq_mul_of_rank_le hA.le
    let u : m → F := fun i ↦ L i 0
    let v : n → F := fun j ↦ R 0 j
    have hAuv : A = vecMulVec u v := by
      rw [hLR]
      ext i j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, u, v]
    have hu : u ≠ 0 := by
      intro hu0
      rw [hu0, Matrix.zero_vecMulVec] at hAuv
      rw [hAuv, Matrix.rank_zero] at hA
      exact one_ne_zero hA.symm
    have hv : v ≠ 0 := by
      intro hv0
      have hA0 : A = 0 := by
        rw [hAuv, hv0]
        ext i j
        simp [Matrix.vecMulVec_apply]
      rw [hA0, Matrix.rank_zero] at hA
      exact one_ne_zero hA.symm
    exact ⟨u, v, hu, hv, hAuv⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hle : (vecMulVec u v).rank ≤ 1 := Matrix.rank_vecMulVec_le u v
    have hne : (vecMulVec u v).rank ≠ 0 := by
      intro h0
      obtain ⟨L, R, hLR⟩ := (vecMulVec u v).exists_eq_mul_of_rank_le h0.le
      have hzero : vecMulVec u v = 0 := by
        rw [hLR]
        ext i j
        simp [Matrix.mul_apply]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      have hij : vecMulVec u v i j = 0 := by rw [hzero]; rfl
      rw [Matrix.vecMulVec_apply] at hij
      exact mul_ne_zero hi hj hij
    omega

/-- The column space of an outer product `Matrix.vecMulVec u v` with `v ≠ 0` equals the span of
`u`. -/
theorem range_mulVecLin_vecMulVec {m n F : Type*} [Fintype n] [Field F]
    (u : m → F) {v : n → F} (hv : v ≠ 0) :
    LinearMap.range (vecMulVec u v).mulVecLin = Submodule.span F {u} := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_comm]
    exact Submodule.mem_span_singleton.mpr ⟨v ⬝ᵥ w, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    refine ⟨Pi.single j (v j)⁻¹, ?_⟩
    rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_comm, dotProduct_single, mul_inv_cancel₀ hj,
      one_smul]

/-- The row space of an outer product `Matrix.vecMulVec u v` (realized as the column space of its
transpose) with `u ≠ 0` equals the span of `v`. -/
theorem range_mulVecLin_transpose_vecMulVec {m n F : Type*} [Fintype m] [Field F]
    {u : m → F} (v : n → F) (hu : u ≠ 0) :
    LinearMap.range (vecMulVec u v)ᵀ.mulVecLin = Submodule.span F {v} := by
  rw [Matrix.transpose_vecMulVec]
  exact range_mulVecLin_vecMulVec v hu

/-- If `u₁, u₂` are linearly independent and `v₁, v₂` are linearly independent over a field `F`,
then the difference `Matrix.vecMulVec u₁ v₁ - Matrix.vecMulVec u₂ v₂` has rank `2`. -/
theorem rank_sub_vecMulVec_eq_two {m n F : Type*} [Fintype n] [Field F]
    {u₁ u₂ : m → F} {v₁ v₂ : n → F}
    (hu : LinearIndependent F ![u₁, u₂]) (hv : LinearIndependent F ![v₁, v₂]) :
    (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).rank = 2 := by
  classical
  have hle : (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).rank ≤ 2 := by
    rw [sub_eq_add_neg, ← Matrix.neg_vecMulVec]
    exact (Matrix.rank_add_le _ _).trans (add_le_add (Matrix.rank_vecMulVec_le u₁ v₁)
      (Matrix.rank_vecMulVec_le (-u₂) v₂))
  let W : Subspace F (n → F) := Submodule.span F (Set.range ![v₁, v₂])
  let b : Module.Basis (Fin 2) F W := Module.Basis.span hv
  let w₁ : n → F := (dotProductEquiv F n).symm (W.dualLift (b.coord 0))
  let w₂ : n → F := (dotProductEquiv F n).symm (W.dualLift (b.coord 1))
  have hb0 : (b 0 : n → F) = v₁ := by
    dsimp [b]
    rw [Module.Basis.coe_span_apply]
    rfl
  have hb1 : (b 1 : n → F) = v₂ := by
    dsimp [b]
    rw [Module.Basis.coe_span_apply]
    rfl
  have hv₁w₁ : v₁ ⬝ᵥ w₁ = 1 := by
    rw [dotProduct_comm]
    change (dotProductEquiv F n) w₁ v₁ = 1
    rw [LinearEquiv.apply_symm_apply, ← hb0, Subspace.dualLift_of_subtype]
    simp [Module.Basis.coord_apply]
  have hv₂w₁ : v₂ ⬝ᵥ w₁ = 0 := by
    rw [dotProduct_comm]
    change (dotProductEquiv F n) w₁ v₂ = 0
    rw [LinearEquiv.apply_symm_apply, ← hb1, Subspace.dualLift_of_subtype]
    simp [Module.Basis.coord_apply]
  have hv₁w₂ : v₁ ⬝ᵥ w₂ = 0 := by
    rw [dotProduct_comm]
    change (dotProductEquiv F n) w₂ v₁ = 0
    rw [LinearEquiv.apply_symm_apply, ← hb0, Subspace.dualLift_of_subtype]
    simp [Module.Basis.coord_apply]
  have hv₂w₂ : v₂ ⬝ᵥ w₂ = 1 := by
    rw [dotProduct_comm]
    change (dotProductEquiv F n) w₂ v₂ = 1
    rw [LinearEquiv.apply_symm_apply, ← hb1, Subspace.dualLift_of_subtype]
    simp [Module.Basis.coord_apply]
  have hu₁_mem : u₁ ∈ LinearMap.range (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).mulVecLin := by
    refine ⟨w₁, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, vecMulVec_mulVec_comm, vecMulVec_mulVec_comm,
      hv₁w₁, hv₂w₁, one_smul, zero_smul, sub_zero]
  have hu₂_mem : u₂ ∈ LinearMap.range (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).mulVecLin := by
    have hneg : -u₂ ∈ LinearMap.range (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).mulVecLin := by
      refine ⟨w₂, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, vecMulVec_mulVec_comm, vecMulVec_mulVec_comm,
        hv₁w₂, hv₂w₂, zero_smul, one_smul, zero_sub]
    simpa using Submodule.neg_mem _ hneg
  have hspan_le :
      Submodule.span F (Set.range ![u₁, u₂]) ≤
        LinearMap.range (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu₁_mem
    · exact hu₂_mem
  have hfin : Module.Finite F (LinearMap.range (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).mulVecLin) :=
    Module.Finite.range _
  have hge : 2 ≤ (vecMulVec u₁ v₁ - vecMulVec u₂ v₂).rank := by
    have hcard : Module.finrank F (Submodule.span F (Set.range ![u₁, u₂])) = 2 := by
      rw [finrank_span_eq_card hu, Fintype.card_fin]
    rw [← hcard, Matrix.rank]
    exact Submodule.finrank_mono hspan_le
  omega

/-- If two rank-`1` matrices over a field `F` have difference of rank `1`, then they share either
the same column space or the same row space. -/
theorem range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub {m n F : Type*}
    [Fintype m] [Fintype n] [Field F] {A B : Matrix m n F}
    (hA : A.rank = 1) (hB : B.rank = 1) (hAB : (A - B).rank = 1) :
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ∨
      LinearMap.range Aᵀ.mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
  by_contra! hne
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := (rank_eq_one_iff_exists_vecMulVec A).mp hA
  obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := (rank_eq_one_iff_exists_vecMulVec B).mp hB
  rw [range_mulVecLin_vecMulVec u₁ hv₁, range_mulVecLin_vecMulVec u₂ hv₂,
    range_mulVecLin_transpose_vecMulVec v₁ hu₁,
    range_mulVecLin_transpose_vecMulVec v₂ hu₂] at hne
  have hu : LinearIndependent F ![u₁, u₂] := linearIndependent_pair_of_span_ne hu₁ hu₂ hne.1
  have hv : LinearIndependent F ![v₁, v₂] := linearIndependent_pair_of_span_ne hv₁ hv₂ hne.2
  have h2 := rank_sub_vecMulVec_eq_two hu hv
  omega

end RankOneOuterProduct

/-! ### Section 2: Column and Row Space Alignment for Rank-One Difference Sets -/

section RankOneSpaceAlignment

/-- Any set `S ⊆ Matrix.rankSet n F 1` of rank-`1` matrices over a field `F` whose pairwise
differences all have rank `1` shares either a common column space or a common row space. -/
theorem exists_common_colSpace_or_rowSpace_of_rank_one_diff {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : S ⊆ rankSet n F 1)
    (hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A - B).rank = 1) :
    (∃ W : Submodule F (Fin n → F), ∀ A ∈ S, LinearMap.range A.mulVecLin = W) ∨
      (∃ W : Submodule F (Fin n → F), ∀ A ∈ S, LinearMap.range Aᵀ.mulVecLin = W) := by
  by_cases hEmpty : S = ∅
  · subst hEmpty
    exact Or.inl ⟨⊥, fun _ hA ↦ hA.elim⟩
  obtain ⟨A₀, hA₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  by_cases hcol : ∀ B ∈ S, LinearMap.range B.mulVecLin = LinearMap.range A₀.mulVecLin
  · exact Or.inl ⟨LinearMap.range A₀.mulVecLin, hcol⟩
  by_cases hrow : ∀ C ∈ S, LinearMap.range Cᵀ.mulVecLin = LinearMap.range A₀ᵀ.mulVecLin
  · exact Or.inr ⟨LinearMap.range A₀ᵀ.mulVecLin, hrow⟩
  exfalso
  push Not at hcol hrow
  obtain ⟨B, hB, hBcol⟩ := hcol
  obtain ⟨C, hC, hCrow⟩ := hrow
  have hAB_ne : A₀ ≠ B := fun h ↦ hBcol (h ▸ rfl)
  have hAC_ne : A₀ ≠ C := fun h ↦ hCrow (h ▸ rfl)
  have hAB := range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub
    ((mem_rankSet 1 A₀).mp (hS hA₀)) ((mem_rankSet 1 B).mp (hS hB)) (hdiff A₀ hA₀ B hB hAB_ne)
  have hBrow : LinearMap.range Bᵀ.mulVecLin = LinearMap.range A₀ᵀ.mulVecLin := by
    rcases hAB with h | h
    · exact (hBcol h.symm).elim
    · exact h.symm
  have hAC := range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub
    ((mem_rankSet 1 A₀).mp (hS hA₀)) ((mem_rankSet 1 C).mp (hS hC)) (hdiff A₀ hA₀ C hC hAC_ne)
  have hCcol : LinearMap.range C.mulVecLin = LinearMap.range A₀.mulVecLin := by
    rcases hAC with h | h
    · exact h.symm
    · exact (hCrow h.symm).elim
  have hBC_ne : B ≠ C := fun h ↦ hCrow (h ▸ hBrow)
  have hBC := range_mulVecLin_eq_or_transpose_eq_of_rank_one_sub
    ((mem_rankSet 1 B).mp (hS hB)) ((mem_rankSet 1 C).mp (hS hC)) (hdiff B hB C hC hBC_ne)
  rcases hBC with h | h
  · exact hBcol (h.trans hCcol)
  · exact hCrow (h.symm.trans hBrow)

/-- Pairwise equality formulation of
`Matrix.exists_common_colSpace_or_rowSpace_of_rank_one_diff`. -/
theorem forall_colSpace_eq_or_rowSpace_eq_of_rank_one_diff {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hS : S ⊆ rankSet n F 1)
    (hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A - B).rank = 1) :
    (∀ A ∈ S, ∀ B ∈ S, LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) ∨
      (∀ A ∈ S, ∀ B ∈ S, LinearMap.range Aᵀ.mulVecLin = LinearMap.range Bᵀ.mulVecLin) := by
  rcases exists_common_colSpace_or_rowSpace_of_rank_one_diff hS hdiff with ⟨W, hW⟩ | ⟨W, hW⟩
  · exact Or.inl fun A hA B hB ↦ (hW A hA).trans (hW B hB).symm
  · exact Or.inr fun A hA B hB ↦ (hW A hA).trans (hW B hB).symm

/-- Shared-vector outer-product form of
`Matrix.exists_common_colSpace_or_rowSpace_of_rank_one_diff` for nonempty `S`: either there is a
nonzero `u` such that every `A ∈ S` has the form `Matrix.vecMulVec u v`, or there is a nonzero
`v` such that every `A ∈ S` has the form `Matrix.vecMulVec u v`. -/
theorem exists_vecMulVec_left_or_right_of_rank_one_diff {n : ℕ} {F : Type*} [Field F]
    {S : Set (Matrix (Fin n) (Fin n) F)} (hne : S.Nonempty) (hS : S ⊆ rankSet n F 1)
    (hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A - B).rank = 1) :
    (∃ u : Fin n → F, u ≠ 0 ∧ ∀ A ∈ S, ∃ v : Fin n → F, A = vecMulVec u v) ∨
      (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ S, ∃ u : Fin n → F, A = vecMulVec u v) := by
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨u₀, v₀, hu₀, hv₀, hA₀_eq⟩ :=
    (rank_eq_one_iff_exists_vecMulVec A₀).mp ((mem_rankSet 1 A₀).mp (hS hA₀))
  rcases exists_common_colSpace_or_rowSpace_of_rank_one_diff hS hdiff with ⟨W, hW⟩ | ⟨W, hW⟩
  · refine Or.inl ⟨u₀, hu₀, fun A hA ↦ ?_⟩
    obtain ⟨u, v, _, hv, rfl⟩ :=
      (rank_eq_one_iff_exists_vecMulVec A).mp ((mem_rankSet 1 A).mp (hS hA))
    have hspan : Submodule.span F {u} = Submodule.span F {u₀} := by
      rw [← range_mulVecLin_vecMulVec u hv, hW _ hA, ← hW _ hA₀, hA₀_eq,
        range_mulVecLin_vecMulVec u₀ hv₀]
    have hu_mem : u ∈ Submodule.span F {u₀} := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_singleton u)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    refine ⟨c • v, ?_⟩
    rw [← hc, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  · refine Or.inr ⟨v₀, hv₀, fun A hA ↦ ?_⟩
    obtain ⟨u, v, hu, _, rfl⟩ :=
      (rank_eq_one_iff_exists_vecMulVec A).mp ((mem_rankSet 1 A).mp (hS hA))
    have hspan : Submodule.span F {v} = Submodule.span F {v₀} := by
      rw [← range_mulVecLin_transpose_vecMulVec v hu, hW _ hA, ← hW _ hA₀, hA₀_eq,
        range_mulVecLin_transpose_vecMulVec v₀ hu₀]
    have hv_mem : v ∈ Submodule.span F {v₀} := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_singleton v)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
    refine ⟨c • u, ?_⟩
    rw [← hc, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]

end RankOneSpaceAlignment

/-! ### Section 3: Clique Number of the Rank-One Matrix Gcd-Graph -/

section CliqueNumber

/-- Every clique in `Matrix.gcdGraph n F {1}` over a finite field `F` has cardinality at most
`Fintype.card F ^ n`. -/
theorem card_le_pow_of_isClique_gcdGraph_singleton_one {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {M : Finset (Matrix (Fin n) (Fin n) F)} (hM : (gcdGraph n F {1}).IsClique M) :
    M.card ≤ Fintype.card F ^ n := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  let φ := gcdGraphTranslationAut (n := n) (F := F) {1} (-A₀)
  let M' : Finset (Matrix (Fin n) (Fin n) F) := M.map φ.toEquiv.toEmbedding
  have hM'card : M'.card = M.card := Finset.card_map _
  have hM'clique : (gcdGraph n F {1}).IsClique M' := by
    intro X hX Y hY hXY
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hX) with ⟨X₀, hX₀, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hY) with ⟨Y₀, hY₀, rfl⟩
    have hne : X₀ ≠ Y₀ := fun h ↦ hXY (congrArg φ h)
    exact (φ.map_rel_iff).mpr (hM hX₀ hY₀ hne)
  have h0M' : (0 : Matrix (Fin n) (Fin n) F) ∈ M' := by
    refine Finset.mem_map.mpr ⟨A₀, hA₀, ?_⟩
    change φ A₀ = 0
    rw [gcdGraphTranslationAut_apply, neg_add_cancel]
  let S : Set (Matrix (Fin n) (Fin n) F) := (M' : Set (Matrix (Fin n) (Fin n) F)) \ {0}
  have hS : S ⊆ rankSet n F 1 := by
    intro A hA
    have hadj : (gcdGraph n F {1}).Adj A 0 := hM'clique hA.1 h0M' hA.2
    rw [gcdGraph_adj] at hadj
    simpa [mem_rankSet] using hadj.2
  have hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A - B).rank = 1 := by
    intro A hA B hB hAB
    have hadj : (gcdGraph n F {1}).Adj A B := hM'clique hA.1 hB.1 hAB
    rw [gcdGraph_adj] at hadj
    simpa using hadj.2
  rw [← hM'card]
  rcases S.eq_empty_or_nonempty with hSEmpty | hSNe
  · have hM'sub : M' ⊆ {0} := by
      intro A hA
      by_contra hA0
      have hAS : A ∈ S := ⟨hA, by simpa using hA0⟩
      rw [hSEmpty] at hAS
      exact hAS
    calc
      M'.card ≤ ({0} : Finset (Matrix (Fin n) (Fin n) F)).card := Finset.card_le_card hM'sub
      _ = 1 := Finset.card_singleton 0
      _ ≤ Fintype.card F ^ n := Nat.one_le_pow n (Fintype.card F) Fintype.card_pos
  · have hcard_vec : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rcases exists_vecMulVec_left_or_right_of_rank_one_diff hSNe hS hdiff with
      ⟨u, _, hu⟩ | ⟨v, _, hv⟩
    · have hsub : M' ⊆ Finset.univ.image (fun v : Fin n → F ↦ vecMulVec u v) := by
        intro A hA
        rw [Finset.mem_image]
        by_cases hA0 : A = 0
        · exact ⟨0, Finset.mem_univ _, by rw [hA0, Matrix.vecMulVec_zero]⟩
        · obtain ⟨v, rfl⟩ := hu A ⟨hA, by simpa using hA0⟩
          exact ⟨v, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hcard_vec]))
    · have hsub : M' ⊆ Finset.univ.image (fun u : Fin n → F ↦ vecMulVec u v) := by
        intro A hA
        rw [Finset.mem_image]
        by_cases hA0 : A = 0
        · exact ⟨0, Finset.mem_univ _, by rw [hA0, Matrix.zero_vecMulVec]⟩
        · obtain ⟨u, rfl⟩ := hv A ⟨hA, by simpa using hA0⟩
          exact ⟨u, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [hcard_vec]))

/-- For any finite field `F` and any `n : ℕ`, the clique number of `Matrix.gcdGraph n F {1}`
equals `Fintype.card F ^ n`. -/
theorem cliqueNum_gcdGraph_singleton_one (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (gcdGraph n F {1}).cliqueNum = Fintype.card F ^ n := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := (gcdGraph n F {1}).exists_isNClique_cliqueNum
    rw [← hM.card_eq]
    exact card_le_pow_of_isClique_gcdGraph_singleton_one hM.isClique
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hclique :
          (gcdGraph 0 F {1}).IsClique (Finset.univ : Finset (Matrix (Fin 0) (Fin 0) F)) :=
        SimpleGraph.IsClique.of_subsingleton Set.subsingleton_of_subsingleton
      have hcard : (Finset.univ : Finset (Matrix (Fin 0) (Fin 0) F)).card = Fintype.card F ^ 0 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_matrix]
        simp
      rw [← hcard]
      exact hclique.card_le_cliqueNum
    · let i₀ : Fin n := ⟨0, hn⟩
      let e₀ : Fin n → F := Pi.single i₀ 1
      have he₀ : e₀ ≠ 0 := by
        intro h
        have h0 : e₀ i₀ = 0 := congrFun h i₀
        simp [e₀] at h0
      let f : (Fin n → F) → Matrix (Fin n) (Fin n) F := fun v ↦ vecMulVec e₀ v
      have hf_inj : Function.Injective f := by
        intro v₁ v₂ hv
        ext j
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M i₀ j) hv
        simpa [f, Matrix.vecMulVec_apply, e₀] using hij
      let C : Finset (Matrix (Fin n) (Fin n) F) := Finset.univ.image f
      have hC_clique : (gcdGraph n F {1}).IsClique C := by
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_image] at hA hB
        rcases hA with ⟨v₁, -, rfl⟩
        rcases hB with ⟨v₂, -, rfl⟩
        have hvne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hAB (congrArg f h))
        have hrank : (f v₁ - f v₂).rank = 1 := by
          rw [show f v₁ - f v₂ = vecMulVec e₀ (v₁ - v₂) from (Matrix.vecMulVec_sub e₀ v₁ v₂).symm]
          exact (rank_eq_one_iff_exists_vecMulVec _).mpr ⟨e₀, v₁ - v₂, he₀, hvne, rfl⟩
        rw [gcdGraph_adj]
        exact ⟨hAB, hrank⟩
      have hC_card : C.card = Fintype.card F ^ n := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
      rw [← hC_card]
      exact hC_clique.card_le_cliqueNum

/-- Concrete clique-number witness on `M_2(ZMod 2)`:
`Matrix.gcdGraph 2 (ZMod 2) {1}` has clique number `4`. -/
theorem cliqueNum_gcdGraph_fin_two_zmod_two_one :
    (gcdGraph 2 (ZMod 2) {1}).cliqueNum = 4 := by
  rw [cliqueNum_gcdGraph_singleton_one, ZMod.card]
  norm_num

end CliqueNumber

end Matrix

end Papers.arxiv_2606_00836
