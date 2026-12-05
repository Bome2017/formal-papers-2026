module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Hu, Jiang Zhou, Changjiang Bu,
   "Spectral bounds for the independence number of graphs and even uniform hypergraphs",
   arXiv:2603.07501 (v1), https://arxiv.org/abs/2603.07501. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.LinearAlgebra.Matrix.GroupInverse

/-!
# Lovász Sandwich, Group Inverse, and Zhou's Characterization (`arxiv-2603.07501`, Section 2)

Formalization of Section 2.1 (*Preliminaries — Lovász number*) of Xinyu Hu, Jiang Zhou, and
Changjiang Bu, *Spectral bounds for the independence number of graphs and even uniform hypergraphs*
(`Unified_bounds_for_the_independence_number_of_graphs.tex`), built
on `PaperLib.Combinatorics.SpectralGraph.ShannonCapacity` and
`PaperLib.LinearAlgebra.Matrix.GroupInverse`:

1. **Lovász's Shannon capacity sandwich**: for every finite simple graph `G`,
   `(G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta`
   (`Papers.arxiv_2603_07501.lovasz_sandwich`).
2. **Matrix group inverse characterization, rank criterion, and uniqueness**: the three-equation
   characterization `M * X * M = M ∧ X * M * X = X ∧ M * X = X * M` of an index-`1` Drazin inverse
   (`Papers.arxiv_2603_07501.groupInverse_iff`), the Ben-Israel--Greville rank criterion
   `IsGroupInvertible M ↔ M.rank = (M * M).rank` over arbitrary fields
   (`Papers.arxiv_2603_07501.isGroupInvertible_iff_rank_eq_rank_sq`), and uniqueness of the group
   inverse (`Papers.arxiv_2603_07501.eq_of_groupInverse`).
3. **Zhou's group-inverse variational characterization of the Lovász $\vartheta$-number**: the
   feasible pair predicate `Papers.arxiv_2603_07501.LovaszGroupFeasible`, objective functional
   `Papers.arxiv_2603_07501.lovaszGroupObj`, value set `Papers.arxiv_2603_07501.lovaszGroupObjSet`,
   weak duality `G.lovaszTheta ≤ lovaszGroupObj M x`
   (`Papers.arxiv_2603_07501.lovaszTheta_le_lovaszGroupObj`), exact attainment via orthogonal
   projection onto the span of an optimal orthonormal representation
   (`Papers.arxiv_2603_07501.exists_lovaszGroupFeasible_eq_lovaszTheta`), `IsLeast` attainment
   (`Papers.arxiv_2603_07501.isLeast_lovaszGroupObjSet`), and the independence-number bound and
   infimum identity `(G.indepNum : ℝ) ≤ sInf (lovaszGroupObjSet G) ∧
   sInf (lovaszGroupObjSet G) = G.lovaszTheta`
   (`Papers.arxiv_2603_07501.indepNum_le_sInf_lovaszGroupObjSet_eq_lovaszTheta`).
4. **Concrete `Fin 2` witnesses**: positive and negative witnesses for group invertibility,
   `LovaszGroupFeasible` (including a singular rank-`1` optimal certificate on `⊤` and an
   identity certificate on `⊥`), and `lovaszGroupObjSet` on `Fin 2`.

## Main declarations

* `Papers.arxiv_2603_07501.lovasz_sandwich`
* `Papers.arxiv_2603_07501.groupInverse_iff`,
  `Papers.arxiv_2603_07501.isGroupInvertible_iff_rank_eq_rank_sq`,
  `Papers.arxiv_2603_07501.eq_of_groupInverse`
* `Papers.arxiv_2603_07501.LovaszGroupFeasible`,
  `Papers.arxiv_2603_07501.lovaszGroupFeasible_def`,
  `Papers.arxiv_2603_07501.lovaszGroupFeasible_iff`
* `Papers.arxiv_2603_07501.lovaszGroupObj`, `Papers.arxiv_2603_07501.lovaszGroupObj_def`,
  `Papers.arxiv_2603_07501.lovaszGroupObj_apply`
* `Papers.arxiv_2603_07501.lovaszGroupObjSet`, `Papers.arxiv_2603_07501.lovaszGroupObjSet_def`,
  `Papers.arxiv_2603_07501.mem_lovaszGroupObjSet_iff`
* `Papers.arxiv_2603_07501.lovaszTheta_le_lovaszGroupObj`,
  `Papers.arxiv_2603_07501.exists_lovaszGroupFeasible_eq_lovaszTheta`,
  `Papers.arxiv_2603_07501.isLeast_lovaszGroupObjSet`,
  `Papers.arxiv_2603_07501.indepNum_le_sInf_lovaszGroupObjSet_eq_lovaszTheta`
* `Papers.arxiv_2603_07501.lovaszGroupFeasible_singular_top_and_not_bot_fin_two`,
  `Papers.arxiv_2603_07501.lovaszGroupFeasible_one_bot_fin_two`,
  `Papers.arxiv_2603_07501.not_exists_lovaszGroupFeasible_proj_fin_two`,
  `Papers.arxiv_2603_07501.zero_notMem_lovaszGroupObjSet_fin_two`,
  `Papers.arxiv_2603_07501.groupInverse_witnesses_fin_two`

## Source correspondence

* `Unified_bounds_for_the_independence_number_of_graphs.tex`:
  * Section 2.1, Lemma `\label{Shannon}` (lines 153--158):
    `Papers.arxiv_2603_07501.lovasz_sandwich`.
  * Section 2.1, group inverse definition, Ben-Israel--Greville rank criterion, and uniqueness
    (line 160): `Papers.arxiv_2603_07501.groupInverse_iff`,
    `Papers.arxiv_2603_07501.isGroupInvertible_iff_rank_eq_rank_sq`,
    `Papers.arxiv_2603_07501.eq_of_groupInverse`.
  * Section 2.1, Lemma `\label{zhou1}` (lines 161--171):
    `Papers.arxiv_2603_07501.LovaszGroupFeasible`,
    `Papers.arxiv_2603_07501.lovaszGroupFeasible_def`,
    `Papers.arxiv_2603_07501.lovaszGroupFeasible_iff`,
    `Papers.arxiv_2603_07501.lovaszGroupObj`,
    `Papers.arxiv_2603_07501.lovaszGroupObj_def`,
    `Papers.arxiv_2603_07501.lovaszGroupObj_apply`,
    `Papers.arxiv_2603_07501.lovaszGroupObjSet`,
    `Papers.arxiv_2603_07501.lovaszGroupObjSet_def`,
    `Papers.arxiv_2603_07501.mem_lovaszGroupObjSet_iff`,
    `Papers.arxiv_2603_07501.lovaszTheta_le_lovaszGroupObj`,
    `Papers.arxiv_2603_07501.exists_lovaszGroupFeasible_eq_lovaszTheta`,
    `Papers.arxiv_2603_07501.isLeast_lovaszGroupObjSet`,
    `Papers.arxiv_2603_07501.indepNum_le_sInf_lovaszGroupObjSet_eq_lovaszTheta`.
  * Concrete `Fin 2` non-vacuity and separation witnesses:
    `Papers.arxiv_2603_07501.lovaszGroupFeasible_singular_top_and_not_bot_fin_two`,
    `Papers.arxiv_2603_07501.lovaszGroupFeasible_one_bot_fin_two`,
    `Papers.arxiv_2603_07501.not_exists_lovaszGroupFeasible_proj_fin_two`,
    `Papers.arxiv_2603_07501.zero_notMem_lovaszGroupObjSet_fin_two`,
    `Papers.arxiv_2603_07501.groupInverse_witnesses_fin_two`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2603_07501

/-! ### 1. Lovász's Shannon Capacity Sandwich -/

/-- **Lovász's Shannon capacity sandwich**: for any finite simple graph `G`, the independence
number, Shannon zero-error capacity, and Lovász $\vartheta$-number satisfy
`(G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta`. -/
theorem lovasz_sandwich {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ G.lovaszTheta :=
  G.indepNum_le_shannonCapacity_and_le_lovaszTheta

/-! ### 2. Matrix Group Inverse Characterization, Rank Criterion, and Uniqueness -/

section GroupInverse

/-- **Three-equation characterization of the matrix group inverse**: over any semiring `R`, a
square matrix `X` is an index-`1` Drazin inverse (group inverse) of `M` if and only if
`M * X * M = M`, `X * M * X = X`, and `M * X = X * M`. -/
theorem groupInverse_iff {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    {M X : Matrix n n R} :
    IsDrazinInverseOf M X 1 ↔ M * X * M = M ∧ X * M * X = X ∧ M * X = X * M :=
  Matrix.isDrazinInverseOf_one_iff_mul_and_comm

/-- **Ben-Israel--Greville rank criterion**: over any field `K`, a square matrix `M` admits a group
inverse if and only if `M.rank = (M * M).rank`. -/
theorem isGroupInvertible_iff_rank_eq_rank_sq {n K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) :
    IsGroupInvertible M ↔ M.rank = (M * M).rank :=
  Matrix.isGroupInvertible_iff_rank_eq_rank_sq

/-- **Uniqueness of the matrix group inverse**: over any semiring `R`, any two group inverses `X`
and `Y` of `M` are equal. -/
theorem eq_of_groupInverse {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    {M X Y : Matrix n n R} (hX : IsDrazinInverseOf M X 1) (hY : IsDrazinInverseOf M Y 1) :
    X = Y :=
  hX.unique hY

end GroupInverse

/-! ### 3. Zhou's Group-Inverse Characterization of the Lovász $\vartheta$-Number -/

section ZhouCharacterization

/-- Feasibility predicate $\mathcal{M}(G)$ for Zhou's group-inverse variational characterization of
`G.lovaszTheta`: a real matrix `M` indexed by `V` is positive semidefinite and vanishes on distinct
nonadjacent vertices of `G`, and `x` is a nowhere-vanishing vector in the column space
`Set.range M.mulVec`. -/
def LovaszGroupFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Matrix V V ℝ)
    (x : V → ℝ) : Prop :=
  M.PosSemidef ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧
    x ∈ Set.range M.mulVec ∧ (∀ u : V, x u ≠ 0)

/-- Definitional unfolding of `LovaszGroupFeasible`. -/
lemma lovaszGroupFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Matrix V V ℝ)
    (x : V → ℝ) :
    LovaszGroupFeasible G M x =
      (M.PosSemidef ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧
        x ∈ Set.range M.mulVec ∧ (∀ u : V, x u ≠ 0)) :=
  rfl

/-- Characterization of `LovaszGroupFeasible`. -/
@[simp, grind =]
theorem lovaszGroupFeasible_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {M : Matrix V V ℝ}
    {x : V → ℝ} :
    LovaszGroupFeasible G M x ↔
      M.PosSemidef ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0) ∧
        x ∈ Set.range M.mulVec ∧ (∀ u : V, x u ≠ 0) :=
  Iff.rfl

/-- Objective functional $(x^\top M^\# x) \max_{u \in V} (M_{uu} / x_u^2)$ in Zhou's group-inverse
variational characterization of `G.lovaszTheta`. -/
noncomputable def lovaszGroupObj {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
    Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / x u ^ 2)

/-- Definitional unfolding of `lovaszGroupObj`. -/
lemma lovaszGroupObj_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) (x : V → ℝ) :
    lovaszGroupObj M x =
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / x u ^ 2) :=
  rfl

/-- Evaluation formula for `lovaszGroupObj`. -/
@[simp, grind =]
theorem lovaszGroupObj_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℝ) (x : V → ℝ) :
    lovaszGroupObj M x =
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / x u ^ 2) :=
  rfl

/-- Set of objective values
$\{ (x^\top M^\# x) \max_u (M_{uu} / x_u^2) : (M, x) \in \mathcal{M}(G) \}$ attained by feasible
matrix-vector pairs `(M, x)` on a nonempty finite simple graph `G`. -/
def lovaszGroupObjSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : Set ℝ :=
  {r : ℝ | ∃ M x, LovaszGroupFeasible G M x ∧ lovaszGroupObj M x = r}

/-- Definitional unfolding of `lovaszGroupObjSet`. -/
lemma lovaszGroupObjSet_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    lovaszGroupObjSet G = {r : ℝ | ∃ M x, LovaszGroupFeasible G M x ∧ lovaszGroupObj M x = r} :=
  rfl

/-- Membership characterization for `lovaszGroupObjSet`. -/
@[simp, grind =]
theorem mem_lovaszGroupObjSet_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {r : ℝ} :
    r ∈ lovaszGroupObjSet G ↔ ∃ M x, LovaszGroupFeasible G M x ∧ lovaszGroupObj M x = r :=
  Iff.rfl

/-- **Zhou's group-inverse upper bound on `lovaszTheta`**: for every nonempty finite simple graph
`G` and every feasible pair `(M, x)` satisfying `LovaszGroupFeasible G M x`,
`G.lovaszTheta ≤ lovaszGroupObj M x`. -/
theorem lovaszTheta_le_lovaszGroupObj {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} {x : V → ℝ} (h : LovaszGroupFeasible G M x) :
    G.lovaszTheta ≤ lovaszGroupObj M x := by
  rcases h with ⟨hM, hoff, hrange, hx0⟩
  let D : Matrix V V ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹)
  let q : ℝ := x ⬝ᵥ (drazinInverse M *ᵥ x)
  have hq_nn : 0 ≤ q := hM.dotProduct_drazinInverse_mulVec_nonneg x
  have hpsd : (q • (D * M * D) - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef :=
    hM.smul_diagonal_inv_mul_sub_ones_of_mem_range hrange hx0
  have hDMD : ∀ u v : V, (D * M * D) u v = (x u)⁻¹ * M u v * (x v)⁻¹ := fun u v ↦ by
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := q • (D * M * D)) ?_ ?_ hpsd
  · intro u
    have hdiag_u : (q • (D * M * D)) u u = q * (M u u / x u ^ 2) := by
      rw [Matrix.smul_apply, smul_eq_mul, hDMD u u]
      ring
    rw [hdiag_u, lovaszGroupObj_apply]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun w : V ↦ M w w / x w ^ 2) (Finset.mem_univ u)) hq_nn
  · intro u v huv hna
    rw [Matrix.smul_apply, smul_eq_mul, hDMD u v, hoff u v huv hna, mul_zero, zero_mul, mul_zero]

/-- **Attainment in Zhou's group-inverse characterization of `lovaszTheta`**: for every nonempty
finite simple graph `G`, there exists a feasible pair `(M, x)` satisfying
`LovaszGroupFeasible G M x` and `lovaszGroupObj M x = G.lovaszTheta`. -/
theorem exists_lovaszGroupFeasible_eq_lovaszTheta {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    ∃ M x, LovaszGroupFeasible G M x ∧ lovaszGroupObj M x = G.lovaszTheta := by
  obtain ⟨d, u, c, hu, hc, hcu, hsup⟩ := G.exists_isOrthonormalRep_eq_lovaszTheta
  let U : Matrix (Fin d) V ℝ := Matrix.of fun k i ↦ u i k
  let M : Matrix V V ℝ := Uᴴ * U
  let x : V → ℝ := fun i ↦ inner ℝ c (u i)
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U
  have hM_entry : ∀ i j : V, M i j = inner ℝ (u i) (u j) := fun i j ↦ by
    simp only [M, U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let L : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Fintype.linearCombination ℝ u
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range L
  let w₀ : EuclideanSpace ℝ (Fin d) := W.starProjection c
  have hw₀_mem : w₀ ∈ W := W.starProjection_apply_mem c
  have ⟨y, hy⟩ : ∃ y : V → ℝ, L y = w₀ := hw₀_mem
  have hu_mem : ∀ i : V, u i ∈ W := fun i ↦
    ⟨Pi.single i 1, Fintype.linearCombination_apply_single ℝ u i 1 |>.trans (one_smul ℝ (u i))⟩
  have hcw₀_orth : ∀ w ∈ W, inner ℝ (c - w₀) w = 0 := fun w hw ↦
    W.starProjection_inner_eq_zero c w hw
  have hx_w₀ : ∀ i : V, x i = inner ℝ w₀ (u i) := fun i ↦ by
    have h0 := hcw₀_orth (u i) (hu_mem i)
    rw [inner_sub_left, sub_eq_zero] at h0
    simpa only [x, real_inner_comm] using h0
  have hMy : M *ᵥ y = x := by
    ext i
    rw [hx_w₀ i, ← hy]
    simp only [L, Fintype.linearCombination_apply, sum_inner, inner_smul_left, starRingEnd_apply,
      star_trivial, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_entry i j, real_inner_comm (u j) (u i), mul_comm]
  have hfeas : LovaszGroupFeasible G M x := by
    refine ⟨hM_psd, fun i j hij hna ↦ ?_, ⟨y, hMy⟩, hcu⟩
    rw [hM_entry i j, hu.2 i j hij hna]
  refine ⟨M, x, hfeas, le_antisymm ?_ (lovaszTheta_le_lovaszGroupObj hfeas)⟩
  have hquad : x ⬝ᵥ (drazinInverse M *ᵥ x) = ‖w₀‖ ^ 2 := by
    calc x ⬝ᵥ (drazinInverse M *ᵥ x)
        = y ⬝ᵥ x := by rw [hM_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hMy.symm, hMy]
      _ = ∑ i : V, y i * inner ℝ w₀ (u i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hx_w₀ i]
      _ = inner ℝ w₀ (L y) := by
          simp only [L, Fintype.linearCombination_apply, inner_sum, inner_smul_right]
      _ = ‖w₀‖ ^ 2 := by rw [hy, real_inner_self_eq_norm_sq]
  have hw₀_le : ‖w₀‖ ^ 2 ≤ 1 := by
    have horth : inner ℝ w₀ (c - w₀) = 0 := by
      rw [real_inner_comm]
      exact hcw₀_orth w₀ hw₀_mem
    have hpyth : ‖c‖ ^ 2 = ‖w₀‖ ^ 2 + ‖c - w₀‖ ^ 2 := by
      have hdecomp : c = w₀ + (c - w₀) := (add_sub_cancel w₀ c).symm
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    rw [hc, one_pow] at hpyth
    linarith [sq_nonneg ‖c - w₀‖]
  have hsup_eq :
      Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ M i i / x i ^ 2) = G.lovaszTheta := by
    have hdiag : ∀ i : V, M i i = 1 := fun i ↦ by
      rw [hM_entry i i, real_inner_self_eq_norm_sq, hu.1 i, one_pow]
    simpa only [hdiag, x] using hsup
  rw [lovaszGroupObj_apply, hquad, hsup_eq]
  have hθ_nn : 0 ≤ G.lovaszTheta := zero_le_one.trans G.one_le_lovaszTheta
  nlinarith

/-- `G.lovaszTheta` is the least element of `lovaszGroupObjSet G`. -/
theorem isLeast_lovaszGroupObjSet {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    IsLeast (lovaszGroupObjSet G) G.lovaszTheta :=
  ⟨exists_lovaszGroupFeasible_eq_lovaszTheta G,
    fun _ ⟨_, _, hfeas, hr⟩ ↦ hr ▸ lovaszTheta_le_lovaszGroupObj hfeas⟩

/-- **Zhou's independence-number bound and variational formula**: for every nonempty finite simple
graph `G`, `(G.indepNum : ℝ) ≤ sInf (lovaszGroupObjSet G)` and
`sInf (lovaszGroupObjSet G) = G.lovaszTheta`. -/
theorem indepNum_le_sInf_lovaszGroupObjSet_eq_lovaszTheta {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ sInf (lovaszGroupObjSet G) ∧
      sInf (lovaszGroupObjSet G) = G.lovaszTheta := by
  have hsInf : sInf (lovaszGroupObjSet G) = G.lovaszTheta :=
    (isLeast_lovaszGroupObjSet G).csInf_eq
  exact ⟨hsInf.symm ▸ G.indepNum_le_lovaszTheta, hsInf⟩

end ZhouCharacterization

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `LovaszGroupFeasible` on `Fin 2` with a singular rank-`1`
matrix: the all-ones matrix `J = Matrix.of (fun _ _ ↦ 1)` and `x = fun _ ↦ 2` form a feasible pair
for `⊤ : SimpleGraph (Fin 2)` achieving `lovaszGroupObj J x = 1 = (⊤).lovaszTheta`, while failing
`LovaszGroupFeasible` for `⊥ : SimpleGraph (Fin 2)`. -/
theorem lovaszGroupFeasible_singular_top_and_not_bot_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ 1)
    let x : Fin 2 → ℝ := fun _ ↦ 2
    J.det = 0 ∧ LovaszGroupFeasible (⊤ : SimpleGraph (Fin 2)) J x ∧
      lovaszGroupObj J x = 1 ∧ ¬ LovaszGroupFeasible (⊥ : SimpleGraph (Fin 2)) J x := by
  intro J x
  have hJ_det : J.det = 0 := by simp [J, Matrix.det_fin_two]
  have hJ_psd : J.PosSemidef := by
    have hJ_eq : J = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext; simp [J, Matrix.vecMulVec_apply]
    rw [hJ_eq]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 ↦ (1 : ℝ))
  have hJ_ones : J *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = x := by
    ext i; fin_cases i <;> simp [J, x, Matrix.mulVec, dotProduct]
  have hfeas_top : LovaszGroupFeasible (⊤ : SimpleGraph (Fin 2)) J x :=
    ⟨hJ_psd, fun _ _ huv hna ↦ False.elim (hna huv), ⟨fun _ ↦ 1, hJ_ones⟩, fun _ ↦ by norm_num [x]⟩
  have hobj : lovaszGroupObj J x = 1 := by
    have hq : x ⬝ᵥ (drazinInverse J *ᵥ x) = 4 := by
      rw [hJ_psd.dotProduct_drazinInverse_mulVec_of_mulVec_eq hJ_ones.symm, hJ_ones]
      simp [x, dotProduct]
      norm_num
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 2 ↦ J u u / x u ^ 2) = 1 / 4 := by
      have hconst : ∀ u : Fin 2, J u u / x u ^ 2 = 1 / 4 := fun u ↦ by norm_num [J, x]
      refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hconst u).le) ?_
      exact (hconst 0).symm.trans_le
        (Finset.le_sup' (fun u : Fin 2 ↦ J u u / x u ^ 2) (Finset.mem_univ 0))
    rw [lovaszGroupObj_apply, hq, hsup]
    norm_num
  have hnot_bot : ¬ LovaszGroupFeasible (⊥ : SimpleGraph (Fin 2)) J x := fun hbot ↦ by
    have h01 := hbot.2.1 0 1 (by decide) (by simp)
    simp [J] at h01
  exact ⟨hJ_det, hfeas_top, hobj, hnot_bot⟩

/-- Positive witness on `⊥ : SimpleGraph (Fin 2)`: `(1, fun _ ↦ 1)` satisfies
`LovaszGroupFeasible (⊥ : SimpleGraph (Fin 2)) 1 (fun _ ↦ 1)` with objective value `2`, which
belongs to `lovaszGroupObjSet (⊥ : SimpleGraph (Fin 2))`. -/
theorem lovaszGroupFeasible_one_bot_fin_two :
    LovaszGroupFeasible (⊥ : SimpleGraph (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ∧
      lovaszGroupObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) = 2 ∧
      (2 : ℝ) ∈ lovaszGroupObjSet (⊥ : SimpleGraph (Fin 2)) := by
  have hfeas :
      LovaszGroupFeasible (⊥ : SimpleGraph (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) := by
    refine ⟨Matrix.PosSemidef.one, fun u v huv _ ↦ by simp [huv], ⟨fun _ ↦ 1, by simp⟩,
      fun _ ↦ one_ne_zero⟩
  have hobj : lovaszGroupObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) = 2 := by
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
          (fun u : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) u u / (1 : ℝ) ^ 2) = 1 := by
      have hconst : ∀ u : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) u u / (1 : ℝ) ^ 2 = 1 :=
        fun u ↦ by simp
      refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hconst u).le) ?_
      exact (hconst 0).symm.trans_le
        (Finset.le_sup'
          (fun u : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) u u / (1 : ℝ) ^ 2) (Finset.mem_univ 0))
    rw [lovaszGroupObj_apply, drazinInverse_one, Matrix.one_mulVec, hsup]
    simp [dotProduct]
  exact ⟨hfeas, hobj, ⟨1, fun _ ↦ 1, hfeas, hobj⟩⟩

/-- Negative column-space witness on `Fin 2`: the positive-semidefinite coordinate projection
`Matrix.diagonal ![1, 0]` admits no vector `x` satisfying `LovaszGroupFeasible G P x` for any
graph `G : SimpleGraph (Fin 2)`, because every vector in its column space vanishes at `1`. -/
theorem not_exists_lovaszGroupFeasible_proj_fin_two (G : SimpleGraph (Fin 2)) :
    ¬ ∃ x : Fin 2 → ℝ, LovaszGroupFeasible G (Matrix.diagonal ![1, (0 : ℝ)]) x := by
  rintro ⟨x, _, _, ⟨y, hy⟩, hx0⟩
  have hx1 : x 1 = 0 := by
    rw [← hy]
    simp [Matrix.mulVec_diagonal]
  exact hx0 1 hx1

/-- Negative membership witness for `lovaszGroupObjSet` on `Fin 2`: `0 ∉ lovaszGroupObjSet G` for
every simple graph `G` on `Fin 2`. -/
theorem zero_notMem_lovaszGroupObjSet_fin_two (G : SimpleGraph (Fin 2)) :
    (0 : ℝ) ∉ lovaszGroupObjSet G := by
  intro h0
  have hle : G.lovaszTheta ≤ 0 := (isLeast_lovaszGroupObjSet G).2 h0
  linarith [G.one_le_lovaszTheta]

/-- Positive and negative `Fin 2` witnesses for matrix group invertibility and the rank criterion
over `ℝ`. -/
theorem groupInverse_witnesses_fin_two :
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsGroupInvertible P ∧ ¬ IsUnit P ∧ P.rank = (P * P).rank) ∧
    (∃ N : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ IsGroupInvertible N ∧ N.rank ≠ (N * N).rank) := by
  obtain ⟨⟨P, hP, hPunit⟩, ⟨N, hN⟩⟩ :=
    Matrix.exists_isGroupInvertible_and_not_isGroupInvertible_fin_two (K := ℝ)
  exact ⟨⟨P, hP, hPunit, (isGroupInvertible_iff_rank_eq_rank_sq P).mp hP⟩,
    ⟨N, hN, mt (isGroupInvertible_iff_rank_eq_rank_sq N).mpr hN⟩⟩

end Witnesses

end Papers.arxiv_2603_07501
