/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Token Configurations, Unweighted Token Graphs, and Weighted Token Matrices

Formalizes the Section 1–2 graph and matrix setup of `arXiv:2609.25037v1`
(`main.tex`) inside `namespace Papers.arxiv_2609_25037`:
unweighted $k$-token graphs $F_k(G)$ (`tokenGraph`), the canonical isomorphisms $F_1(G) \simeq G$
and $F_k(G) \simeq F_{n-k}(G)$, and the weighted adjacency, degree, signless-Laplacian, and
Laplacian matrices $A_k, D_k, Q(F_k(G)), L(F_k(G))$ together with their `simpleGraphWeight`
bridges to `SimpleGraph.adjMatrix`, `SimpleGraph.degMatrix`, and `SimpleGraph.signlessLapMatrix`.

## Main declarations

- **Token configurations & unweighted token graphs**: `TokenConfig`, `card_tokenConfig`,
  `nonempty_tokenConfig`, `subsingleton_tokenConfig_zero`, `subsingleton_tokenConfig_card`,
  `tokenGraph`, `tokenGraph_adj`, `tokenGraphOneIso`, `tokenGraphComplIso`.
- **Weighted token matrices**: `isGraphWeight_of_finite`, `edgeSetWeight`, `edgeSetWeight_pair`,
  `tokenAdjMatrix`, `tokenAdjMatrix_simpleGraphWeight`, `tokenDeg`, `tokenDeg_eq_sum_compl`,
  `sum_tokenAdjMatrix_row`, `tokenDeg_nonneg`, `tokenDegMatrix`, `tokenDegMatrix_simpleGraphWeight`,
  `tokenSignlessLapMatrix`, `tokenSignlessLapMatrix_simpleGraphWeight`, `tokenLapMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.25037v1`):
Section 1 (lines 69–78, `F_1(G) \cong G`, `F_k(G) \cong F_{n-k}(G)`, `eq:minus-one`),
Section 2 (`eq:weighted-adjacency`, `eq:weighted-degree`).

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph WeightedGraph
open scoped Matrix symmDiff

namespace Papers.arxiv_2609_25037

/-! ### 1. Token Configurations and Unweighted Token Graphs -/

section TokenConfig

variable {V : Type*}

/-- A configuration of `k` indistinguishable tokens on `V`, modeled as a `k`-element subset. -/
abbrev TokenConfig (V : Type*) (k : ℕ) : Type _ := {S : Finset V // S.card = k}

/-- Extensionality characterization for `TokenConfig`. -/
theorem tokenConfig_ext_iff {k : ℕ} {S T : TokenConfig V k} : S = T ↔ S.1 = T.1 :=
  Subtype.ext_iff

/-- The number of `k`-token configurations on `V` is `(Fintype.card V).choose k`. -/
theorem card_tokenConfig [Fintype V] (k : ℕ) :
    Fintype.card (TokenConfig V k) = (Fintype.card V).choose k := by
  classical
  have he : TokenConfig V k ≃ (Finset.univ : Finset V).powersetCard k :=
    ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
     fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Whenever `k ≤ Fintype.card V`, `TokenConfig V k` is nonempty. -/
theorem nonempty_tokenConfig [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    Nonempty (TokenConfig V k) := by
  rw [← Fintype.card_pos_iff, card_tokenConfig]; exact Nat.choose_pos hk

/-- On any vertex type `V`, `TokenConfig V 0` is a subsingleton. -/
theorem subsingleton_tokenConfig_zero (V : Type*) : Subsingleton (TokenConfig V 0) :=
  ⟨fun S T ↦ Subtype.ext ((Finset.card_eq_zero.mp S.2).trans (Finset.card_eq_zero.mp T.2).symm)⟩

/-- On any finite vertex type `V`, `TokenConfig V (Fintype.card V)` is a subsingleton. -/
theorem subsingleton_tokenConfig_card [Fintype V] :
    Subsingleton (TokenConfig V (Fintype.card V)) :=
  ⟨fun S T ↦ Subtype.ext
    ((Finset.eq_univ_of_card S.1 S.2).trans (Finset.eq_univ_of_card T.1 T.2).symm)⟩

end TokenConfig

section TokenGraph

variable {V : Type*}

/-- The unweighted `k`-token graph `F_k(G)` on `TokenConfig V k`. -/
def tokenGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph (TokenConfig V k) where
  Adj S T := ∃ i j : V, i ≠ j ∧ (∀ x : V, (x ∈ S.1 ↔ x ∉ T.1) ↔ (x = i ∨ x = j)) ∧ G.Adj i j
  symm := ⟨fun _ _ ⟨i, j, hij, hsd, hadj⟩ ↦
    ⟨i, j, hij, fun x ↦ by have := hsd x; tauto, hadj⟩⟩
  loopless := ⟨fun _ ⟨i, _, _, hsd, _⟩ ↦ by have := hsd i; tauto⟩

/-- Definitional symmetric-difference characterization of adjacency in `tokenGraph G k`. -/
theorem tokenGraph_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (S T : TokenConfig V k) :
    (tokenGraph G k).Adj S T =
      (∃ i j : V, i ≠ j ∧ symmDiff S.1 T.1 = {i, j} ∧ G.Adj i j) := by
  have heq : ∀ i j : V,
      (∀ x : V, (x ∈ S.1 ↔ x ∉ T.1) ↔ (x = i ∨ x = j)) ↔ symmDiff S.1 T.1 = {i, j} := fun i j ↦ by
    rw [Finset.ext_iff]; refine forall_congr' fun x ↦ ?_
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]; tauto
  exact propext (exists₂_congr fun i j ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ heq i j)

/-- Two `k`-token configurations are adjacent in `F_k(G)` iff their symmetric difference is an
edge `{i, j}` of `G`. -/
@[simp, grind =]
theorem tokenGraph_adj [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (S T : TokenConfig V k) :
    (tokenGraph G k).Adj S T ↔ ∃ i j : V, i ≠ j ∧ symmDiff S.1 T.1 = {i, j} ∧ G.Adj i j := by
  rw [tokenGraph_def]

/-- Decidability of adjacency in `tokenGraph`. -/
instance instDecidableRelTokenGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : DecidableRel (tokenGraph G k).Adj :=
  fun S T ↦ decidable_of_iff (∃ i j : V, i ≠ j ∧ symmDiff S.1 T.1 = {i, j} ∧ G.Adj i j)
    (tokenGraph_adj G k S T).symm

/-- Canonical graph isomorphism `F_1(G) ≃g G`. -/
noncomputable def tokenGraphOneIso (G : SimpleGraph V) : tokenGraph G 1 ≃g G where
  toFun S := (Finset.card_eq_one.mp S.2).choose
  invFun v := ⟨{v}, Finset.card_singleton v⟩
  left_inv S := Subtype.ext (Finset.card_eq_one.mp S.2).choose_spec.symm
  right_inv v := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  map_rel_iff' {S T} := by
    classical
    obtain ⟨u, hS⟩ : ∃ u, S.1 = {u} ∧ u = (Finset.card_eq_one.mp S.2).choose :=
      ⟨_, (Finset.card_eq_one.mp S.2).choose_spec, rfl⟩
    obtain ⟨v, hT⟩ : ∃ v, T.1 = {v} ∧ v = (Finset.card_eq_one.mp T.2).choose :=
      ⟨_, (Finset.card_eq_one.mp T.2).choose_spec, rfl⟩
    change G.Adj ((Finset.card_eq_one.mp S.2).choose) ((Finset.card_eq_one.mp T.2).choose) ↔
      (tokenGraph G 1).Adj S T
    rw [← hS.2, ← hT.2, tokenGraph_adj]
    constructor
    · intro hadj
      have huv : u ≠ v := G.ne_of_adj hadj
      refine ⟨u, v, huv, ?_, hadj⟩
      ext x; rw [hS.1, hT.1]; simp only [Finset.mem_symmDiff, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hx : x = u <;> simp [hx, huv]
    · rintro ⟨i, j, _, hsd, hadj⟩
      have huv : u ≠ v := by
        rintro rfl
        have h1 : i ∈ symmDiff S.1 T.1 := hsd ▸ Finset.mem_insert_self i {j}
        rw [hS.1, hT.1, symmDiff_self, Finset.bot_eq_empty] at h1; exact Finset.notMem_empty i h1
      have hsd_uv : symmDiff S.1 T.1 = {u, v} := by
        ext x; rw [hS.1, hT.1]; simp only [Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hx : x = u <;> simp [hx, huv]
      have hpair : ({u, v} : Finset V) = {i, j} := hsd_uv.symm.trans hsd
      have hu_m : u ∈ ({i, j} : Finset V) := hpair ▸ Finset.mem_insert_self u {v}
      have hv_m : v ∈ ({i, j} : Finset V) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_m hv_m
      rcases hu_m with rfl | rfl <;> rcases hv_m with rfl | rfl <;>
        first | exact absurd rfl huv | exact hadj | exact hadj.symm

@[simp]
theorem tokenGraphOneIso_symm_apply (G : SimpleGraph V) (v : V) :
    (tokenGraphOneIso G).symm v = ⟨{v}, Finset.card_singleton v⟩ := rfl

@[simp]
theorem tokenGraphOneIso_apply_singleton (G : SimpleGraph V) (v : V) :
    tokenGraphOneIso G ⟨{v}, Finset.card_singleton v⟩ = v :=
  (tokenGraphOneIso G).apply_symm_apply v

/-- Canonical complement graph isomorphism `F_k(G) ≃g F_{n - k}(G)` (`S ↦ Finset.univ \ S`). -/
noncomputable def tokenGraphComplIso [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    tokenGraph G k ≃g tokenGraph G (Fintype.card V - k) := by
  classical
  exact
    { toFun := fun S ↦ ⟨Finset.univ \ S.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, S.2]⟩
      invFun := fun T ↦ ⟨Finset.univ \ T.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, T.2]; omega⟩
      left_inv := fun S ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _))
      right_inv := fun T ↦ Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.subset_univ _))
      map_rel_iff' := fun {S T} ↦ by
        simp only [Equiv.coe_fn_mk, tokenGraph]
        refine exists₂_congr fun i j ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
        refine forall_congr' fun x ↦ ?_; simp [Finset.mem_sdiff]; tauto }

@[simp]
theorem tokenGraphComplIso_apply_val [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (S : TokenConfig V k) :
    (tokenGraphComplIso G hk S).1 = Finset.univ \ S.1 := by ext x; simp [tokenGraphComplIso]

@[simp]
theorem tokenGraphComplIso_symm_apply_val [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (T : TokenConfig V (Fintype.card V - k)) :
    ((tokenGraphComplIso G hk).symm T).1 = Finset.univ \ T.1 := by
  ext x; simp [tokenGraphComplIso]

end TokenGraph

/-! ### 2. Weighted Edge Weights and Token Matrices -/

section WeightsAndPairs

variable {V : Type*}

/-- On a finite vertex type `V`, every nonnegative, symmetric, zero-diagonal weight `w` satisfies
`WeightedGraph.IsGraphWeight w`. -/
theorem isGraphWeight_of_finite [Finite V] {w : V → V → ℝ} (hnn : ∀ x y, 0 ≤ w x y)
    (hsym : ∀ x y, w x y = w y x) (hdiag : ∀ x, w x x = 0) : IsGraphWeight w :=
  (isGraphWeight_iff w).mpr ⟨hnn, hsym, hdiag, fun _ ↦ Summable.of_finite⟩

/-- Unordered edge weight `(1 / 2) * ∑ x ∈ e, ∑ y ∈ e, w x y`. -/
noncomputable def edgeSetWeight (w : V → V → ℝ) (e : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ e, ∑ y ∈ e, w x y

theorem edgeSetWeight_def (w : V → V → ℝ) (e : Finset V) :
    edgeSetWeight w e = (1 / 2 : ℝ) * ∑ x ∈ e, ∑ y ∈ e, w x y := rfl

/-- Unordered edge weights of a graph weight are nonnegative. -/
theorem edgeSetWeight_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) (e : Finset V) :
    0 ≤ edgeSetWeight w e :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hw.nonneg x y)

/-- On an unordered pair `{i, j}` with `i ≠ j`, `edgeSetWeight w {i, j} = w i j`. -/
theorem edgeSetWeight_pair [DecidableEq V] {w : V → V → ℝ} (hw : IsGraphWeight w) {i j : V}
    (hij : i ≠ j) : edgeSetWeight w {i, j} = w i j := by
  rw [edgeSetWeight_def, Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij,
    hw.diag i, hw.diag j, hw.symm j i]; ring

end WeightsAndPairs

section SymmDiffHelpers

variable {V : Type*} [DecidableEq V]

private lemma exists_sdiff_pair_of_symmDiff_card_two {S T : Finset V} (hST : S.card = T.card)
    (hsd : (symmDiff S T).card = 2) :
    ∃ i ∈ S, ∃ j ∈ T, i ∉ T ∧ j ∉ S ∧ i ≠ j ∧ symmDiff S T = {i, j} := by
  have hdisj : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have hunion : (S \ T).card + (T \ S).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.symmDiff_def, hsd]
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm] at h2
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : (S \ T).card = 1)
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (by omega : (T \ S).card = 1)
  obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)
  obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.mp (hj_eq ▸ Finset.mem_singleton_self j)
  exact ⟨i, hiS, j, hjT, hiT, hjS, fun h ↦ hjS (h ▸ hiS),
    by rw [Finset.symmDiff_def, hi_eq, hj_eq]; ext; simp⟩

/-- Swapping across a `2`-element edge intersecting `S` at a single vertex preserves cardinality. -/
theorem card_symmDiff_eq_of_inter_one {S e : Finset V} (he : e.card = 2)
    (hinter : (S ∩ e).card = 1) : (symmDiff S e).card = S.card := by
  have hdisj : Disjoint (S \ e) (e \ S) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have hs1 := Finset.card_sdiff_add_card_inter S e
  have hs2 := Finset.card_sdiff_add_card_inter e S; rw [Finset.inter_comm e S] at hs2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]; omega

/-- If two equal-cardinality sets satisfy `T = symmDiff S e` with `|e| = 2`, then `|S ∩ e| = 1`. -/
theorem inter_card_eq_one_of_symmDiff_eq {S T e : Finset V} (hST : S.card = T.card)
    (he : e.card = 2) (hT : T = symmDiff S e) : (S ∩ e).card = 1 := by
  have hdisj : Disjoint (S \ e) (e \ S) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1
  have hs1 := Finset.card_sdiff_add_card_inter S e
  have hs2 := Finset.card_sdiff_add_card_inter e S; rw [Finset.inter_comm e S] at hs2
  have hcard : T.card = (S \ e).card + (e \ S).card := by
    rw [hT, Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  omega

end SymmDiffHelpers

section TokenMatrices

variable {V : Type*}

/-- The weighted adjacency matrix `A_k` of the `k`-token graph on `V`. -/
noncomputable def tokenAdjMatrix (w : V → V → ℝ) (k : ℕ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := by
  classical exact Matrix.of fun S T ↦
    if (symmDiff S.1 T.1).card = 2 then edgeSetWeight w (symmDiff S.1 T.1) else 0

theorem tokenAdjMatrix_def (w : V → V → ℝ) (k : ℕ) :
    tokenAdjMatrix w k = by
      classical exact Matrix.of fun S T ↦
        if (symmDiff S.1 T.1).card = 2 then edgeSetWeight w (symmDiff S.1 T.1) else 0 := rfl

/-- Entry formula for `tokenAdjMatrix w k S T`. -/
theorem tokenAdjMatrix_apply [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (S T : TokenConfig V k) :
    tokenAdjMatrix w k S T =
      if (symmDiff S.1 T.1).card = 2 then edgeSetWeight w (symmDiff S.1 T.1) else 0 := by
  classical rw [tokenAdjMatrix_def, Matrix.of_apply]; convert rfl

/-- When `symmDiff S.1 T.1 = {i, j}` with `i ≠ j`, `tokenAdjMatrix w k S T = w i j`. -/
theorem tokenAdjMatrix_apply_of_symmDiff_pair [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} {S T : TokenConfig V k} {i j : V} (hij : i ≠ j)
    (hsd : symmDiff S.1 T.1 = {i, j}) : tokenAdjMatrix w k S T = w i j := by
  rw [tokenAdjMatrix_apply, hsd, Finset.card_pair hij]; simp [edgeSetWeight_pair hw hij]

@[simp, grind =]
theorem tokenAdjMatrix_apply_diag (w : V → V → ℝ) (k : ℕ) (S : TokenConfig V k) :
    tokenAdjMatrix w k S S = 0 := by
  classical rw [tokenAdjMatrix_apply, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]; simp

/-- `tokenAdjMatrix w k` is symmetric. -/
theorem isSymm_tokenAdjMatrix (w : V → V → ℝ) (k : ℕ) :
    (tokenAdjMatrix w k).IsSymm := by
  classical
  refine Matrix.IsSymm.ext fun S T ↦ ?_
  rw [tokenAdjMatrix_apply, tokenAdjMatrix_apply, symmDiff_comm]

/-- For a graph weight `w`, `tokenAdjMatrix w k` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_tokenAdjMatrix {w : V → V → ℝ} (hw : IsGraphWeight w)
    (k : ℕ) : Matrix.IsEntrywiseNonneg (tokenAdjMatrix w k) := by
  classical
  intro S T; rw [tokenAdjMatrix_apply]; split_ifs
  · exact edgeSetWeight_nonneg hw _
  · exact le_rfl

/-- Bridge `tokenAdjMatrix (simpleGraphWeight G) k = (tokenGraph G k).adjMatrix ℝ`. -/
theorem tokenAdjMatrix_simpleGraphWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    tokenAdjMatrix (simpleGraphWeight G) k = (tokenGraph G k).adjMatrix ℝ := by
  have hw := isGraphWeight_simpleGraphWeight G
  ext S T; rw [SimpleGraph.adjMatrix_apply]
  by_cases hadj : (tokenGraph G k).Adj S T
  · obtain ⟨i, j, hij, hsd, hG⟩ := (tokenGraph_adj G k S T).mp hadj
    simp only [hadj, ite_true]
    rw [tokenAdjMatrix_apply_of_symmDiff_pair hw hij hsd, simpleGraphWeight_of_adj hG]
  · simp only [hadj, ite_false]; rw [tokenAdjMatrix_apply]; split_ifs with hcard
    · obtain ⟨i, _, j, _, _, _, hij, hsd⟩ :=
        exists_sdiff_pair_of_symmDiff_card_two (S.2.trans T.2.symm) hcard
      rw [hsd, edgeSetWeight_pair hw hij]
      exact simpleGraphWeight_of_not_adj
        fun hG ↦ hadj ((tokenGraph_adj G k S T).mpr ⟨i, j, hij, hsd, hG⟩)
    · rfl

/-- The weighted degree `d_k(S)` of a `k`-token configuration `S`. -/
noncomputable def tokenDeg [Fintype V] (w : V → V → ℝ) (k : ℕ) (S : TokenConfig V k) : ℝ := by
  classical exact ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
    if (S.1 ∩ e).card = 1 then edgeSetWeight w e else 0

theorem tokenDeg_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (S : TokenConfig V k) :
    tokenDeg w k S = by
      classical exact ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
        if (S.1 ∩ e).card = 1 then edgeSetWeight w e else 0 := rfl

/-- Explicit `DecidableEq`-indexed expansion of `tokenDeg w k S`. -/
theorem tokenDeg_apply [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ)
    (S : TokenConfig V k) :
    tokenDeg w k S = ∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
      if (S.1 ∩ e).card = 1 then edgeSetWeight w e else 0 := by
  classical rw [tokenDeg_def]; convert rfl

/-- Crossing-edge expansion `tokenDeg w k S = ∑ i ∈ S.1, ∑ j ∈ Finset.univ \ S.1, w i j`. -/
theorem tokenDeg_eq_sum_compl [Fintype V] [DecidableEq V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    (k : ℕ) (S : TokenConfig V k) :
    tokenDeg w k S = ∑ i ∈ S.1, ∑ j ∈ Finset.univ \ S.1, w i j := by
  rw [tokenDeg_apply, ← Finset.sum_filter, ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : V × V) _ ↦ {p.1, p.2}) ?_ ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ hp; obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    have hinter : S.1 ∩ {i, j} = {i} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, h⟩ ↦ h.elim id fun h' ↦ absurd (h' ▸ hx) (Finset.mem_sdiff.mp hj).2,
        fun h ↦ ⟨h ▸ hi, Or.inl h⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
        by rw [hinter, Finset.card_singleton]⟩
  · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hpair
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp hp₂
    have hi1_m : i₁ ∈ ({i₂, j₂} : Finset V) := hpair ▸ Finset.mem_insert_self i₁ {j₁}
    have hj1_m : j₁ ∈ ({i₂, j₂} : Finset V) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1_m hj1_m
    exact Prod.ext (hi1_m.resolve_right fun h ↦ (Finset.mem_sdiff.mp hj₂).2 (h ▸ hi₁))
      (hj1_m.resolve_left fun h ↦ (Finset.mem_sdiff.mp hj₁).2 (h ▸ hi₂))
  · intro e he; obtain ⟨he_pow, hinter⟩ := Finset.mem_filter.mp he
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
    have hdiff_c : (e \ S.1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter e S.1
      rw [Finset.inter_comm, hinter, he_card] at h; omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hinter
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hdiff_c
    have hi_in := Finset.mem_inter.mp (hi_eq ▸ Finset.mem_singleton_self i)
    have hj_sd := Finset.mem_sdiff.mp (hj_eq ▸ Finset.mem_singleton_self j)
    refine ⟨(i, j),
      Finset.mem_product.mpr ⟨hi_in.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_sd.2⟩⟩, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hi_in.2) (fun h' ↦ h' ▸ hj_sd.1), fun hx ↦ ?_⟩
    by_cases hxS : x ∈ S.1
    · left; exact Finset.mem_singleton.mp (by rw [← hi_eq]; exact Finset.mem_inter.mpr ⟨hxS, hx⟩)
    · right; exact Finset.mem_singleton.mp (by rw [← hj_eq]; exact Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_sdiff] at hp
    have hij : i ≠ j := fun h ↦ hp.2.2 (h ▸ hp.1)
    exact (edgeSetWeight_pair hw hij).symm

/-- Each row sum of `tokenAdjMatrix w k` equals `tokenDeg w k S`. -/
theorem sum_tokenAdjMatrix_row [Fintype V] (w : V → V → ℝ) (k : ℕ) (S : TokenConfig V k) :
    ∑ T : TokenConfig V k, tokenAdjMatrix w k S T = tokenDeg w k S := by
  classical
  rw [tokenDeg_apply, ← Finset.sum_filter]
  have hfilter : ∑ T : TokenConfig V k, tokenAdjMatrix w k S T =
      ∑ T ∈ Finset.univ.filter (fun T : TokenConfig V k ↦ (symmDiff S.1 T.1).card = 2),
        tokenAdjMatrix w k S T := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hcard : (symmDiff S.1 T.1).card = 2 <;> simp [tokenAdjMatrix_apply, hcard]
  rw [hfilter]
  refine Finset.sum_bij (fun T _ ↦ symmDiff S.1 T.1) ?_ ?_ ?_ ?_
  · intro T hT; have hc := (Finset.mem_filter.mp hT).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
      inter_card_eq_one_of_symmDiff_eq (S.2.trans T.2.symm) hc
        (symmDiff_symmDiff_cancel_left S.1 T.1).symm⟩
  · intro _ _ _ _ h; exact Subtype.ext (by
      have := congrArg (symmDiff S.1) h
      rwa [symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_left] at this)
  · intro e he; obtain ⟨he_pow, hinter⟩ := Finset.mem_filter.mp he
    have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
    refine ⟨⟨symmDiff S.1 e, (card_symmDiff_eq_of_inter_one he2 hinter).trans S.2⟩,
      by simp [he2], by simp⟩
  · intro T hT; simp [tokenAdjMatrix_apply, (Finset.mem_filter.mp hT).2]

/-- Weighted token degrees are nonnegative whenever `w` is a graph weight. -/
theorem tokenDeg_nonneg [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) (k : ℕ)
    (S : TokenConfig V k) : 0 ≤ tokenDeg w k S := by
  classical
  rw [tokenDeg_eq_sum_compl hw]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hw.nonneg _ _

/-- The weighted degree matrix `D_k = diag(d_k(S))`. -/
noncomputable def tokenDegMatrix [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := by
  classical exact Matrix.diagonal (tokenDeg w k)

theorem tokenDegMatrix_def [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenDegMatrix w k = by classical exact Matrix.diagonal (tokenDeg w k) := rfl

@[simp, grind =]
theorem tokenDegMatrix_apply_diag [Fintype V] (w : V → V → ℝ) (k : ℕ) (S : TokenConfig V k) :
    tokenDegMatrix w k S S = tokenDeg w k S := by
  classical rw [tokenDegMatrix_def, Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem tokenDegMatrix_apply_ne [Fintype V] (w : V → V → ℝ) (k : ℕ) {S T : TokenConfig V k}
    (h : S ≠ T) : tokenDegMatrix w k S T = 0 := by
  classical rw [tokenDegMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Bridge `tokenDegMatrix (simpleGraphWeight G) k = (tokenGraph G k).degMatrix ℝ`. -/
theorem tokenDegMatrix_simpleGraphWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    tokenDegMatrix (simpleGraphWeight G) k = (tokenGraph G k).degMatrix ℝ := by
  ext S T; by_cases hST : S = T
  · subst hST
    simp only [tokenDegMatrix_apply_diag, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq]
    rw [← sum_tokenAdjMatrix_row (simpleGraphWeight G) k S, tokenAdjMatrix_simpleGraphWeight G k]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
  · rw [tokenDegMatrix_apply_ne _ k hST]; simp [SimpleGraph.degMatrix, hST]

/-- The weighted signless Laplacian matrix `Q(F_k(G)) = D_k + A_k`. -/
noncomputable def tokenSignlessLapMatrix [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := tokenDegMatrix w k + tokenAdjMatrix w k

theorem tokenSignlessLapMatrix_def [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenSignlessLapMatrix w k = tokenDegMatrix w k + tokenAdjMatrix w k := rfl

/-- Bridge `tokenSignlessLapMatrix (simpleGraphWeight G) k = (tokenGraph G k).signlessLapMatrix ℝ`.
-/
theorem tokenSignlessLapMatrix_simpleGraphWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    tokenSignlessLapMatrix (simpleGraphWeight G) k = (tokenGraph G k).signlessLapMatrix ℝ := by
  rw [tokenSignlessLapMatrix_def, SimpleGraph.signlessLapMatrix_def,
    tokenDegMatrix_simpleGraphWeight, tokenAdjMatrix_simpleGraphWeight]

/-- The weighted Laplacian matrix `L(F_k(G)) = D_k - A_k`. -/
noncomputable def tokenLapMatrix [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    Matrix (TokenConfig V k) (TokenConfig V k) ℝ := tokenDegMatrix w k - tokenAdjMatrix w k

theorem tokenLapMatrix_def [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenLapMatrix w k = tokenDegMatrix w k - tokenAdjMatrix w k := rfl

end TokenMatrices

end Papers.arxiv_2609_25037
