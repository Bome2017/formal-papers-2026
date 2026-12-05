module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import Papers.arxiv_2605_30781.Basic

import Mathlib.Logic.Function.Iterate

/-!
# Bridge and Dumbbell Graphs: Minimal Covers, First Iterates, and Step-3 Permanence

This module formalizes the definitions, minimal vertex-cover classifications, first two NF-iterates,
lower bounds, and step-3 two-block permanence from Section 3 of Bilal Ahmad Rather,
*"The NF-operator and the NF-Numbers of Simplicial Complexes"* (`arXiv:2605.30781v1`). The complete
parameterized NF-orbit for steps $k \ge 4$ and the exact NF-number determination for all bridge and
dumbbell graphs are proved in `Papers.arxiv-2605.30781.DumbbellOrbit`.

## Main declarations

- **Bridge and dumbbell graphs**: `Papers.«arxiv-2605.30781».dumbbellLeftBlock`,
  `Papers.«arxiv-2605.30781».dumbbellRightBlock`, `Papers.«arxiv-2605.30781».bridgeGraph`,
  `Papers.«arxiv-2605.30781».dumbbellGraph`,
  `Papers.«arxiv-2605.30781».bridgeGraphIso`, `Papers.«arxiv-2605.30781».bridgeGraph_iso`,
  `Papers.«arxiv-2605.30781».nfNumber_edgeComplex_bridgeGraph_eq`.
- **Covers and first two NF-iterates**: `Papers.«arxiv-2605.30781».dumbbellCoverSet`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_dumbbellGraph_iff`,
  `Papers.«arxiv-2605.30781».bipMinusBridge`,
  `Papers.«arxiv-2605.30781».nfOperator_edgeComplex_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_bipMinusBridge_iff`,
  `Papers.«arxiv-2605.30781».dumbbellDelta2`,
  `Papers.«arxiv-2605.30781».facetFinset_dumbbellDelta2`,
  `Papers.«arxiv-2605.30781».iterate_two_nfOperator_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».two_le_complexDim_iterate_two_dumbbellGraph`.
- **Lower bounds and step-3 facets**:
  `Papers.«arxiv-2605.30781».not_isComplexIso_nfOperator_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».not_isComplexIso_iterate_dumbbellGraph_of_two_le_complexDim`,
  `Papers.«arxiv-2605.30781».not_isComplexIso_iterate_dumbbellGraph_of_le_two`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_dumbbellDelta2_iff`,
  `Papers.«arxiv-2605.30781».mem_facetFinset_iterate_three_dumbbellGraph_iff`.

## Source correspondence

Source: `Nf_number_of_simplicial_complex.tex`
(`arXiv:2605.30781v1`, `\label{section 3}`, lines 168–506).
- Bridge/dumbbell definitions and bridge-position invariance (lines 178–180): `bridgeGraph`,
  `dumbbellGraph`, `bridgeGraphIso`, `bridgeGraph_iso`, `nfNumber_edgeComplex_bridgeGraph_eq`.
- `\label{lem:mincov-dumbbell}` (lines 245–292): `dumbbellCoverSet`,
  `mem_minCoverFinset_dumbbellGraph_iff`.
- `\label{thm:delta1}` (lines 296–320): `bipMinusBridge`, `nfOperator_edgeComplex_dumbbellGraph`.
- `\label{lem:mincov-bip-minus}` (lines 356–399): `mem_minCoverFinset_bipMinusBridge_iff`.
- `\label{thm:delta2}` and Remark (lines 403–440): `dumbbellDelta2`, `facetFinset_dumbbellDelta2`,
  `iterate_two_nfOperator_dumbbellGraph`, `two_le_complexDim_iterate_two_dumbbellGraph`.
- `\label{prop:lower-bound}` (lines 477–488): `not_isComplexIso_nfOperator_dumbbellGraph`,
  `not_isComplexIso_iterate_dumbbellGraph_of_two_le_complexDim`,
  `not_isComplexIso_iterate_dumbbellGraph_of_le_two`.
- `\label{prop:two-block}` (lines 492–506): `mem_minCoverFinset_dumbbellDelta2_iff`,
  `mem_facetFinset_iterate_three_dumbbellGraph_iff`.
-/

public section

namespace Papers.arxiv_2605_30781

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Vertex Blocks, Bridge Graphs, and Dumbbell Graphs -/

section BridgeAndDumbbell

/-- Left clique vertex block `A = Sum.inl '' univ` inside `Fin n ⊕ Fin m`. -/
def dumbbellLeftBlock (n m : ℕ) : Finset (Fin n ⊕ Fin m) :=
  Finset.univ.map Function.Embedding.inl

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellLeftBlock`. -/
lemma dumbbellLeftBlock_def (n m : ℕ) :
    dumbbellLeftBlock n m = Finset.univ.map Function.Embedding.inl := (rfl)
@[simp, grind =] lemma mem_dumbbellLeftBlock_iff {n m : ℕ} {x : Fin n ⊕ Fin m} :
    x ∈ dumbbellLeftBlock n m ↔ x.isLeft = true := by cases x <;> simp [dumbbellLeftBlock_def]
@[simp] lemma card_dumbbellLeftBlock (n m : ℕ) : (dumbbellLeftBlock n m).card = n := by
  simp [dumbbellLeftBlock_def]

/-- Right clique vertex block `B = Sum.inr '' univ` inside `Fin n ⊕ Fin m`. -/
def dumbbellRightBlock (n m : ℕ) : Finset (Fin n ⊕ Fin m) :=
  Finset.univ.map Function.Embedding.inr

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellRightBlock`. -/
lemma dumbbellRightBlock_def (n m : ℕ) :
    dumbbellRightBlock n m = Finset.univ.map Function.Embedding.inr := (rfl)
@[simp, grind =] lemma mem_dumbbellRightBlock_iff {n m : ℕ} {x : Fin n ⊕ Fin m} :
    x ∈ dumbbellRightBlock n m ↔ x.isRight = true := by cases x <;> simp [dumbbellRightBlock_def]
@[simp] lemma card_dumbbellRightBlock (n m : ℕ) : (dumbbellRightBlock n m).card = m := by
  simp [dumbbellRightBlock_def]
@[simp] lemma dumbbellLeftBlock_union_rightBlock (n m : ℕ) :
    dumbbellLeftBlock n m ∪ dumbbellRightBlock n m = Finset.univ := by ext x; cases x <;> simp
@[simp] lemma disjoint_dumbbellLeftBlock_rightBlock (n m : ℕ) :
    Disjoint (dumbbellLeftBlock n m) (dumbbellRightBlock n m) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; cases x <;> simp at hx₁ hx₂

/-- Bridge graph `B_{n,m}^{α,β}` on `Fin n ⊕ Fin m`, formed by cliques on `Fin n` and `Fin m`
joined by the single bridge edge `{Sum.inl α, Sum.inr β}`. -/
def bridgeGraph (n m : ℕ) (α : Fin n) (β : Fin m) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj
    | Sum.inl i, Sum.inl i' => i ≠ i'
    | Sum.inr j, Sum.inr j' => j ≠ j'
    | Sum.inl i, Sum.inr j => i = α ∧ j = β
    | Sum.inr j, Sum.inl i => i = α ∧ j = β
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simpa [ne_comm] using h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h rfl⟩

/-- Definitional adjacency formula for `Papers.«arxiv-2605.30781».bridgeGraph`. -/
lemma bridgeGraph_adj_def (n m : ℕ) (α : Fin n) (β : Fin m) (u v : Fin n ⊕ Fin m) :
    (bridgeGraph n m α β).Adj u v =
      match u, v with
      | Sum.inl i, Sum.inl i' => i ≠ i'
      | Sum.inr j, Sum.inr j' => j ≠ j'
      | Sum.inl i, Sum.inr j => i = α ∧ j = β
      | Sum.inr j, Sum.inl i => i = α ∧ j = β := (rfl)

@[simp, grind =] lemma bridgeGraph_adj_inl_inl {n m : ℕ} {α : Fin n} {β : Fin m} {i i' : Fin n} :
    (bridgeGraph n m α β).Adj (Sum.inl i) (Sum.inl i') ↔ i ≠ i' := Iff.rfl
@[simp, grind =] lemma bridgeGraph_adj_inr_inr {n m : ℕ} {α : Fin n} {β : Fin m} {j j' : Fin m} :
    (bridgeGraph n m α β).Adj (Sum.inr j) (Sum.inr j') ↔ j ≠ j' := Iff.rfl
@[simp, grind =] lemma bridgeGraph_adj_inl_inr {n m : ℕ} {α : Fin n} {β : Fin m}
    {i : Fin n} {j : Fin m} :
    (bridgeGraph n m α β).Adj (Sum.inl i) (Sum.inr j) ↔ i = α ∧ j = β := Iff.rfl
@[simp, grind =] lemma bridgeGraph_adj_inr_inl {n m : ℕ} {α : Fin n} {β : Fin m}
    {i : Fin n} {j : Fin m} :
    (bridgeGraph n m α β).Adj (Sum.inr j) (Sum.inl i) ↔ i = α ∧ j = β := Iff.rfl

/-- Dumbbell graph `B_{n,m}` on `Fin n ⊕ Fin m`, joining cliques on `Fin n` and `Fin m` by the
bridge edge `{Sum.inl 0, Sum.inr 0}`. -/
def dumbbellGraph (n m : ℕ) [NeZero n] [NeZero m] : SimpleGraph (Fin n ⊕ Fin m) :=
  bridgeGraph n m 0 0

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellGraph`. -/
lemma dumbbellGraph_def (n m : ℕ) [NeZero n] [NeZero m] :
    dumbbellGraph n m = bridgeGraph n m 0 0 := (rfl)
@[simp, grind =] lemma dumbbellGraph_adj_inl_inl {n m : ℕ} [NeZero n] [NeZero m] {i i' : Fin n} :
    (dumbbellGraph n m).Adj (Sum.inl i) (Sum.inl i') ↔ i ≠ i' := Iff.rfl
@[simp, grind =] lemma dumbbellGraph_adj_inr_inr {n m : ℕ} [NeZero n] [NeZero m] {j j' : Fin m} :
    (dumbbellGraph n m).Adj (Sum.inr j) (Sum.inr j') ↔ j ≠ j' := Iff.rfl
@[simp, grind =] lemma dumbbellGraph_adj_inl_inr {n m : ℕ} [NeZero n] [NeZero m]
    {i : Fin n} {j : Fin m} :
    (dumbbellGraph n m).Adj (Sum.inl i) (Sum.inr j) ↔ i = 0 ∧ j = 0 := Iff.rfl
@[simp, grind =] lemma dumbbellGraph_adj_inr_inl {n m : ℕ} [NeZero n] [NeZero m]
    {i : Fin n} {j : Fin m} :
    (dumbbellGraph n m).Adj (Sum.inr j) (Sum.inl i) ↔ i = 0 ∧ j = 0 := Iff.rfl

/-- Explicit graph isomorphism `bridgeGraph n m α β ≃g bridgeGraph n m α' β'` swapping `α` with
`α'` in `Fin n` and `β` with `β'` in `Fin m`. -/
def bridgeGraphIso (n m : ℕ) (α α' : Fin n) (β β' : Fin m) :
    bridgeGraph n m α β ≃g bridgeGraph n m α' β' where
  toEquiv := Equiv.sumCongr (Equiv.swap α α') (Equiv.swap β β')
  map_rel_iff' := fun {u v} ↦ by
    have hswap : ∀ {k : ℕ} (a a' x : Fin k), (Equiv.swap a a') x = a' ↔ x = a := fun a a' x ↦ by
      rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    cases u <;> cases v <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      bridgeGraph_adj_inl_inl, bridgeGraph_adj_inr_inr, bridgeGraph_adj_inl_inr,
      bridgeGraph_adj_inr_inl, ne_eq, (Equiv.injective _).eq_iff, hswap]

/-- Definitional formula for the underlying bijection of
`Papers.«arxiv-2605.30781».bridgeGraphIso`. -/
@[simp] lemma bridgeGraphIso_toEquiv (n m : ℕ) (α α' : Fin n) (β β' : Fin m) :
    (bridgeGraphIso n m α α' β β').toEquiv =
      Equiv.sumCongr (Equiv.swap α α') (Equiv.swap β β') := (rfl)

/-- Any two bridge positions `(α, β)` and `(α', β')` produce isomorphic bridge graphs. -/
theorem bridgeGraph_iso (n m : ℕ) (α α' : Fin n) (β β' : Fin m) :
    Nonempty (bridgeGraph n m α β ≃g bridgeGraph n m α' β') :=
  ⟨bridgeGraphIso n m α α' β β'⟩

/-- The NF-number of `edgeComplex (bridgeGraph n m α β)` is independent of `(α, β)`. -/
theorem nfNumber_edgeComplex_bridgeGraph_eq (n m : ℕ) [NeZero n] [NeZero m]
    (α : Fin n) (β : Fin m) :
    nfNumber (edgeComplex (bridgeGraph n m α β)) =
      nfNumber (edgeComplex (bridgeGraph n m 0 0)) :=
  nfNumber_eq_of_isComplexIso (isComplexIso_edgeComplex_iff.mpr (bridgeGraph_iso n m α 0 β 0))

end BridgeAndDumbbell

/-! ### 2. Minimal Vertex Covers and the First Two NF-Iterates -/

section FirstTwoIterates

private lemma mem_minCoverFinset_edgeComplex_iff_finset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {C : Finset V} :
    C ∈ minCoverFinset (edgeComplex G) ↔
      G.IsVertexCover (C : Set V) ∧
        ∀ ⦃D : Finset V⦄, G.IsVertexCover (D : Set V) → D ⊆ C → C ⊆ D := by
  rw [mem_minCoverFinset_iff, isMinComplexCover_iff, isComplexCover_edgeComplex_iff]
  exact and_congr_right fun _ ↦ ⟨fun h D hD ↦ h (isComplexCover_edgeComplex_iff.mpr hD),
    fun h D hD ↦ h (isComplexCover_edgeComplex_iff.mp hD)⟩

/-- Vertex subset `(A \ {Sum.inl i}) ∪ (B \ {Sum.inr j})` of `Fin n ⊕ Fin m`. -/
def dumbbellCoverSet (n m : ℕ) (i : Fin n) (j : Fin m) : Finset (Fin n ⊕ Fin m) :=
  (dumbbellLeftBlock n m).erase (Sum.inl i) ∪ (dumbbellRightBlock n m).erase (Sum.inr j)

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellCoverSet`. -/
lemma dumbbellCoverSet_def (n m : ℕ) (i : Fin n) (j : Fin m) :
    dumbbellCoverSet n m i j =
      (dumbbellLeftBlock n m).erase (Sum.inl i) ∪
        (dumbbellRightBlock n m).erase (Sum.inr j) := (rfl)
@[simp, grind =] lemma mem_dumbbellCoverSet_iff {n m : ℕ} {i : Fin n} {j : Fin m}
    {x : Fin n ⊕ Fin m} :
    x ∈ dumbbellCoverSet n m i j ↔ x ≠ Sum.inl i ∧ x ≠ Sum.inr j := by
  cases x <;> simp [dumbbellCoverSet_def]
@[simp] lemma sdiff_univ_dumbbellCoverSet (n m : ℕ) (i : Fin n) (j : Fin m) :
    Finset.univ \ dumbbellCoverSet n m i j = {Sum.inl i, Sum.inr j} := by
  ext x; cases x <;> simp [eq_comm]
@[simp] lemma sdiff_univ_pair_inl_inr (n m : ℕ) (i : Fin n) (j : Fin m) :
    Finset.univ \ ({Sum.inl i, Sum.inr j} : Finset (Fin n ⊕ Fin m)) =
      dumbbellCoverSet n m i j := by ext x; cases x <;> simp
@[simp] lemma card_dumbbellCoverSet (n m : ℕ) (i : Fin n) (j : Fin m) :
    (dumbbellCoverSet n m i j).card = n + m - 2 := by
  rw [← sdiff_univ_pair_inl_inr, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Finset.card_pair (by simp)]

lemma dumbbellCoverSet_inj {n m : ℕ} {i i' : Fin n} {j j' : Fin m} :
    dumbbellCoverSet n m i j = dumbbellCoverSet n m i' j' ↔ i = i' ∧ j = j' := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  have h1 : Sum.inl i ∉ dumbbellCoverSet n m i' j' := h ▸ by simp
  have h2 : Sum.inr j ∉ dumbbellCoverSet n m i' j' := h ▸ by simp
  exact ⟨by simpa using h1, by simpa using h2⟩

private lemma erase_nonbridge_inl_isVertexCover {n m : ℕ} [NeZero n] [NeZero m]
    {C : Finset (Fin n ⊕ Fin m)} (hcov : (dumbbellGraph n m).IsVertexCover (C : Set _))
    (hall : ∀ i : Fin n, Sum.inl i ∈ C) {i₁ : Fin n} (hi₁ : i₁ ≠ 0) :
    (dumbbellGraph n m).IsVertexCover ((C.erase (Sum.inl i₁) : Finset _) : Set _) :=
  fun u v hadj ↦ by
    rcases u with r | r <;> rcases v with s | s
    · rw [dumbbellGraph_adj_inl_inl] at hadj
      by_cases hr : r = i₁
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨by simpa [hr] using hadj.symm, hall s⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hr, hall r⟩))
    · rw [dumbbellGraph_adj_inl_inr] at hadj; rcases hadj with ⟨rfl, rfl⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hi₁.symm, hall 0⟩))
    · rw [dumbbellGraph_adj_inr_inl] at hadj; rcases hadj with ⟨rfl, rfl⟩
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hi₁.symm, hall 0⟩))
    · exact (hcov hadj).imp (fun h ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, h⟩))
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, h⟩))

private lemma erase_nonbridge_inr_isVertexCover {n m : ℕ} [NeZero n] [NeZero m]
    {C : Finset (Fin n ⊕ Fin m)} (hcov : (dumbbellGraph n m).IsVertexCover (C : Set _))
    (hall : ∀ j : Fin m, Sum.inr j ∈ C) {j₁ : Fin m} (hj₁ : j₁ ≠ 0) :
    (dumbbellGraph n m).IsVertexCover ((C.erase (Sum.inr j₁) : Finset _) : Set _) :=
  fun u v hadj ↦ by
    rcases u with r | r <;> rcases v with s | s
    · exact (hcov hadj).imp (fun h ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, h⟩))
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, h⟩))
    · rw [dumbbellGraph_adj_inl_inr] at hadj; rcases hadj with ⟨rfl, rfl⟩
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hj₁.symm, hall 0⟩))
    · rw [dumbbellGraph_adj_inr_inl] at hadj; rcases hadj with ⟨rfl, rfl⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hj₁.symm, hall 0⟩))
    · rw [dumbbellGraph_adj_inr_inr] at hadj
      by_cases hr : r = j₁
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨by simpa [hr] using hadj.symm, hall s⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simpa using hr, hall r⟩))

/-- Minimal vertex covers of `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`) are precisely the sets
`dumbbellCoverSet n m i j` with `(i, j) ≠ (0, 0)`. -/
theorem mem_minCoverFinset_dumbbellGraph_iff {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {C : Finset (Fin n ⊕ Fin m)} :
    C ∈ minCoverFinset (edgeComplex (dumbbellGraph n m)) ↔
      ∃ i j, (i, j) ≠ (0, 0) ∧ C = dumbbellCoverSet n m i j := by
  rw [mem_minCoverFinset_edgeComplex_iff_finset]
  have hcov_set : ∀ i : Fin n, ∀ j : Fin m, (i, j) ≠ (0, 0) →
      (dumbbellGraph n m).IsVertexCover ((dumbbellCoverSet n m i j : Finset _) : Set _) := by
    intro i j hij u v hadj; rcases u with r | r <;> rcases v with s | s
    · rw [dumbbellGraph_adj_inl_inl] at hadj; by_cases hri : r = i
      · exact Or.inr (Finset.mem_coe.mpr (by simp [hri ▸ hadj.symm]))
      · exact Or.inl (Finset.mem_coe.mpr (by simp [hri]))
    · rw [dumbbellGraph_adj_inl_inr] at hadj; rcases hadj with ⟨rfl, rfl⟩; by_cases hi0 : i = 0
      · exact Or.inr (Finset.mem_coe.mpr (by simp [Ne.symm (fun h ↦ hij (Prod.ext hi0 h))]))
      · exact Or.inl (Finset.mem_coe.mpr (by simp [Ne.symm hi0]))
    · rw [dumbbellGraph_adj_inr_inl] at hadj; rcases hadj with ⟨rfl, rfl⟩; by_cases hi0 : i = 0
      · exact Or.inl (Finset.mem_coe.mpr (by simp [Ne.symm (fun h ↦ hij (Prod.ext hi0 h))]))
      · exact Or.inr (Finset.mem_coe.mpr (by simp [Ne.symm hi0]))
    · rw [dumbbellGraph_adj_inr_inr] at hadj; by_cases hrj : r = j
      · exact Or.inr (Finset.mem_coe.mpr (by simp [hrj ▸ hadj.symm]))
      · exact Or.inl (Finset.mem_coe.mpr (by simp [hrj]))
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, fun ⟨i, j, hij, hC⟩ ↦ ?_⟩
  · have hexL : ∃ i : Fin n, Sum.inl i ∉ C := by
      by_contra hall; push Not at hall
      let i₁ : Fin n := ⟨1, hn⟩
      have herase := erase_nonbridge_inl_isVertexCover hcov hall
        (show i₁ ≠ 0 by simp [i₁, Fin.ext_iff])
      exact (Finset.mem_erase.mp (hmin herase (Finset.erase_subset _ C) (hall i₁))).1 rfl
    have hexR : ∃ j : Fin m, Sum.inr j ∉ C := by
      by_contra hall; push Not at hall
      let j₁ : Fin m := ⟨1, hm⟩
      have herase := erase_nonbridge_inr_isVertexCover hcov hall
        (show j₁ ≠ 0 by simp [j₁, Fin.ext_iff])
      exact (Finset.mem_erase.mp (hmin herase (Finset.erase_subset _ C) (hall j₁))).1 rfl
    obtain ⟨i, hi⟩ := hexL; obtain ⟨j, hj⟩ := hexR
    have hCeq : C = dumbbellCoverSet n m i j := by
      ext x; cases x with
      | inl r =>
        rw [mem_dumbbellCoverSet_iff]
        simp only [ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, and_true]
        exact ⟨fun hr hri ↦ hi (hri ▸ hr),
          fun hri ↦ (hcov (dumbbellGraph_adj_inl_inl.mpr hri)).resolve_right hi⟩
      | inr s =>
        rw [mem_dumbbellCoverSet_iff]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, Sum.inr.injEq, true_and]
        exact ⟨fun hs hsj ↦ hj (hsj ▸ hs),
          fun hsj ↦ (hcov (dumbbellGraph_adj_inr_inr.mpr hsj)).resolve_right hj⟩
    have hij : (i, j) ≠ (0, 0) := fun h0 ↦ by
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact (hcov (dumbbellGraph_adj_inl_inr.mpr ⟨rfl, rfl⟩)).elim hi hj
    exact ⟨i, j, hij, hCeq⟩
  · subst hC; refine ⟨hcov_set i j hij, fun D hD hDC x hx ↦ ?_⟩
    rcases x with r | s
    · exact (hD (dumbbellGraph_adj_inl_inl.mpr (by simpa using hx))).resolve_right
        fun h ↦ by simpa using hDC h
    · exact (hD (dumbbellGraph_adj_inr_inr.mpr (by simpa using hx))).resolve_right
        fun h ↦ by simpa using hDC h

/-- Complete bipartite graph `K_{n,m}` on `Fin n ⊕ Fin m` minus `{Sum.inl 0, Sum.inr 0}`. -/
def bipMinusBridge (n m : ℕ) [NeZero n] [NeZero m] : SimpleGraph (Fin n ⊕ Fin m) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl i, Sum.inr j => (i, j) ≠ (0, 0)
    | Sum.inr j, Sum.inl i => (i, j) ≠ (0, 0)
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional adjacency formula for `Papers.«arxiv-2605.30781».bipMinusBridge`. -/
lemma bipMinusBridge_adj_def (n m : ℕ) [NeZero n] [NeZero m] (u v : Fin n ⊕ Fin m) :
    (bipMinusBridge n m).Adj u v =
      match u, v with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False
      | Sum.inl i, Sum.inr j => (i, j) ≠ (0, 0)
      | Sum.inr j, Sum.inl i => (i, j) ≠ (0, 0) := (rfl)

@[simp, grind =] lemma bipMinusBridge_adj_inl_inl {n m : ℕ} [NeZero n] [NeZero m] {i i' : Fin n} :
    (bipMinusBridge n m).Adj (Sum.inl i) (Sum.inl i') ↔ False := Iff.rfl
@[simp, grind =] lemma bipMinusBridge_adj_inr_inr {n m : ℕ} [NeZero n] [NeZero m] {j j' : Fin m} :
    (bipMinusBridge n m).Adj (Sum.inr j) (Sum.inr j') ↔ False := Iff.rfl
@[simp, grind =] lemma bipMinusBridge_adj_inl_inr {n m : ℕ} [NeZero n] [NeZero m]
    {i : Fin n} {j : Fin m} :
    (bipMinusBridge n m).Adj (Sum.inl i) (Sum.inr j) ↔ (i, j) ≠ (0, 0) := Iff.rfl
@[simp, grind =] lemma bipMinusBridge_adj_inr_inl {n m : ℕ} [NeZero n] [NeZero m]
    {i : Fin n} {j : Fin m} :
    (bipMinusBridge n m).Adj (Sum.inr j) (Sum.inl i) ↔ (i, j) ≠ (0, 0) := Iff.rfl

/-- First NF-iterate of `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`): `edgeComplex (bipMinusBridge n m)`.
-/
theorem nfOperator_edgeComplex_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator (edgeComplex (dumbbellGraph n m)) = edgeComplex (bipMinusBridge n m) := by
  apply facetFinset_inj.mp; ext F
  rw [mem_facetFinset_nfOperator_iff, mem_minCoverFinset_dumbbellGraph_iff hn hm,
    mem_facetFinset_edgeComplex_iff]
  refine ⟨fun ⟨i, j, hij, hC⟩ ↦ ⟨Sum.inl i, Sum.inr j, hij, ?_⟩, fun ⟨u, v, hadj, hF⟩ ↦ ?_⟩
  · ext x; have hx := Finset.ext_iff.mp hC x
    cases x <;> simp [Finset.mem_sdiff, eq_comm] at hx ⊢ <;> tauto
  · subst hF; rcases u with i | j <;> rcases v with i' | j'
    · simp at hadj
    · exact ⟨i, j', hadj, by ext x; cases x <;> simp [Finset.mem_sdiff]⟩
    · exact ⟨i', j, hadj, by ext x; cases x <;> simp [Finset.mem_sdiff]⟩
    · simp at hadj

/-- Minimal vertex covers of `bipMinusBridge n m` (`2 ≤ n`, `2 ≤ m`) are `A`, `B`, and
`dumbbellCoverSet n m 0 0`. -/
theorem mem_minCoverFinset_bipMinusBridge_iff {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {C : Finset (Fin n ⊕ Fin m)} :
    C ∈ minCoverFinset (edgeComplex (bipMinusBridge n m)) ↔
      C = dumbbellLeftBlock n m ∨ C = dumbbellRightBlock n m ∨ C = dumbbellCoverSet n m 0 0 := by
  rw [mem_minCoverFinset_edgeComplex_iff_finset]
  have hcovL : (bipMinusBridge n m).IsVertexCover ((dumbbellLeftBlock n m : Finset _) : Set _) :=
    fun u v hadj ↦ by cases u <;> cases v <;> simp_all
  have hcovR : (bipMinusBridge n m).IsVertexCover ((dumbbellRightBlock n m : Finset _) : Set _) :=
    fun u v hadj ↦ by cases u <;> cases v <;> simp_all
  have hcov0 :
      (bipMinusBridge n m).IsVertexCover ((dumbbellCoverSet n m 0 0 : Finset _) : Set _) :=
    fun u v hadj ↦ by
      rcases u with i | j <;> rcases v with i' | j'
      · simp at hadj
      · rw [bipMinusBridge_adj_inl_inr] at hadj; by_cases hi0 : i = 0
        · exact Or.inr (Finset.mem_coe.mpr
            (by simp [show j' ≠ 0 from fun h ↦ hadj (Prod.ext hi0 h)]))
        · exact Or.inl (Finset.mem_coe.mpr (by simp [hi0]))
      · rw [bipMinusBridge_adj_inr_inl] at hadj; by_cases hi0 : i' = 0
        · exact Or.inl (Finset.mem_coe.mpr
            (by simp [show j ≠ 0 from fun h ↦ hadj (Prod.ext hi0 h)]))
        · exact Or.inr (Finset.mem_coe.mpr (by simp [hi0]))
      · simp at hadj
  have hminL : ∀ ⦃D : Finset (Fin n ⊕ Fin m)⦄, (bipMinusBridge n m).IsVertexCover (D : Set _) →
      D ⊆ dumbbellLeftBlock n m → dumbbellLeftBlock n m ⊆ D := fun D hD hDL x hx ↦ by
    rcases x with i | _ <;> [skip; simp at hx]
    have hadj : (bipMinusBridge n m).Adj (Sum.inl i) (Sum.inr ⟨1, hm⟩) := by
      rw [bipMinusBridge_adj_inl_inr]; intro h
      have h2 := congrArg Prod.snd h; simp [Fin.ext_iff] at h2
    exact (hD hadj).resolve_right fun hjD ↦ by simpa using hDL hjD
  have hminR : ∀ ⦃D : Finset (Fin n ⊕ Fin m)⦄, (bipMinusBridge n m).IsVertexCover (D : Set _) →
      D ⊆ dumbbellRightBlock n m → dumbbellRightBlock n m ⊆ D := fun D hD hDR x hx ↦ by
    rcases x with _ | j <;> [simp at hx; skip]
    have hadj : (bipMinusBridge n m).Adj (Sum.inl ⟨1, hn⟩) (Sum.inr j) := by
      rw [bipMinusBridge_adj_inl_inr]; intro h
      have h1 := congrArg Prod.fst h; simp [Fin.ext_iff] at h1
    exact (hD hadj).resolve_left fun hiD ↦ by simpa using hDR hiD
  have hmin0 : ∀ ⦃D : Finset (Fin n ⊕ Fin m)⦄, (bipMinusBridge n m).IsVertexCover (D : Set _) →
      D ⊆ dumbbellCoverSet n m 0 0 → dumbbellCoverSet n m 0 0 ⊆ D := fun D hD hDC x hx ↦ by
    rcases x with i | j
    · have hi0 : i ≠ 0 := by simpa using hx
      have h0not : Sum.inr (0 : Fin m) ∉ D := fun h0D ↦ by simpa using hDC h0D
      exact (hD (bipMinusBridge_adj_inl_inr.mpr (by simp [hi0]))).resolve_right h0not
    · have hj0 : j ≠ 0 := by simpa using hx
      have h0not : Sum.inl (0 : Fin n) ∉ D := fun h0D ↦ by simpa using hDC h0D
      exact (hD (bipMinusBridge_adj_inl_inr.mpr (by simp [hj0]))).resolve_left h0not
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, ?_⟩
  · by_cases hCL : C = dumbbellLeftBlock n m
    · exact Or.inl hCL
    · by_cases hCR : C = dumbbellRightBlock n m
      · exact Or.inr (Or.inl hCR)
      · refine Or.inr (Or.inr ?_)
        have hnotL : ¬ dumbbellLeftBlock n m ⊆ C := fun hsub ↦
          hCL (Finset.Subset.antisymm (hmin hcovL hsub) hsub)
        have hnotR : ¬ dumbbellRightBlock n m ⊆ C := fun hsub ↦
          hCR (Finset.Subset.antisymm (hmin hcovR hsub) hsub)
        obtain ⟨x, hxL, hxC⟩ := Finset.not_subset.mp hnotL
        obtain ⟨y, hyR, hyC⟩ := Finset.not_subset.mp hnotR
        rcases x with i | _; swap; · simp at hxL
        rcases y with _ | j; · simp at hyR
        have hi0 : i = 0 := by
          by_contra hi0; refine hnotR fun z hz ↦ ?_
          cases z <;> [simp at hz;
            exact (hcov (bipMinusBridge_adj_inl_inr.mpr (by simp [hi0]))).resolve_left hxC]
        have hj0 : j = 0 := by
          by_contra hj0; refine hnotL fun z hz ↦ ?_
          cases z <;> [exact (hcov (bipMinusBridge_adj_inl_inr.mpr
            (by simp [hj0]))).resolve_right hyC; simp at hz]
        subst hi0; subst hj0
        have hsubC : C ⊆ dumbbellCoverSet n m 0 0 := fun z hz ↦ by
          rcases z with r | s <;> [simp [show r ≠ 0 from fun hr ↦ hxC (hr ▸ hz)];
            simp [show s ≠ 0 from fun hs ↦ hyC (hs ▸ hz)]]
        exact Finset.Subset.antisymm hsubC (hmin0 hcov hsubC)
  · rintro (rfl | rfl | rfl) <;> [exact ⟨hcovL, hminL⟩; exact ⟨hcovR, hminR⟩; exact ⟨hcov0, hmin0⟩]

/-- Second NF-iterate model `Δ₂` of `dumbbellGraph n m`, generated by `A`, `B`, and
`{Sum.inl 0, Sum.inr 0}`. -/
def dumbbellDelta2 (n m : ℕ) [NeZero n] [NeZero m] : LowerSet (Finset (Fin n ⊕ Fin m)) :=
  ofGenerators ({dumbbellLeftBlock n m, dumbbellRightBlock n m, {Sum.inl 0, Sum.inr 0}} :
    Set (Finset (Fin n ⊕ Fin m)))

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellDelta2`. -/
lemma dumbbellDelta2_def (n m : ℕ) [NeZero n] [NeZero m] :
    dumbbellDelta2 n m =
      ofGenerators ({dumbbellLeftBlock n m, dumbbellRightBlock n m, {Sum.inl 0, Sum.inr 0}} :
        Set (Finset (Fin n ⊕ Fin m))) := (rfl)
@[simp, grind =] lemma mem_dumbbellDelta2_iff {n m : ℕ} [NeZero n] [NeZero m]
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ dumbbellDelta2 n m ↔
      F ⊆ dumbbellLeftBlock n m ∨ F ⊆ dumbbellRightBlock n m ∨ F ⊆ {Sum.inl 0, Sum.inr 0} := by
  simp [dumbbellDelta2_def]

/-- Facets of `dumbbellDelta2 n m` (`2 ≤ n`, `2 ≤ m`) are `A`, `B`, and `{Sum.inl 0, Sum.inr 0}`.
-/
theorem facetFinset_dumbbellDelta2 {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    facetFinset (dumbbellDelta2 n m) =
      {dumbbellLeftBlock n m, dumbbellRightBlock n m, {Sum.inl 0, Sum.inr 0}} := by
  have hcoe : (({dumbbellLeftBlock n m, dumbbellRightBlock n m, {Sum.inl 0, Sum.inr 0}} :
      Finset (Finset (Fin n ⊕ Fin m))) : Set (Finset (Fin n ⊕ Fin m))) =
      {dumbbellLeftBlock n m, dumbbellRightBlock n m, {Sum.inl 0, Sum.inr 0}} := by simp
  rw [dumbbellDelta2_def, ← hcoe]
  refine facetFinset_ofGenerators_of_isAntichain fun F hF G hG hne hFG ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hF hG
  let i₁ : Fin n := ⟨1, hn⟩; let j₁ : Fin m := ⟨1, hm⟩
  rcases hF with rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl
  · exact hne rfl
  · have h := hFG (show Sum.inl 0 ∈ dumbbellLeftBlock n m by simp); simp at h
  · have h := hFG (show Sum.inl i₁ ∈ dumbbellLeftBlock n m by simp); simp [i₁, Fin.ext_iff] at h
  · have h := hFG (show Sum.inr 0 ∈ dumbbellRightBlock n m by simp); simp at h
  · exact hne rfl
  · have h := hFG (show Sum.inr j₁ ∈ dumbbellRightBlock n m by simp); simp [j₁, Fin.ext_iff] at h
  · have h := hFG (Finset.mem_insert_of_mem (Finset.mem_singleton_self (Sum.inr 0))); simp at h
  · have h := hFG (Finset.mem_insert_self (Sum.inl 0) _); simp at h
  · exact hne rfl

/-- Applying `nfOperator` to `edgeComplex (bipMinusBridge n m)` (`2 ≤ n`, `2 ≤ m`) gives
`dumbbellDelta2 n m`. -/
theorem nfOperator_edgeComplex_bipMinusBridge {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator (edgeComplex (bipMinusBridge n m)) = dumbbellDelta2 n m := by
  apply facetFinset_inj.mp; ext F
  rw [mem_facetFinset_nfOperator_iff, mem_minCoverFinset_bipMinusBridge_iff hn hm,
    facetFinset_dumbbellDelta2 hn hm]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · refine Or.inr (Or.inl ?_)
      ext x; have hx := Finset.ext_iff.mp h x; cases x <;> simp [Finset.mem_sdiff] at hx ⊢ <;> tauto
    · refine Or.inl ?_
      ext x; have hx := Finset.ext_iff.mp h x; cases x <;> simp [Finset.mem_sdiff] at hx ⊢ <;> tauto
    · refine Or.inr (Or.inr ?_)
      ext x; have hx := Finset.ext_iff.mp h x
      cases x <;> simp [Finset.mem_sdiff, eq_comm] at hx ⊢ <;> tauto
  · rintro (rfl | rfl | rfl) <;>
      [refine Or.inr (Or.inl ?_); refine Or.inl ?_; refine Or.inr (Or.inr ?_)] <;>
      (ext x; cases x <;> simp [Finset.mem_sdiff])

/-- Second NF-iterate of `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`): equals `dumbbellDelta2 n m`. -/
theorem iterate_two_nfOperator_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator^[2] (edgeComplex (dumbbellGraph n m)) = dumbbellDelta2 n m := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    nfOperator_edgeComplex_dumbbellGraph hn hm, nfOperator_edgeComplex_bipMinusBridge hn hm]

/-- When `2 ≤ n`, `2 ≤ m`, and `3 ≤ max n m`, `nfOperator^[2] (edgeComplex (dumbbellGraph n m))`
has combinatorial dimension at least `2`. -/
theorem two_le_complexDim_iterate_two_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) :
    2 ≤ complexDim (nfOperator^[2] (edgeComplex (dumbbellGraph n m))) := by
  rw [iterate_two_nfOperator_dumbbellGraph hn hm, two_le_complexDim_iff]
  rcases le_max_iff.mp hmax with hn3 | hm3
  · exact ⟨dumbbellLeftBlock n m, mem_dumbbellDelta2_iff.mpr (Or.inl Finset.Subset.rfl), by
      simpa using hn3⟩
  · exact ⟨dumbbellRightBlock n m, mem_dumbbellDelta2_iff.mpr (Or.inr (Or.inl Finset.Subset.rfl)),
      by simpa using hm3⟩

end FirstTwoIterates

/-! ### 3. Lower Bounds and Two-Block Permanence at Step 3 -/

section LowerBoundsAndStepThree

private lemma not_triangle_bipMinusBridge {n m : ℕ} [NeZero n] [NeZero m]
    (u v w : Fin n ⊕ Fin m) :
    ¬((bipMinusBridge n m).Adj u v ∧ (bipMinusBridge n m).Adj u w ∧
      (bipMinusBridge n m).Adj v w) := by cases u <;> cases v <;> cases w <;> simp

/-- When `2 ≤ n`, `2 ≤ m`, and `3 ≤ max n m`, the first NF-iterate of `dumbbellGraph n m` is not
isomorphic to `dumbbellGraph n m`. -/
theorem not_isComplexIso_nfOperator_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) :
    ¬ IsComplexIso (nfOperator (edgeComplex (dumbbellGraph n m)))
        (edgeComplex (dumbbellGraph n m)) := by
  rw [nfOperator_edgeComplex_dumbbellGraph hn hm, isComplexIso_edgeComplex_iff]
  rintro ⟨φ⟩
  have htri : ∃ u v w : Fin n ⊕ Fin m, (dumbbellGraph n m).Adj u v ∧
      (dumbbellGraph n m).Adj u w ∧ (dumbbellGraph n m).Adj v w := by
    rcases le_max_iff.mp hmax with hn3 | hm3
    · exact ⟨Sum.inl 0, Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2, hn3⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨Sum.inr 0, Sum.inr ⟨1, by omega⟩, Sum.inr ⟨2, hm3⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  obtain ⟨u, v, w, h1, h2, h3⟩ := htri
  exact not_triangle_bipMinusBridge (φ.symm u) (φ.symm v) (φ.symm w)
    ⟨φ.symm.map_rel_iff.mpr h1, φ.symm.map_rel_iff.mpr h2, φ.symm.map_rel_iff.mpr h3⟩

/-- Any NF-iterate of `dumbbellGraph n m` of combinatorial dimension at least `2` cannot be
isomorphic to `edgeComplex (dumbbellGraph n m)`. -/
theorem not_isComplexIso_iterate_dumbbellGraph_of_two_le_complexDim {n m k : ℕ}
    [NeZero n] [NeZero m]
    (hdim : 2 ≤ complexDim (nfOperator^[k] (edgeComplex (dumbbellGraph n m)))) :
    ¬ IsComplexIso (nfOperator^[k] (edgeComplex (dumbbellGraph n m)))
        (edgeComplex (dumbbellGraph n m)) :=
  not_isComplexIso_edgeComplex_of_two_le_complexDim hdim

/-- When `2 ≤ n`, `2 ≤ m`, and `3 ≤ max n m`, neither the first nor the second NF-iterate of
`dumbbellGraph n m` is isomorphic to `edgeComplex (dumbbellGraph n m)`. -/
theorem not_isComplexIso_iterate_dumbbellGraph_of_le_two {n m k : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ¬ IsComplexIso (nfOperator^[k] (edgeComplex (dumbbellGraph n m)))
        (edgeComplex (dumbbellGraph n m)) := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · simpa using not_isComplexIso_nfOperator_dumbbellGraph hn hm hmax
  · exact not_isComplexIso_iterate_dumbbellGraph_of_two_le_complexDim
      (two_le_complexDim_iterate_two_dumbbellGraph hn hm hmax)

/-- Minimal vertex covers of `dumbbellDelta2 n m` (`2 ≤ n`, `2 ≤ m`) are `{Sum.inl i, Sum.inr j}`
with `i = 0` or `j = 0`. -/
theorem mem_minCoverFinset_dumbbellDelta2_iff {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {C : Finset (Fin n ⊕ Fin m)} :
    C ∈ minCoverFinset (dumbbellDelta2 n m) ↔
      ∃ i j, (i = 0 ∨ j = 0) ∧ C = {Sum.inl i, Sum.inr j} := by
  have hcov_iff : ∀ D : Finset (Fin n ⊕ Fin m),
      IsComplexCover (dumbbellDelta2 n m) D ↔
        (∃ x ∈ D, x ∈ dumbbellLeftBlock n m) ∧
          (∃ x ∈ D, x ∈ dumbbellRightBlock n m) ∧
          (∃ x ∈ D, x = Sum.inl 0 ∨ x = Sum.inr 0) := by
    intro D; rw [isComplexCover_iff, facetFinset_dumbbellDelta2 hn hm]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.Nonempty, Finset.mem_inter]
  have hpair_cov : ∀ i : Fin n, ∀ j : Fin m, (i = 0 ∨ j = 0) →
      IsComplexCover (dumbbellDelta2 n m) {Sum.inl i, Sum.inr j} := fun i j hij ↦ by
    rw [hcov_iff]; refine ⟨⟨Sum.inl i, by simp, by simp⟩, ⟨Sum.inr j, by simp, by simp⟩, ?_⟩
    rcases hij with rfl | rfl <;> [exact ⟨Sum.inl 0, by simp, Or.inl rfl⟩;
      exact ⟨Sum.inr 0, by simp, Or.inr rfl⟩]
  rw [mem_minCoverFinset_iff, isMinComplexCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ?_, fun ⟨i, j, hij, hC⟩ ↦ ?_⟩
  · obtain ⟨⟨x, hxD, hxL⟩, ⟨y, hyD, hyR⟩, ⟨z, hzD, hz⟩⟩ := (hcov_iff C).mp hcov
    rcases x with i | _; swap; · simp at hxL
    rcases y with _ | j; · simp at hyR
    rcases hz with rfl | rfl
    · have hsub : ({Sum.inl 0, Sum.inr j} : Finset _) ⊆ C :=
        Finset.insert_subset_iff.mpr ⟨hzD, Finset.singleton_subset_iff.mpr hyD⟩
      exact ⟨0, j, Or.inl rfl,
        Finset.Subset.antisymm (hmin (hpair_cov 0 j (Or.inl rfl)) hsub) hsub⟩
    · have hsub : ({Sum.inl i, Sum.inr 0} : Finset _) ⊆ C :=
        Finset.insert_subset_iff.mpr ⟨hxD, Finset.singleton_subset_iff.mpr hzD⟩
      exact ⟨i, 0, Or.inr rfl,
        Finset.Subset.antisymm (hmin (hpair_cov i 0 (Or.inr rfl)) hsub) hsub⟩
  · subst hC; refine ⟨hpair_cov i j hij, fun D hD hDC w hw ↦ ?_⟩
    obtain ⟨⟨x, hxD, hxL⟩, ⟨y, hyD, hyR⟩, _⟩ := (hcov_iff D).mp hD
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rcases x with i' | _ <;> [exact (show i' = i by simpa using hDC hxD) ▸ hxD; simp at hxL]
    · rw [Finset.mem_singleton] at hw'; subst hw'
      rcases y with _ | j' <;> [simp at hyR; exact (show j' = j by simpa using hDC hyD) ▸ hyD]

/-- Two-block permanence at step `3`: facets of `nfOperator^[3] (edgeComplex (dumbbellGraph n m))`
(`2 ≤ n`, `2 ≤ m`) are `dumbbellCoverSet n m i j` with `i = 0` or `j = 0`. -/
theorem mem_facetFinset_iterate_three_dumbbellGraph_iff {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ facetFinset (nfOperator^[3] (edgeComplex (dumbbellGraph n m))) ↔
      ∃ i j, (i = 0 ∨ j = 0) ∧ F = dumbbellCoverSet n m i j := by
  have hit3 :
      nfOperator^[3] (edgeComplex (dumbbellGraph n m)) = nfOperator (dumbbellDelta2 n m) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      iterate_two_nfOperator_dumbbellGraph hn hm]
  rw [hit3, mem_facetFinset_nfOperator_iff, mem_minCoverFinset_dumbbellDelta2_iff hn hm]
  refine ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, ?_⟩, fun ⟨i, j, hij, hF⟩ ↦ ?_⟩
  · ext x; have hx := Finset.ext_iff.mp h x; cases x <;> simp [Finset.mem_sdiff] at hx ⊢ <;> tauto
  · subst hF; refine ⟨i, j, hij, ?_⟩; ext x; cases x <;> simp [Finset.mem_sdiff, eq_comm]

end LowerBoundsAndStepThree

end Papers.arxiv_2605_30781

end
