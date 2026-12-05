module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Templates, Inextensibility, and the Good Template Principle

Core definitions for `C`-templates, forbidden weights, template cost, `C`-inextensibility,
minimal `C`-inextensibility, and the graph invariant `g(k, m)` for Thomassen's conjecture on
highly connected subgraphs of large chromatic number.

## Main declarations

- `Papers.arxiv_2605_02543.Template`: a `C`-template `(S, c, F)` on a simple graph `G`.
- `Papers.arxiv_2605_02543.Template.Respects`,
  `Papers.arxiv_2605_02543.Template.forbiddenWeight`,
  `Papers.arxiv_2605_02543.Template.cost`: respecting colorings, forbidden weight `w(X)`, and
  cost.
- `Papers.arxiv_2605_02543.IsInextensible`, `Papers.arxiv_2605_02543.IsMinInextensible`:
  `C`-inextensible graphs and minimal `C`-inextensible induced subgraphs.
- `Papers.arxiv_2605_02543.isInextensible_of_not_colorable`,
  `Papers.arxiv_2605_02543.isInextensible_of_chromaticNumber_eq_add_one`: empty template lemma.
- `Papers.arxiv_2605_02543.isGood_of_isWitness_card_max`,
  `Papers.arxiv_2605_02543.exists_isWitness_card_max_isGood`,
  `Papers.arxiv_2605_02543.exists_isGood_of_isInextensible`: repaired good template principle
  under `3 * k - 1 ≤ Fintype.card C`.
- `Papers.arxiv_2605_02543.not_goodTemplate_without_color_bound`,
  `Papers.arxiv_2605_02543.not_exists_isGood_without_color_bound`: sharp `K₃` counterexamples
  showing that `3 * k - 1 ≤ Fintype.card C` cannot be omitted in the good template principle.
- `Papers.arxiv_2605_02543.HasHighlyConnectedHighChromaticSubgraph`,
  `Papers.arxiv_2605_02543.hasHighlyConnectedHighChromaticSubgraph_iff_exists_subgraph`,
  `Papers.arxiv_2605_02543.thomassenBound`, `Papers.arxiv_2605_02543.thomassenG`: the
  invariant `g(k, m)`.

## Source correspondence

- `main.tex`:
  - Section 1 (`g(k, m)`): `HasHighlyConnectedHighChromaticSubgraph`,
    `hasHighlyConnectedHighChromaticSubgraph_iff_exists_subgraph`, `thomassenBound`, `thomassenG`.
  - Section 2 (Template, respecting coloring, `w(X)`, `\mathrm{cost}_k(T)`, `$C$-inextensible`):
    `Template`, `Template.Respects`, `Template.forbiddenWeight`, `Template.cost`, `IsInextensible`.
  - Section 2 (Empty template lemma): `isInextensible_of_chromaticNumber_eq_add_one`.
  - Section 2, Lemma `\ref{lem:good-template}` (Good template principle):
    `isGood_of_isWitness_card_max`, `exists_isWitness_card_max_isGood`,
    `exists_isGood_of_isInextensible` (with the required color-count hypothesis
    `3 * k - 1 ≤ Fintype.card C`), plus `not_goodTemplate_without_color_bound` and
    `not_exists_isGood_without_color_bound`.

## Formalization Notes

Lemma `\ref{lem:good-template}` in Section 2 omits the standing lower bound `|C| ≥ 3k - 1`
(documented in `not_goodTemplate_without_color_bound` and `not_exists_isGood_without_color_bound`
on `K₃` with `k = 2` and `|C| = 4`).
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section TemplateDefs

variable {V : Type*} {G : SimpleGraph V} {C : Type*}

/-- A `C`-template on a simple graph `G` consists of a precolored vertex subset `S : Finset V`,
a proper `C`-coloring `c` of the induced subgraph `G[S]`, and a forbidden color list
`F v : Finset C` for every vertex `v`. -/
@[ext]
structure Template {V : Type*} (G : SimpleGraph V) (C : Type*) where
  /-- The precolored vertex set `S`. -/
  S : Finset V
  /-- The proper `C`-coloring on `G[S]`. -/
  c : (G.induce (S : Set V)).Coloring C
  /-- The forbidden color set `F(v)` for `v ∉ S`. -/
  F : V → Finset C

/-- A proper `C`-coloring `φ` of `G` respects a template `T` when `φ` agrees with `T.c` on
`T.S` and avoids `T.F v` for every `v ∉ T.S`. -/
def Template.Respects (T : Template G C) (φ : G.Coloring C) : Prop :=
  (∀ v (hv : v ∈ T.S), φ v = T.c ⟨v, hv⟩) ∧ (∀ v, v ∉ T.S → φ v ∉ T.F v)

theorem Template.respects_def (T : Template G C) (φ : G.Coloring C) :
    T.Respects φ ↔
      (∀ v (hv : v ∈ T.S), φ v = T.c ⟨v, hv⟩) ∧ (∀ v, v ∉ T.S → φ v ∉ T.F v) :=
  Iff.rfl

/-- The forbidden weight `w(X) = ∑_{v ∈ X \ S} |F(v)|` of a vertex subset `X`. -/
noncomputable def Template.forbiddenWeight (T : Template G C) (X : Finset V) : ℕ :=
  let _ := Classical.typeDecidableEq V
  ∑ v ∈ X \ T.S, (T.F v).card

theorem Template.forbiddenWeight_def [DecidableEq V] (T : Template G C) (X : Finset V) :
    T.forbiddenWeight X = ∑ v ∈ X \ T.S, (T.F v).card := by
  dsimp only [Template.forbiddenWeight]
  congr 1
  exact congrArg (fun _ : DecidableEq V ↦ X \ T.S) (Subsingleton.elim _ _)

@[simp]
theorem Template.forbiddenWeight_empty (T : Template G C) :
    T.forbiddenWeight ∅ = 0 := by
  classical
  simp [Template.forbiddenWeight_def]

theorem Template.forbiddenWeight_eq_sum_of_disjoint (T : Template G C) {X : Finset V}
    (hX : Disjoint X T.S) :
    T.forbiddenWeight X = ∑ v ∈ X, (T.F v).card := by
  classical
  simp [Template.forbiddenWeight_def, hX.sdiff_eq_left]

@[simp]
theorem Template.forbiddenWeight_sdiff_self [DecidableEq V] (T : Template G C) (X : Finset V) :
    T.forbiddenWeight (X \ T.S) = T.forbiddenWeight X := by
  classical
  rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
  have h : (X \ T.S) \ T.S = X \ T.S := by ext v; simp
  rw [h]

theorem Template.forbiddenWeight_union_of_disjoint [DecidableEq V] (T : Template G C)
    {X Y : Finset V} (hXY : Disjoint X Y) :
    T.forbiddenWeight (X ∪ Y) = T.forbiddenWeight X + T.forbiddenWeight Y := by
  classical
  rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def, Template.forbiddenWeight_def,
    Finset.union_sdiff_distrib]
  exact Finset.sum_union (hXY.mono Finset.sdiff_subset Finset.sdiff_subset)

theorem Template.forbiddenWeight_mono (T : Template G C) {X Y : Finset V} (hXY : X ⊆ Y) :
    T.forbiddenWeight X ≤ T.forbiddenWeight Y := by
  classical
  rw [Template.forbiddenWeight_def, Template.forbiddenWeight_def]
  exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff hXY Finset.Subset.rfl)

theorem Template.forbiddenWeight_singleton_of_notMem (T : Template G C) {v : V}
    (hv : v ∉ T.S) :
    T.forbiddenWeight {v} = (T.F v).card := by
  classical
  rw [Template.forbiddenWeight_def]
  have h : ({v} : Finset V) \ T.S = {v} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact hv
  rw [h, Finset.sum_singleton]

theorem Template.forbiddenWeight_singleton_of_mem (T : Template G C) {v : V}
    (hv : v ∈ T.S) :
    T.forbiddenWeight {v} = 0 := by
  classical
  rw [Template.forbiddenWeight_def]
  have h : ({v} : Finset V) \ T.S = ∅ := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl h
    exact h hv
  rw [h, Finset.sum_empty]

theorem Template.forbiddenWeight_insert_sdiff [Fintype V] [DecidableEq V] (T : Template G C)
    {v : V} (hv : v ∉ T.S) :
    T.forbiddenWeight Finset.univ =
      (∑ u ∈ Finset.univ \ insert v T.S, (T.F u).card) + (T.F v).card := by
  rw [Template.forbiddenWeight_def]
  have hsub : Finset.univ \ T.S = insert v (Finset.univ \ insert v T.S) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · intro hu
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, hu⟩
    · rintro (rfl | ⟨-, hu⟩)
      · exact hv
      · exact hu
  rw [hsub, Finset.sum_insert (by simp)]
  omega

/-- The `k`-cost of a template `T` on a finite vertex type `V`:
`cost_k(T) = k * |S| + ∑_{v ∈ V \ S} |F(v)|`. -/
noncomputable def Template.cost [Fintype V] (T : Template G C) (k : ℕ) : ℕ :=
  k * T.S.card + T.forbiddenWeight Finset.univ

theorem Template.cost_def [Fintype V] (T : Template G C) (k : ℕ) :
    T.cost k = k * T.S.card + T.forbiddenWeight Finset.univ :=
  rfl

/-- A template `T` is a `k`-witness for `C`-inextensibility of `G` when `cost_k(T) < 2k²`,
`|F(v)| ≤ k` for every `v ∉ S`, and no proper `C`-coloring of `G` respects `T`. -/
def Template.IsWitness [Fintype V] (T : Template G C) (k : ℕ) : Prop :=
  T.cost k < 2 * k ^ 2 ∧ (∀ v, v ∉ T.S → (T.F v).card ≤ k) ∧
    ¬ ∃ φ : G.Coloring C, T.Respects φ

theorem Template.isWitness_iff [Fintype V] (T : Template G C) (k : ℕ) :
    T.IsWitness k ↔
      T.cost k < 2 * k ^ 2 ∧ (∀ v, v ∉ T.S → (T.F v).card ≤ k) ∧
        ¬ ∃ φ : G.Coloring C, T.Respects φ :=
  Iff.rfl

/-- A template `T` is a good `k`-witness when `cost_k(T) < 2k²`, `|F(v)| ≤ k - 1` for every
`v ∉ S`, and no proper `C`-coloring of `G` respects `T`. -/
def Template.IsGood [Fintype V] (T : Template G C) (k : ℕ) : Prop :=
  T.cost k < 2 * k ^ 2 ∧ (∀ v, v ∉ T.S → (T.F v).card ≤ k - 1) ∧
    ¬ ∃ φ : G.Coloring C, T.Respects φ

theorem Template.isGood_iff [Fintype V] (T : Template G C) (k : ℕ) :
    T.IsGood k ↔
      T.cost k < 2 * k ^ 2 ∧ (∀ v, v ∉ T.S → (T.F v).card ≤ k - 1) ∧
        ¬ ∃ φ : G.Coloring C, T.Respects φ :=
  Iff.rfl

theorem Template.IsGood.isWitness [Fintype V] {T : Template G C} {k : ℕ}
    (hT : T.IsGood k) : T.IsWitness k :=
  ⟨hT.1, fun v hv ↦ (hT.2.1 v hv).trans (Nat.sub_le k 1), hT.2.2⟩

/-- A finite graph `G` is `(C, k)`-inextensible if it admits a witnessing `C`-template. -/
def IsInextensible (G : SimpleGraph V) (C : Type*) (k : ℕ) [Fintype V] : Prop :=
  ∃ T : Template G C, T.IsWitness k

theorem isInextensible_iff (G : SimpleGraph V) (C : Type*) (k : ℕ) [Fintype V] :
    IsInextensible G C k ↔ ∃ T : Template G C, T.IsWitness k :=
  Iff.rfl

/-- Transfer `IsInextensible` across a graph isomorphism. -/
theorem IsInextensible.of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {C : Type*} {k : ℕ}
    (h : IsInextensible G₁ C k) : IsInextensible G₂ C k := by
  classical
  rcases h with ⟨T, hcost, hF, hno⟩
  refine ⟨{
    S := T.S.map e.toEquiv.toEmbedding
    c := T.c.comp ⟨fun x ↦ ⟨e.symm x.1, by
      have hx := x.2
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨y, hy, hyx⟩
      rw [← hyx]
      simpa using hy⟩, fun hadj ↦ e.symm.map_rel_iff.mpr hadj⟩
    F := fun v ↦ T.F (e.symm v)
  }, ?_, ?_, ?_⟩
  · simp only [Template.cost_def, Finset.card_map, Template.forbiddenWeight_def]
    have hsum : ∑ v ∈ Finset.univ \ Finset.map e.toEquiv.toEmbedding T.S, (T.F (e.symm v)).card =
        ∑ v ∈ Finset.univ \ T.S, (T.F v).card := by
      refine Finset.sum_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map,
          Equiv.coe_toEmbedding, true_and, not_exists, not_and] at hv ⊢
        intro hmem
        exact hv (e.symm v) hmem (e.apply_symm_apply v)
      · intro u _ v _ huv
        exact e.symm.injective huv
      · intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
        refine ⟨e u, ?_, e.symm_apply_apply u⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map,
          Equiv.coe_toEmbedding, true_and, not_exists, not_and]
        intro w hw hwu
        exact hu (e.injective hwu ▸ hw)
      · intro _ _; rfl
    rw [hsum]
    exact hcost
  · intro v hv
    apply hF
    intro hmem
    exact hv (Finset.mem_map.mpr ⟨e.symm v, hmem, e.apply_symm_apply v⟩)
  · rintro ⟨φ, hφS, hφF⟩
    apply hno
    refine ⟨φ.comp e.toHom, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have h1 := hφS (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa using h1
    · have h1 := hφF (e v) (by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨w, hw, hwe⟩
        exact hv (e.injective hwe ▸ hw))
      simpa using h1

/-- A finite graph `H` is minimal `(C, k)`-inextensible if it is `(C, k)`-inextensible and no
proper induced subgraph of `H` is `(C, k)`-inextensible. -/
def IsMinInextensible (H : SimpleGraph V) (C : Type*) (k : ℕ) [Fintype V] : Prop :=
  IsInextensible H C k ∧ ∀ U : Finset V, (∃ v : V, v ∉ U) → ¬ IsInextensible (H.induce U) C k

theorem isMinInextensible_iff (H : SimpleGraph V) (C : Type*) (k : ℕ) [Fintype V] :
    IsMinInextensible H C k ↔
      IsInextensible H C k ∧
        ∀ U : Finset V, (∃ v : V, v ∉ U) → ¬ IsInextensible (H.induce U) C k :=
  Iff.rfl

/-- Every finite `(C, k)`-inextensible graph contains a minimal `(C, k)`-inextensible induced
subgraph. -/
theorem exists_isMinInextensible_induce [Fintype V] {G : SimpleGraph V} {C : Type*} {k : ℕ}
    (hG : IsInextensible G C k) :
    ∃ U : Finset V, IsMinInextensible (G.induce (U : Set V)) C k := by
  classical
  let P : ℕ → Prop :=
    fun n ↦ ∃ U : Finset V, U.card = n ∧ IsInextensible (G.induce (U : Set V)) C k
  have hP : ∃ n, P n := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, ?_⟩
    have e : G ≃g G.induce (Finset.univ : Finset V) :=
      { toFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact hG.of_iso e
  obtain ⟨U, hUcard, hUinext⟩ := Nat.find_spec hP
  refine ⟨U, hUinext, fun W ⟨x, hxW⟩ hW ↦ ?_⟩
  let Wf : Finset V := U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ W)
  have hWf_sub : Wf ⊆ U := Finset.filter_subset _ _
  have hx_not : x.1 ∉ Wf := by
    intro hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, _, hmem⟩ := hx
    exact hxW hmem
  have hWf_lt : Wf.card < U.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hWf_sub, fun heq ↦
      hx_not ((Finset.ext_iff.mp heq x.1).mpr x.2)⟩)
  have hto : ∀ y : ↑(W : Set U), y.1.1 ∈ Wf := fun y ↦ by
    simp only [Finset.mem_filter, Wf]
    exact ⟨y.1.2, y.1.2, y.2⟩
  have hinv : ∀ y : ↑(Wf : Set V), ∃ hy : y.1 ∈ U, (⟨y.1, hy⟩ : U) ∈ (W : Set U) := fun y ↦ by
    have hm := Finset.mem_filter.mp (Finset.mem_coe.mp y.2)
    exact hm.2
  let e : ((G.induce (U : Set V)).induce (W : Set U)) ≃g G.induce (Wf : Set V) :=
    { toFun := fun y ↦ ⟨y.1.1, Finset.mem_coe.mpr (hto y)⟩
      invFun := fun y ↦ ⟨⟨y.1, (hinv y).1⟩, (hinv y).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hlt : Wf.card < Nat.find hP := hUcard ▸ hWf_lt
  exact Nat.find_min hP hlt ⟨Wf, rfl, hW.of_iso e⟩

end TemplateDefs

section EmptyAndGoodTemplate

variable {V : Type*} {G : SimpleGraph V} {C : Type*}

/-- **Empty template lemma**: if `G` is not `|C|`-colorable and `k ≥ 1`, then `G` is
`(C, k)`-inextensible (witnessed by `S = ∅` and `F(v) = ∅`). -/
theorem isInextensible_of_not_colorable [Fintype V] [Fintype C] {k : ℕ} (hk : 1 ≤ k)
    (hnc : ¬ G.Colorable (Fintype.card C)) :
    IsInextensible G C k := by
  have hk2 : 0 < k * k := Nat.mul_pos hk hk
  have h0 : 0 < 2 * k ^ 2 := by
    rw [sq]
    omega
  refine ⟨{
    S := ∅
    c := SimpleGraph.Coloring.mk
      (fun x ↦ False.elim (Finset.notMem_empty x.1 (Finset.mem_coe.mp x.2)))
      (fun {x} ↦ False.elim (Finset.notMem_empty x.1 (Finset.mem_coe.mp x.2)))
    F := fun _ ↦ ∅
  }, ?_, ?_, ?_⟩
  · classical
    simpa [Template.cost_def, Template.forbiddenWeight_def] using h0
  · intro v _; simp
  · rintro ⟨φ, -⟩
    exact hnc φ.colorable

/-- **Empty template lemma (chromatic number form)**: if `|C| = χ(G) - 1` (i.e.
`χ(G) = |C| + 1`) and `k ≥ 1`, then `G` is `(C, k)`-inextensible. -/
theorem isInextensible_of_chromaticNumber_eq_add_one [Fintype V] [Fintype C] {k : ℕ}
    (hk : 1 ≤ k) (hchi : G.chromaticNumber = (Fintype.card C : ℕ∞) + 1) :
    IsInextensible G C k := by
  refine isInextensible_of_not_colorable hk (fun hcol ↦ ?_)
  have hle : G.chromaticNumber ≤ (Fintype.card C : ℕ∞) := hcol.chromaticNumber_le
  rw [hchi] at hle
  have hlt : (Fintype.card C : ℕ∞) < (Fintype.card C : ℕ∞) + 1 := by
    exact_mod_cast Nat.lt_succ_self (Fintype.card C)
  exact hlt.not_ge hle

/-- **Good template principle (maximal `|S|` form)**: if `k ≥ 1`, `|C| ≥ 3k - 1`, and `T` is a
`k`-witness for `(C, k)`-inextensibility maximizing `|T.S|` among all `k`-witnesses of `G`,
then `T` is a good `k`-witness (`|T.F v| ≤ k - 1` for every `v ∉ T.S`). -/
theorem isGood_of_isWitness_card_max [Fintype V] [Fintype C] {k : ℕ}
    (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C) {T : Template G C}
    (hTwit : T.IsWitness k) (hmax : ∀ T' : Template G C, T'.IsWitness k → T'.S.card ≤ T.S.card) :
    T.IsGood k := by
  classical
  refine ⟨hTwit.1, fun v hv ↦ ?_, hTwit.2.2⟩
  by_contra hlt
  have hF_eq : (T.F v).card = k := by
    have hle := hTwit.2.1 v hv
    omega
  have hcost_lt : k * T.S.card + k < 2 * k ^ 2 := by
    have hw : (T.F v).card ≤ T.forbiddenWeight Finset.univ := by
      rw [Template.forbiddenWeight_insert_sdiff T hv]
      omega
    calc
      k * T.S.card + k = k * T.S.card + (T.F v).card := by rw [hF_eq]
      _ ≤ k * T.S.card + T.forbiddenWeight Finset.univ := Nat.add_le_add_left hw _
      _ < 2 * k ^ 2 := hTwit.1
  have hS_le : T.S.card ≤ 2 * k - 2 := by
    have hmul : k * (T.S.card + 1) < k * (2 * k) := by
      calc
        k * (T.S.card + 1) = k * T.S.card + k := by rw [Nat.mul_add, Nat.mul_one]
        _ < 2 * k ^ 2 := hcost_lt
        _ = k * (2 * k) := by rw [sq, Nat.mul_left_comm]
    have hlt2k : T.S.card + 1 < 2 * k := (Nat.mul_lt_mul_left hk).mp hmul
    omega
  let used : Finset C :=
    (Finset.univ.image (fun x : T.S ↦ T.c x)) ∪ T.F v
  have hused_card : used.card ≤ T.S.card + k := by
    calc
      used.card ≤ (Finset.univ.image (fun x : T.S ↦ T.c x)).card + (T.F v).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset T.S).card + k := by
        rw [hF_eq]
        exact Nat.add_le_add_right Finset.card_image_le _
      _ = T.S.card + k := by simp
  have hused_lt : used.card < Fintype.card C := by
    have hsum : T.S.card + k < 3 * k - 1 := by omega
    exact lt_of_le_of_lt hused_card (lt_of_lt_of_le hsum hC)
  have hne_univ : used ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ] at hused_lt
    exact lt_irrefl _ hused_lt
  have hex : ∃ α : C, α ∉ used := by
    by_contra hnone
    push Not at hnone
    exact hne_univ (Finset.eq_univ_of_forall hnone)
  obtain ⟨α, hα_not⟩ := hex
  let T' : Template G C :=
    { S := insert v T.S
      c := SimpleGraph.Coloring.mk
        (fun x ↦ if hx : x.1 = v then α else
          T.c ⟨x.1, by
            have hxmem := Finset.mem_coe.mp x.2
            exact (Finset.mem_insert.mp hxmem).resolve_left hx⟩)
        (fun {x y} hadj ↦ by
          by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
          · exact absurd (Subtype.ext (hxv.trans hyv.symm)) hadj.ne
          · simp only [hxv, ↓reduceDIte, hyv]
            intro heq
            apply hα_not
            apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨y.1, ?_⟩, Finset.mem_univ _, heq.symm⟩
            exact (Finset.mem_insert.mp (Finset.mem_coe.mp y.2)).resolve_left hyv
          · simp only [hxv, ↓reduceDIte, hyv]
            intro heq
            apply hα_not
            apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨⟨x.1, ?_⟩, Finset.mem_univ _, heq⟩
            exact (Finset.mem_insert.mp (Finset.mem_coe.mp x.2)).resolve_left hxv
          · simp only [hxv, ↓reduceDIte, hyv]
            exact T.c.valid hadj)
      F := T.F }
  have hT'_cost : T'.cost k = T.cost k := by
    rw [Template.cost_def, Template.cost_def, Finset.card_insert_of_notMem hv,
      Template.forbiddenWeight_def, Template.forbiddenWeight_insert_sdiff T hv, hF_eq]
    change k * (T.S.card + 1) + ∑ u ∈ Finset.univ \ insert v T.S, (T.F u).card =
      k * T.S.card + (∑ u ∈ Finset.univ \ insert v T.S, (T.F u).card + k)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hT'_wit : T'.IsWitness k := by
    refine ⟨hT'_cost.symm ▸ hTwit.1, fun u hu ↦ ?_, ?_⟩
    · exact hTwit.2.1 u (fun hmem ↦ hu (Finset.mem_insert_of_mem hmem))
    · rintro ⟨φ, hφS, hφF⟩
      apply hTwit.2.2
      refine ⟨φ, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have huv : u ≠ v := fun heq ↦ hv (heq ▸ hu)
        have h1 := hφS u (Finset.mem_insert_of_mem hu)
        change φ u = dite (u = v) (fun _ ↦ α) (fun _ ↦ T.c ⟨u, hu⟩) at h1
        split_ifs at h1 with h
        · exact absurd h huv
        · exact h1
      · by_cases huv : u = v
        · subst huv
          have h1 := hφS u (Finset.mem_insert_self u T.S)
          change φ u = dite (u = u) (fun _ ↦ α) (fun h ↦ T.c ⟨u, _⟩) at h1
          split_ifs at h1 with h
          · rw [h1]
            exact fun hmem ↦ hα_not (Finset.mem_union_right _ hmem)
          · exact absurd rfl h
        · exact hφF u (by simp [T', huv, hu])
  have hle : T'.S.card ≤ T.S.card := hmax T' hT'_wit
  have hcard' : T'.S.card = T.S.card + 1 := Finset.card_insert_of_notMem hv
  omega

/-- **Good template principle (existence of maximal-`|S|` good witness)**: if `k ≥ 1`,
`|C| ≥ 3k - 1`, and `G` is `(C, k)`-inextensible, then there exists a `k`-witness `T`
maximizing `|T.S|` among all `k`-witnesses, and `T` is a good `k`-witness. -/
theorem exists_isWitness_card_max_isGood [Fintype V] [Fintype C] {k : ℕ}
    (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C) (hG : IsInextensible G C k) :
    ∃ T : Template G C,
      T.IsWitness k ∧ (∀ T' : Template G C, T'.IsWitness k → T'.S.card ≤ T.S.card) ∧
      T.IsGood k := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ T : Template G C, T.S.card = n ∧ T.IsWitness k
  have hne : {n : ℕ | P n}.Nonempty := by
    rcases hG with ⟨T, hT⟩
    exact ⟨T.S.card, T, rfl, hT⟩
  have hbdd : BddAbove {n : ℕ | P n} := ⟨Fintype.card V, by
    rintro n ⟨T, rfl, -⟩
    exact Finset.card_le_univ T.S⟩
  obtain ⟨T, hTS, hTwit⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ T' : Template G C, T'.IsWitness k → T'.S.card ≤ T.S.card := fun T' hT' ↦ by
    rw [hTS]
    exact le_csSup hbdd ⟨T', rfl, hT'⟩
  exact ⟨T, hTwit, hmax, isGood_of_isWitness_card_max hk hC hTwit hmax⟩

/-- **Good template principle (existential form)**: if `k ≥ 1`, `|C| ≥ 3k - 1`, and `G` is
`(C, k)`-inextensible, then `G` admits a good `k`-template `T`. -/
theorem exists_isGood_of_isInextensible [Fintype V] [Fintype C] {k : ℕ}
    (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ Fintype.card C) (hG : IsInextensible G C k) :
    ∃ T : Template G C, T.IsGood k := by
  obtain ⟨T, -, -, hT⟩ := exists_isWitness_card_max_isGood hk hC hG
  exact ⟨T, hT⟩

/-- **Counterexample for the good template principle without `|C| ≥ 3k - 1`**: for `G = K₃`,
`C = Fin 4`, `k = 2` (so `|C| = 4 < 3k - 1 = 5`), `G` is `(C, 2)`-inextensible, yet a witnessing
template maximizing `|S|` has `|S| = 2` and an uncolored vertex `2 ∉ S` with
`|F(2)| = 2 > k - 1 = 1`. -/
theorem not_goodTemplate_without_color_bound :
    let G : SimpleGraph (Fin 3) := ⊤
    IsInextensible G (Fin 4) 2 ∧
      ∃ T : Template G (Fin 4),
        T.IsWitness 2 ∧
        (∀ T' : Template G (Fin 4), T'.IsWitness 2 → T'.S.card ≤ T.S.card) ∧
        ∃ v ∉ T.S, 2 - 1 < (T.F v).card := by
  classical
  intro G
  let S₀ : Finset (Fin 3) := {0, 1}
  let T₀ : Template G (Fin 4) :=
    { S := S₀
      c := SimpleGraph.Coloring.mk
        (fun x ↦ if x.1 = 0 then (0 : Fin 4) else (1 : Fin 4))
        (fun {x y} hadj ↦ by
          have hne : x.1 ≠ y.1 := fun h ↦ hadj.ne (Subtype.ext h)
          rcases x with ⟨x, hx⟩
          rcases y with ⟨y, hy⟩
          have hx' : x ∈ S₀ := Finset.mem_coe.mp hx
          have hy' : y ∈ S₀ := Finset.mem_coe.mp hy
          fin_cases x <;> fin_cases y <;> simp_all [S₀])
      F := fun v ↦ if v = 2 then {2, 3} else ∅ }
  have hT₀_cost : T₀.cost 2 = 6 := by
    have hs : S₀.card = 2 := by decide
    have hw : T₀.forbiddenWeight Finset.univ = 2 := by
      rw [Template.forbiddenWeight_def]
      have hdiff : (Finset.univ \ S₀ : Finset (Fin 3)) = {2} := by decide
      rw [hdiff, Finset.sum_singleton]
      decide
    rw [Template.cost_def, hs, hw]
  have hT₀_wit : T₀.IsWitness 2 := by
    refine ⟨by rw [hT₀_cost]; decide, fun v hv ↦ ?_, ?_⟩
    · fin_cases v
      · exact absurd (by decide : (0 : Fin 3) ∈ S₀) hv
      · exact absurd (by decide : (1 : Fin 3) ∈ S₀) hv
      · decide
    · rintro ⟨φ, hφS, hφF⟩
      have h0 : φ 0 = 0 := by
        have h := hφS 0 (by decide)
        change φ 0 = (if (0 : Fin 3) = 0 then (0 : Fin 4) else 1) at h
        simpa using h
      have h1 : φ 1 = 1 := by
        have h := hφS 1 (by decide)
        change φ 1 = (if (1 : Fin 3) = 0 then (0 : Fin 4) else 1) at h
        simpa using h
      have h20 : φ 2 ≠ φ 0 := φ.valid (by decide : G.Adj 2 0)
      have h21 : φ 2 ≠ φ 1 := φ.valid (by decide : G.Adj 2 1)
      have h2F : φ 2 ∉ ({2, 3} : Finset (Fin 4)) := by
        simpa [T₀] using hφF 2 (by decide)
      rw [h0] at h20
      rw [h1] at h21
      have hlt : (φ 2).val < 4 := (φ 2).isLt
      have h0v : (φ 2).val ≠ 0 := fun hv ↦ h20 (Fin.ext hv)
      have h1v : (φ 2).val ≠ 1 := fun hv ↦ h21 (Fin.ext hv)
      have h2v : (φ 2).val ≠ 2 := fun hv ↦ h2F (by rw [show φ 2 = 2 from Fin.ext hv]; simp)
      have h3v : (φ 2).val ≠ 3 := fun hv ↦ h2F (by rw [show φ 2 = 3 from Fin.ext hv]; simp)
      omega
  refine ⟨⟨T₀, hT₀_wit⟩, T₀, hT₀_wit, fun T' hT' ↦ ?_, 2, by decide, by decide⟩
  have hS₀ : T₀.S.card = 2 := by decide
  rw [hS₀]
  by_contra hgt
  have h3 : T'.S.card = 3 := by
    have hle : T'.S.card ≤ 3 := (Finset.card_le_univ T'.S).trans_eq (Fintype.card_fin 3)
    omega
  have huniv : T'.S = Finset.univ := Finset.eq_univ_of_card T'.S (by simpa using h3)
  apply hT'.2.2
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ T'.c ⟨v, Finset.mem_coe.mpr (huniv ▸ Finset.mem_univ v)⟩)
    (fun {u v} hadj ↦ T'.c.valid hadj), ?_, ?_⟩
  · intro v hv
    rfl
  · intro v hv
    exact absurd (huniv ▸ Finset.mem_univ v) hv

/-- **Existential counterexample for the good template principle without `|C| ≥ 3k - 1`**: on
`G = K₃` with `C = Fin 4` and `k = 2` (`|C| = 4 < 3k - 1 = 5`), no `2`-template `T` can be good,
because every uncolored vertex sees at most `2` neighbors plus at most `1` forbidden color
(`2 + 1 < 4`), so `T` always extends greedily to a full respecting `4`-coloring. -/
theorem not_exists_isGood_without_color_bound :
    let G : SimpleGraph (Fin 3) := ⊤
    ¬ ∃ T : Template G (Fin 4), T.IsGood 2 := by
  classical
  intro G
  rintro ⟨T, -, hF, hno⟩
  have hext : ∀ (n : ℕ) (W : Finset (Fin 3)),
      (Finset.univ \ (T.S ∪ W)).card = n →
      ∀ cW : (G.induce ((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3))).Coloring (Fin 4),
        (∀ v (hv : v ∈ T.S) (hvW : v ∈ T.S ∪ W), cW ⟨v, hvW⟩ = T.c ⟨v, hv⟩) →
        (∀ v (hvW : v ∈ T.S ∪ W), v ∉ T.S → cW ⟨v, hvW⟩ ∉ T.F v) →
        ∃ φ : G.Coloring (Fin 4), T.Respects φ := by
    intro n
    induction n with
    | zero =>
      intro W hcard cW hcW_S hcW_F
      have huniv : T.S ∪ W = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact Finset.Subset.antisymm (Finset.subset_univ _) hcard
      refine ⟨SimpleGraph.Coloring.mk
        (fun v ↦ cW ⟨v, Finset.mem_coe.mpr (huniv ▸ Finset.mem_univ v)⟩)
        (fun {u v} hadj ↦ cW.valid hadj), fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · exact hcW_S v hv _
      · exact hcW_F v _ hv
    | succ n ih =>
      intro W hcard cW hcW_S hcW_F
      have hne : (Finset.univ \ (T.S ∪ W)).Nonempty :=
        Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
      obtain ⟨v, hv⟩ := hne
      have hv_not : v ∉ T.S ∪ W := (Finset.mem_sdiff.mp hv).2
      have hv_notS : v ∉ T.S := fun h ↦ hv_not (Finset.mem_union_left _ h)
      have hSW_sub : T.S ∪ W ⊆ Finset.univ.erase v := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hv_not (heq ▸ hu), Finset.mem_univ _⟩
      have hSW_card : (T.S ∪ W).card ≤ 2 := by
        have hle := Finset.card_le_card hSW_sub
        have her : (Finset.univ.erase v : Finset (Fin 3)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
        omega
      let used : Finset (Fin 4) :=
        (Finset.univ.image
          (fun x : ↥((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3)) ↦ cW x)) ∪ T.F v
      have hused_lt : used.card < Fintype.card (Fin 4) := by
        have h1 : used.card ≤
            (Finset.univ.image
              (fun x : ↥((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3)) ↦ cW x)).card +
              (T.F v).card := Finset.card_union_le _ _
        have h2 : (Finset.univ.image
            (fun x : ↥((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3)) ↦ cW x)).card ≤
            (T.S ∪ W).card := by
          calc
            _ ≤ (Finset.univ : Finset ↥((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3))).card :=
              Finset.card_image_le
            _ = (T.S ∪ W).card := by simp
        have hFv : (T.F v).card ≤ 1 := hF v hv_notS
        rw [Fintype.card_fin]
        omega
      have hex : ∃ α : Fin 4, α ∉ used := by
        by_contra hnone
        push Not at hnone
        have huniv : used = Finset.univ := Finset.eq_univ_of_forall hnone
        rw [huniv, Finset.card_univ] at hused_lt
        exact lt_irrefl _ hused_lt
      obtain ⟨α, hα⟩ := hex
      let W' : Finset (Fin 3) := insert v W
      have hSW'_eq : T.S ∪ W' = insert v (T.S ∪ W) := Finset.union_insert _ _ _
      have hcard' : (Finset.univ \ (T.S ∪ W')).card = n := by
        rw [hSW'_eq]
        have hs : Finset.univ \ (T.S ∪ W) =
            insert v (Finset.univ \ insert v (T.S ∪ W)) := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases huv : u = v <;> simp [huv, hv_not]
        rw [hs, Finset.card_insert_of_notMem (by simp)] at hcard
        omega
      have hmem_prev : ∀ {x : ↥((T.S ∪ W' : Finset (Fin 3)) : Set (Fin 3))},
          x.1 ≠ v → x.1 ∈ ((T.S ∪ W : Finset (Fin 3)) : Set (Fin 3)) := fun {x} hx ↦ by
        exact Finset.mem_coe.mpr
          ((Finset.mem_insert.mp (hSW'_eq ▸ Finset.mem_coe.mp x.2)).resolve_left hx)
      let cW' : (G.induce ((T.S ∪ W' : Finset (Fin 3)) : Set (Fin 3))).Coloring (Fin 4) :=
        SimpleGraph.Coloring.mk
          (fun x ↦ if hx : x.1 = v then α else cW ⟨x.1, hmem_prev hx⟩)
          (fun {x y} hadj ↦ by
            by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
            · exact absurd (Subtype.ext (hxv.trans hyv.symm)) hadj.ne
            · simp only [hxv, ↓reduceDIte, hyv]
              intro heq
              apply hα
              apply Finset.mem_union_left
              exact Finset.mem_image.mpr
                ⟨⟨y.1, hmem_prev hyv⟩, Finset.mem_univ _, heq.symm⟩
            · simp only [hxv, ↓reduceDIte, hyv]
              intro heq
              apply hα
              apply Finset.mem_union_left
              exact Finset.mem_image.mpr ⟨⟨x.1, hmem_prev hxv⟩, Finset.mem_univ _, heq⟩
            · simp only [hxv, ↓reduceDIte, hyv]
              exact cW.valid hadj)
      refine ih W' hcard' cW' (fun u huS hu' ↦ ?_) (fun u hu' hu_notS ↦ ?_)
      · have huv : u ≠ v := fun heq ↦ hv_notS (heq ▸ huS)
        change (if h : u = v then α else _) = T.c ⟨u, huS⟩
        simp only [huv, ↓reduceDIte]
        exact hcW_S u huS _
      · by_cases huv : u = v
        · subst huv
          change (if h : u = u then α else _) ∉ T.F u
          simp only [↓reduceDIte]
          exact fun hmem ↦ hα (Finset.mem_union_right _ hmem)
        · change (if h : u = v then α else _) ∉ T.F u
          simp only [huv, ↓reduceDIte]
          exact hcW_F u _ hu_notS
  let c0 : (G.induce ((T.S ∪ ∅ : Finset (Fin 3)) : Set (Fin 3))).Coloring (Fin 4) :=
    T.c.comp ⟨fun x ↦ ⟨x.1, by simpa using x.2⟩, fun hadj ↦ hadj⟩
  exact hno (hext (Finset.univ \ (T.S ∪ ∅)).card ∅ rfl c0
    (fun v hv _ ↦ rfl) (fun v hv1 hv2 ↦ absurd (by simpa using hv1) hv2))

end EmptyAndGoodTemplate

section InvariantG

/-- A graph `G` contains a `(k + 1)`-connected induced subgraph of chromatic number at least `m`. -/
def HasHighlyConnectedHighChromaticSubgraph {V : Type*} (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ W : Set V, (G.induce W).IsVertexConnected (k + 1 : ℕ) ∧
    (m : ℕ∞) ≤ (G.induce W).chromaticNumber

theorem hasHighlyConnectedHighChromaticSubgraph_def {V : Type*} (G : SimpleGraph V) (k m : ℕ) :
    HasHighlyConnectedHighChromaticSubgraph G k m ↔
      ∃ W : Set V, (G.induce W).IsVertexConnected (k + 1 : ℕ) ∧
        (m : ℕ∞) ≤ (G.induce W).chromaticNumber :=
  Iff.rfl

/-- Containment of a `(k + 1)`-connected induced subgraph of chromatic number at least `m` is
equivalent to containment of an arbitrary `(k + 1)`-connected subgraph `K : G.Subgraph` of
chromatic number at least `m`. -/
theorem hasHighlyConnectedHighChromaticSubgraph_iff_exists_subgraph {V : Type*}
    (G : SimpleGraph V) (k m : ℕ) :
    HasHighlyConnectedHighChromaticSubgraph G k m ↔
      ∃ K : G.Subgraph, K.coe.IsVertexConnected (k + 1 : ℕ) ∧
        (m : ℕ∞) ≤ K.coe.chromaticNumber := by
  constructor
  · rintro ⟨W, hconn, hchi⟩
    let K : G.Subgraph :=
      { verts := W
        Adj := fun u v ↦ u ∈ W ∧ v ∈ W ∧ G.Adj u v
        adj_sub := fun h ↦ h.2.2
        edge_vert := fun h ↦ h.1
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
    let e : G.induce W ≃g K.coe :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨a.2, b.2, h⟩⟩ }
    refine ⟨K, (e.isVertexConnected_iff.mpr hconn), ?_⟩
    rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hchi ⊢
    intro r ⟨col⟩
    exact hchi r ⟨col.comp e.toHom⟩
  · rintro ⟨K, hconn, hchi⟩
    have hle : K.coe ≤ G.induce K.verts := fun _ _ hadj ↦ K.adj_sub hadj
    refine ⟨K.verts, hconn.mono hle, ?_⟩
    rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hchi ⊢
    intro r ⟨col⟩
    exact hchi r ⟨col.comp ⟨id, fun hadj ↦ hle hadj⟩⟩

/-- `thomassenBound k m n` asserts that every graph (on a `Type` vertex set) with chromatic
number at least `n` contains a `(k + 1)`-connected induced subgraph with chromatic number at least
`m`. -/
def thomassenBound (k m n : ℕ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V),
    (n : ℕ∞) ≤ G.chromaticNumber → HasHighlyConnectedHighChromaticSubgraph G k m

theorem thomassenBound_def (k m n : ℕ) :
    thomassenBound k m n ↔
      ∀ {V : Type} (G : SimpleGraph V),
        (n : ℕ∞) ≤ G.chromaticNumber → HasHighlyConnectedHighChromaticSubgraph G k m :=
  Iff.rfl

/-- `thomassenG k m` is the chromatic-connectivity threshold `g(k, m)`: the least integer `n ≥ 1`
such that every graph with chromatic number at least `n` contains a `(k + 1)`-connected subgraph
with chromatic number at least `m`. -/
noncomputable def thomassenG (k m : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ thomassenBound k m n}

theorem thomassenG_def (k m : ℕ) :
    thomassenG k m = sInf {n : ℕ | 1 ≤ n ∧ thomassenBound k m n} :=
  rfl

theorem thomassenG_le_of_bound {k m n : ℕ} (hn1 : 1 ≤ n) (hb : thomassenBound k m n) :
    thomassenG k m ≤ n :=
  Nat.sInf_le ⟨hn1, hb⟩

end InvariantG

end Papers.arxiv_2605_02543
