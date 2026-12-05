module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Basic
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Core Definitions, Path Splicing, and Block Partitions for arXiv:2606.02279

This module defines the forbidden-subgraph families $P_3 + s P_1$ and $P_4 + s P_1$, the
$[s, t]$-graph condition, interval partitions of $\mathrm{range}(n) \setminus D$, induced subwalks
and single-interval splicing for Hamiltonian paths, disjoint-block splicing, and list-to-walk
construction of Hamiltonian paths.

## Main declarations

* `Papers.arxiv_2606_02279.p3PlusSP1`, `Papers.arxiv_2606_02279.p4PlusSP1`: the forbidden
  induced subgraph patterns $P_3 + s P_1$ and $P_4 + s P_1$ with monotonicity and containment
  relations.
* `Papers.arxiv_2606_02279.IsSTGraph`: the $[s, t]$-graph property and its connection to
  bounded independence number and induced $(s P_1)$-freeness.
* `Papers.arxiv_2606_02279.exists_interval_partition_sdiff`: decomposition of
  `Finset.range n \ D` into at most $|D \cap \mathrm{range}(n)| + 1$ ordered disjoint intervals.
* `Papers.arxiv_2606_02279.inducedSubwalk`, `Papers.arxiv_2606_02279.spliceSubwalk`: induced
  Hamiltonian subpaths on index intervals and single-interval subpath replacement.
* `Papers.arxiv_2606_02279.blockSet`, `Papers.arxiv_2606_02279.spliceBlocks`: disjoint-block
  decomposition and injective block splicing of Hamiltonian paths.
* `Papers.arxiv_2606_02279.walkOfHamList`: construction of a Hamiltonian walk from a valid
  vertex list.

## Source correspondence

* Section 1 (`[s,t]`-graphs, $P_3 + s P_1$, $P_4 + s P_1$): `p3PlusSP1`, `p4PlusSP1`, `IsSTGraph`.
* Section 3 (`lem:pathToCycles`, `A_1, ..., A_q` interval decomposition and subpath replacement):
  `exists_interval_partition_sdiff`, `inducedSubwalk`, `spliceSubwalk`, `blockSet`, `spliceBlocks`.
* Section 4 (2-switches and rerouting paths from vertex lists): `walkOfHamList`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset Function

/-! ### 1. Forbidden-Subgraph Patterns and `[s, t]`-Graphs -/

section ForbiddenPatterns

/-- The graph $P_3 + s P_1$, formed as the disjoint sum of `pathGraph 3` and `s` isolated
vertices. -/
def p3PlusSP1 (s : ℕ) : SimpleGraph (Fin 3 ⊕ Fin s) :=
  SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin s))

lemma p3PlusSP1_def (s : ℕ) :
    p3PlusSP1 s = (SimpleGraph.pathGraph 3 ⊕g (⊥ : SimpleGraph (Fin s))) := rfl

/-- The graph $P_4 + s P_1$, formed as the disjoint sum of `pathGraph 4` and `s` isolated
vertices. -/
def p4PlusSP1 (s : ℕ) : SimpleGraph (Fin 4 ⊕ Fin s) :=
  SimpleGraph.pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin s))

lemma p4PlusSP1_def (s : ℕ) :
    p4PlusSP1 s = (SimpleGraph.pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin s))) := rfl

private def sumBotZeroIso {W : Type*} (H : SimpleGraph W) :
    (H ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g H where
  toEquiv := Equiv.sumEmpty W (Fin 0)
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v
    · simp
    · exact Fin.elim0 v
    · exact Fin.elim0 u
    · exact Fin.elim0 u

/-- A graph is induced-`(P_3 + 0 P_1)`-free if and only if it is induced-`P_3`-free. -/
theorem isInducedSubgraphFree_p3PlusSP1_zero_iff {V : Type*} (G : SimpleGraph V) :
    G.IsInducedSubgraphFree (p3PlusSP1 0) ↔
      G.IsInducedSubgraphFree (SimpleGraph.pathGraph 3) :=
  Iso.isInducedSubgraphFree_iff_right G (sumBotZeroIso (SimpleGraph.pathGraph 3))

/-- A graph is induced-`(P_4 + 0 P_1)`-free if and only if it is induced-`P_4`-free. -/
theorem isInducedSubgraphFree_p4PlusSP1_zero_iff {V : Type*} (G : SimpleGraph V) :
    G.IsInducedSubgraphFree (p4PlusSP1 0) ↔
      G.IsInducedSubgraphFree (SimpleGraph.pathGraph 4) :=
  Iso.isInducedSubgraphFree_iff_right G (sumBotZeroIso (SimpleGraph.pathGraph 4))

private def botEmbLe {s t : ℕ} (hst : s ≤ t) :
    (⊥ : SimpleGraph (Fin s)) ↪g (⊥ : SimpleGraph (Fin t)) where
  toEmbedding := Fin.castLEEmb hst
  map_rel_iff' := by simp

private def pathGraphEmbLe {m n : ℕ} (hmn : m ≤ n) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toEmbedding := Fin.castLEEmb hmn
  map_rel_iff' {u v} := by simp [pathGraph_adj]

/-- For `s ≤ t`, `P_3 + s P_1` embeds as an induced subgraph into `P_3 + t P_1`. -/
theorem p3PlusSP1_mono_le {s t : ℕ} (hst : s ≤ t) : p3PlusSP1 s ⊴ p3PlusSP1 t :=
  (Embedding.sum Embedding.refl (botEmbLe hst)).isIndContained

/-- For `s ≤ t`, `P_4 + s P_1` embeds as an induced subgraph into `P_4 + t P_1`. -/
theorem p4PlusSP1_mono_le {s t : ℕ} (hst : s ≤ t) : p4PlusSP1 s ⊴ p4PlusSP1 t :=
  (Embedding.sum Embedding.refl (botEmbLe hst)).isIndContained

/-- Induced-`(P_3 + s P_1)`-freeness is monotone in `s`. -/
theorem IsInducedSubgraphFree.mono_p3PlusSP1 {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : G.IsInducedSubgraphFree (p3PlusSP1 s)) (hst : s ≤ t) :
    G.IsInducedSubgraphFree (p3PlusSP1 t) :=
  h.mono_right (p3PlusSP1_mono_le hst)

/-- Induced-`(P_4 + s P_1)`-freeness is monotone in `s`. -/
theorem IsInducedSubgraphFree.mono_p4PlusSP1 {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : G.IsInducedSubgraphFree (p4PlusSP1 s)) (hst : s ≤ t) :
    G.IsInducedSubgraphFree (p4PlusSP1 t) :=
  h.mono_right (p4PlusSP1_mono_le hst)

/-- For every `s : ℕ`, `P_3 + s P_1` is an induced subgraph of `P_4 + s P_1`. -/
theorem p3PlusSP1_isIndContained_p4PlusSP1 (s : ℕ) : p3PlusSP1 s ⊴ p4PlusSP1 s :=
  (Embedding.sum (pathGraphEmbLe (by decide : 3 ≤ 4)) Embedding.refl).isIndContained

/-- Induced-`(P_3 + s P_1)`-freeness implies induced-`(P_4 + s P_1)`-freeness. -/
theorem isInducedSubgraphFree_p4PlusSP1_of_p3PlusSP1 {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (h : G.IsInducedSubgraphFree (p3PlusSP1 s)) :
    G.IsInducedSubgraphFree (p4PlusSP1 s) :=
  h.mono_right (p3PlusSP1_isIndContained_p4PlusSP1 s)

/-- Construct an induced embedding of `P_3 + s P_1` into `G`, contradicting freeness, from an
induced `P_3` `(x, y, z)` and an `s`-element independent set `f : Fin s → V` isolated from it. -/
theorem not_isInducedSubgraphFree_p3PlusSP1_of {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬G.Adj x z) (hxne : x ≠ z)
    (f : Fin s → V) (hf_inj : Function.Injective f)
    (hf_ind : ∀ i j, ¬G.Adj (f i) (f j))
    (hf_disj : ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ≠ z)
    (hf_noedge : ∀ i, ¬G.Adj x (f i) ∧ ¬G.Adj y (f i) ∧ ¬G.Adj z (f i)) :
    ¬G.IsInducedSubgraphFree (p3PlusSP1 s) := by
  rw [isInducedSubgraphFree_iff]
  intro hfree
  let g : Fin 3 ⊕ Fin s → V
    | .inl 0 => x
    | .inl 1 => y
    | .inl 2 => z
    | .inr i => f i
  have g_inj : Function.Injective g := by
    rintro (a | i) (b | j) h
    · fin_cases a <;> fin_cases b <;> simp_all [g, hxy.ne, hyz.ne]
    · fin_cases a <;> simp only [g] at h <;> exact absurd h.symm (by
        first | exact (hf_disj j).1 | exact (hf_disj j).2.1 | exact (hf_disj j).2.2)
    · fin_cases b <;> simp only [g] at h <;> exact absurd h (by
        first | exact (hf_disj i).1 | exact (hf_disj i).2.1 | exact (hf_disj i).2.2)
    · exact congrArg Sum.inr (hf_inj h)
  have g_emb : p3PlusSP1 s ↪g G :=
    { toFun := g
      inj' := g_inj
      map_rel_iff' := by
        have hzx : ¬G.Adj z x := fun h ↦ hxz h.symm
        have hfx : ∀ i, ¬G.Adj (f i) x := fun i h ↦ (hf_noedge i).1 h.symm
        have hfy : ∀ i, ¬G.Adj (f i) y := fun i h ↦ (hf_noedge i).2.1 h.symm
        have hfz : ∀ i, ¬G.Adj (f i) z := fun i h ↦ (hf_noedge i).2.2 h.symm
        rintro (a | i) (b | j)
        · fin_cases a <;> fin_cases b <;>
            simp [g, p3PlusSP1, pathGraph_adj, hxy, hxy.symm, hyz, hyz.symm, hxz, hzx]
        · fin_cases a <;> simp [g, p3PlusSP1, (hf_noedge j).1, (hf_noedge j).2.1,
            (hf_noedge j).2.2]
        · fin_cases b <;> simp [g, p3PlusSP1, hfx i, hfy i, hfz i]
        · simp [g, p3PlusSP1, hf_ind i j] }
  exact hfree.false g_emb

/-- Construct an induced embedding of `P_4 + s P_1` into `G`, contradicting freeness, from an
induced `P_4` `(w, x, y, z)` and an `s`-element independent set `f : Fin s → V` isolated from it. -/
theorem not_isInducedSubgraphFree_p4PlusSP1_of {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {w x y z : V} (hwx : G.Adj w x) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hwy : ¬G.Adj w y) (hwz : ¬G.Adj w z) (hxz : ¬G.Adj x z)
    (f : Fin s → V) (hf_inj : Function.Injective f)
    (hf_ind : ∀ i j, ¬G.Adj (f i) (f j))
    (hf_disj : ∀ i, f i ≠ w ∧ f i ≠ x ∧ f i ≠ y ∧ f i ≠ z)
    (hf_noedge : ∀ i, ¬G.Adj w (f i) ∧ ¬G.Adj x (f i) ∧ ¬G.Adj y (f i) ∧ ¬G.Adj z (f i)) :
    ¬G.IsInducedSubgraphFree (p4PlusSP1 s) := by
  rw [isInducedSubgraphFree_iff]
  intro hfree
  let g : Fin 4 ⊕ Fin s → V
    | .inl 0 => w
    | .inl 1 => x
    | .inl 2 => y
    | .inl 3 => z
    | .inr i => f i
  have g_inj : Function.Injective g := by
    have hnwz : w ≠ z := fun h ↦ hwy (h ▸ hyz.symm)
    rintro (a | i) (b | j) h
    · fin_cases a <;> fin_cases b <;> simp_all [g, hnwz.symm]
    · fin_cases a <;> simp only [g] at h <;> exact absurd h.symm (by
        first | exact (hf_disj j).1 | exact (hf_disj j).2.1 |
          exact (hf_disj j).2.2.1 | exact (hf_disj j).2.2.2)
    · fin_cases b <;> simp only [g] at h <;> exact absurd h (by
        first | exact (hf_disj i).1 | exact (hf_disj i).2.1 |
          exact (hf_disj i).2.2.1 | exact (hf_disj i).2.2.2)
    · exact congrArg Sum.inr (hf_inj h)
  have g_emb : p4PlusSP1 s ↪g G :=
    { toFun := g
      inj' := g_inj
      map_rel_iff' := by
        have hyw : ¬G.Adj y w := fun h ↦ hwy h.symm
        have hzw : ¬G.Adj z w := fun h ↦ hwz h.symm
        have hzx : ¬G.Adj z x := fun h ↦ hxz h.symm
        have hfw : ∀ i, ¬G.Adj (f i) w := fun i h ↦ (hf_noedge i).1 h.symm
        have hfx : ∀ i, ¬G.Adj (f i) x := fun i h ↦ (hf_noedge i).2.1 h.symm
        have hfy : ∀ i, ¬G.Adj (f i) y := fun i h ↦ (hf_noedge i).2.2.1 h.symm
        have hfz : ∀ i, ¬G.Adj (f i) z := fun i h ↦ (hf_noedge i).2.2.2 h.symm
        rintro (a | i) (b | j)
        · fin_cases a <;> fin_cases b <;>
            simp [g, p4PlusSP1, pathGraph_adj, hwx, hwx.symm, hxy, hxy.symm, hyz, hyz.symm,
              hwy, hyw, hwz, hzw, hxz, hzx]
        · fin_cases a <;> simp [g, p4PlusSP1, (hf_noedge j).1, (hf_noedge j).2.1,
            (hf_noedge j).2.2.1, (hf_noedge j).2.2.2]
        · fin_cases b <;> simp [g, p4PlusSP1, hfw i, hfx i, hfy i, hfz i]
        · simp [g, p4PlusSP1, hf_ind i j] }
  exact hfree.false g_emb

end ForbiddenPatterns

section STGraphs

/-- A simple graph `G` is an **`[s, t]`-graph** if every `s`-element vertex subset induces at
least `t` edges. -/
def IsSTGraph {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∀ S : Finset V, S.card = s → t ≤ (G.induce (S : Set V)).edgeSet.ncard

lemma isSTGraph_def {V : Type*} (G : SimpleGraph V) (s t : ℕ) :
    IsSTGraph G s t =
      (∀ S : Finset V, S.card = s → t ≤ (G.induce (S : Set V)).edgeSet.ncard) := rfl

@[simp, grind =]
theorem isSTGraph_iff {V : Type*} (G : SimpleGraph V) (s t : ℕ) :
    IsSTGraph G s t ↔
      ∀ S : Finset V, S.card = s → t ≤ (G.induce (S : Set V)).edgeSet.ncard :=
  Iff.rfl

/-- Decidable `edgeFinset.card` characterization of `IsSTGraph`. -/
theorem isSTGraph_iff_card_edgeFinset {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) :
    IsSTGraph G s t ↔
      ∀ S : Finset V, S.card = s → t ≤ (G.induce (S : Set V)).edgeFinset.card := by
  simp only [isSTGraph_iff]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card' (G.induce (S : Set V)).edgeSet, edgeFinset]

/-- Monotonicity of `IsSTGraph` in the edge threshold `t`. -/
theorem IsSTGraph.mono_right {V : Type*} {G : SimpleGraph V} {s t t' : ℕ}
    (h : IsSTGraph G s t) (ht : t' ≤ t) : IsSTGraph G s t' :=
  fun S hS ↦ le_trans ht (h S hS)

/-- The `[s, t]`-graph property is hereditary under taking induced subgraphs. -/
theorem IsSTGraph.induce {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : IsSTGraph G s t) (U : Set V) : IsSTGraph (G.induce U) s t := by
  classical
  intro S hS
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS' : S'.card = s := by simpa [S'] using hS
  have heq : (G.induce (S' : Set V)).edgeSet.ncard =
      ((G.induce U).induce (S : Set U)).edgeSet.ncard := by
    let e : ((G.induce U).induce (S : Set U)) ≃g G.induce (S' : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, by simp [S']⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          have hy := y.2
          simp only [S', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
            Finset.mem_coe] at hy
          obtain ⟨z, _, hzx⟩ := hy
          rw [← hzx]
          exact z.2⟩, by
          have hy := y.2
          simp only [S', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
            Finset.mem_coe] at hy
          obtain ⟨z, hz, hzx⟩ := hy
          simp only [Finset.mem_coe]
          convert hz using 1
          exact Subtype.ext hzx.symm⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    congr 1
    refine Set.ext fun x ↦ ?_
    rw [Set.mem_image]
    constructor
    · intro hx
      refine ⟨Sym2.map e.symm x, e.symm.map_mem_edgeSet_iff.mpr hx, ?_⟩
      induction x using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff]
      exact Or.inl ⟨e.apply_symm_apply a, e.apply_symm_apply b⟩
    · rintro ⟨y, hy, hyx⟩
      rw [← hyx]
      exact e.map_mem_edgeSet_iff.mpr hy
  rw [← heq]
  exact h S' hS'

/-- Every `[s, t]`-graph with `1 ≤ t` is induced-`(s P_1)`-free. -/
theorem IsSTGraph.isInducedSubgraphFree_bot {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : IsSTGraph G s t) (ht : 1 ≤ t) :
    G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)) := by
  classical
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hle := h S hScard
  have hemp : (G.induce (S : Set V)).edgeSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet, induce_adj] at he
    have hx := x.2
    have hy := y.2
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    have hbot : (⊥ : SimpleGraph (Fin s)).Adj i j := f.map_rel_iff.mp (hi ▸ hj ▸ he)
    exact hbot
  rw [hemp, Set.ncard_empty] at hle
  omega

/-- A finite graph is induced-`⊥_{Fin (s + 1)}`-free if and only if `G.indepNum ≤ s`. -/
theorem indepNum_le_iff_isInducedSubgraphFree_bot {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : ℕ) :
    G.indepNum ≤ s ↔ G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1))) := by
  classical
  constructor
  · intro hind
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    let I : Finset V := Finset.univ.image f
    have hI : G.IsIndepSet (I : Set V) := by
      intro x hx y hy _ hadj
      simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact (f.map_rel_iff.mp hadj : (⊥ : SimpleGraph (Fin (s + 1))).Adj i j)
    have hcard : I.card = s + 1 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hle := hI.card_le_indepNum
    omega
  · intro hfree
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    exact hfree.card_le_of_isIndepSet hI.isIndepSet

/-- A finite graph is an `[s + 1, 1]`-graph if and only if `G.indepNum ≤ s`. -/
theorem isSTGraph_succ_one_iff_indepNum_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (s : ℕ) :
    IsSTGraph G (s + 1) 1 ↔ G.indepNum ≤ s := by
  classical
  constructor
  · intro hst
    exact (indepNum_le_iff_isInducedSubgraphFree_bot G s).mpr
      (hst.isInducedSubgraphFree_bot le_rfl)
  · intro hind S hScard
    by_contra! hlt
    have hzero : (G.induce (S : Set V)).edgeSet.ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hzero
    have hI : G.IsIndepSet (S : Set V) := by
      intro x hx y hy _ hadj
      have hmem : s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)) ∈ (G.induce (S : Set V)).edgeSet := hadj
      rw [hzero] at hmem
      exact hmem
    have hle := hI.card_le_indepNum
    omega

end STGraphs

/-! ### 2. Interval Partitions of `Finset.range n \ D` -/

section IntervalPartition

private lemma exists_interval_partition_sdiff_aux (n : ℕ) (D : Finset ℕ) :
    ∃ L : List (ℕ × ℕ),
      (∀ ab ∈ L, ab.1 ≤ ab.2 ∧ ab.2 < n) ∧
      L.Pairwise (fun x y ↦ x.2 < y.1) ∧
      (∀ k, k ∈ Finset.range n \ D ↔ ∃ ab ∈ L, ab.1 ≤ k ∧ k ≤ ab.2) ∧
      L.length + (if 0 < n ∧ n - 1 ∉ D then 0 else 1) ≤
        (D ∩ Finset.range n).card + 1 := by
  induction n with
  | zero =>
    refine ⟨[], by simp, List.Pairwise.nil, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨L, hbound, hpair, hcov, hlen⟩ := ih
    by_cases hnD : n ∈ D
    · have hDcard : (D ∩ Finset.range (n + 1)).card = (D ∩ Finset.range n).card + 1 := by
        rw [Finset.range_add_one, Finset.inter_insert_of_mem hnD, Finset.card_insert_of_notMem]
        simp
      have hrng : Finset.range (n + 1) \ D = Finset.range n \ D := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hk, hkD⟩
          exact ⟨lt_of_le_of_ne hk (fun h ↦ hkD (h ▸ hnD)), hkD⟩
        · rintro ⟨hk, hkD⟩
          exact ⟨le_of_lt hk, hkD⟩
      refine ⟨L, fun ab hab ↦ ⟨(hbound ab hab).1, lt_trans (hbound ab hab).2 (Nat.lt_succ_self n)⟩,
        hpair, fun k ↦ ?_, ?_⟩
      · rw [hrng]
        exact hcov k
      · split_ifs with hcond
        · simp only [Nat.add_sub_cancel] at hcond
          exact absurd hnD hcond.2
        · have : L.length ≤ (D ∩ Finset.range n).card + 1 := by
            split_ifs at hlen <;> omega
          omega
    · have hDcard : (D ∩ Finset.range (n + 1)).card = (D ∩ Finset.range n).card := by
        rw [Finset.range_add_one, Finset.inter_insert_of_notMem hnD]
      by_cases hprev : 0 < n ∧ n - 1 ∉ D
      · have hne : L ≠ [] := by
          intro hL
          have hmem : n - 1 ∈ Finset.range n \ D :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hprev.2⟩
          obtain ⟨ab, hab, _⟩ := (hcov (n - 1)).mp hmem
          simp [hL] at hab
        have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
        let last := L.getLast hne
        have hlast_mem : last ∈ L := List.getLast_mem hne
        have hlast_eq : last.2 = n - 1 := by
          have hmem : n - 1 ∈ Finset.range n \ D :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hprev.2⟩
          obtain ⟨ab, hab, hab1, hab2⟩ := (hcov (n - 1)).mp hmem
          have hle_last : ab.2 ≤ last.2 := by
            by_cases heq : ab = last
            · rw [heq]
            · have hmem_dl : ab ∈ L.dropLast := by
                rw [hsplit, List.mem_append, List.mem_singleton] at hab
                exact hab.resolve_right heq
              have hpair' : (L.dropLast ++ [last]).Pairwise (fun x y ↦ x.2 < y.1) :=
                hsplit ▸ hpair
              rw [List.pairwise_append] at hpair'
              have hlt : ab.2 < last.1 := hpair'.2.2 ab hmem_dl last (List.mem_singleton.mpr rfl)
              exact le_of_lt (lt_of_lt_of_le hlt (hbound last hlast_mem).1)
          have hlt_n := (hbound last hlast_mem).2
          omega
        refine ⟨L.dropLast ++ [(last.1, n)], fun ab hab ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hab
          rcases hab with hab | h_eq
          · have habL : ab ∈ L := List.dropLast_subset L hab
            exact ⟨(hbound ab habL).1, lt_trans (hbound ab habL).2 (Nat.lt_succ_self n)⟩
          · rw [h_eq]
            have h1 := (hbound last hlast_mem).1
            exact ⟨by omega, Nat.lt_succ_self n⟩
        · have hpair' : (L.dropLast ++ [last]).Pairwise (fun x y ↦ x.2 < y.1) :=
            hsplit ▸ hpair
          rw [List.pairwise_append] at hpair' ⊢
          refine ⟨hpair'.1, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          exact hpair'.2.2 x hx last (List.mem_singleton.mpr rfl)
        · simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff, List.mem_append,
            List.mem_singleton]
          constructor
          · rintro ⟨hk, hkD⟩
            rcases lt_or_eq_of_le hk with hlt | hkn
            · obtain ⟨ab, hab, h1, h2⟩ := (hcov k).mp (Finset.mem_sdiff.mpr
                ⟨Finset.mem_range.mpr hlt, hkD⟩)
              rw [hsplit, List.mem_append, List.mem_singleton] at hab
              rcases hab with hab | h_eq
              · exact ⟨ab, Or.inl hab, h1, h2⟩
              · rw [h_eq] at h1
                exact ⟨(last.1, n), Or.inr rfl, h1, le_of_lt hlt⟩
            · rw [hkn]
              exact ⟨(last.1, n), Or.inr rfl,
                by have := (hbound last hlast_mem).1; omega, le_rfl⟩
          · rintro ⟨ab, hab | h_eq, h1, h2⟩
            · have habL : ab ∈ L := List.dropLast_subset L hab
              have hk' := (hcov k).mpr ⟨ab, habL, h1, h2⟩
              rw [Finset.mem_sdiff, Finset.mem_range] at hk'
              exact ⟨le_of_lt hk'.1, hk'.2⟩
            · rw [h_eq] at h1 h2
              dsimp only at h1 h2
              rcases lt_or_eq_of_le h2 with hlt | rfl
              · have hkL : last.1 ≤ k ∧ k ≤ last.2 := ⟨h1, by omega⟩
                have hk' := (hcov k).mpr ⟨last, hlast_mem, hkL.1, hkL.2⟩
                rw [Finset.mem_sdiff, Finset.mem_range] at hk'
                exact ⟨le_of_lt hk'.1, hk'.2⟩
              · exact ⟨le_rfl, hnD⟩
        · have hlen_eq : (L.dropLast ++ [(last.1, n)]).length = L.length := by
            rw [List.length_append, List.length_singleton, List.length_dropLast]
            have : 0 < L.length := List.length_pos_of_ne_nil hne
            omega
          rw [hlen_eq, hDcard]
          split_ifs at hlen ⊢ with hcond
          · exact hlen
          · simp only [Nat.add_sub_cancel] at hcond
            exact absurd ⟨Nat.zero_lt_succ n, hnD⟩ hcond
      · refine ⟨L ++ [(n, n)], fun ab hab ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hab
          rcases hab with hab | h_eq
          · exact ⟨(hbound ab hab).1, lt_trans (hbound ab hab).2 (Nat.lt_succ_self n)⟩
          · rw [h_eq]
            exact ⟨le_rfl, Nat.lt_succ_self n⟩
        · rw [List.pairwise_append]
          refine ⟨hpair, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          exact (hbound x hx).2
        · simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff, List.mem_append,
            List.mem_singleton]
          constructor
          · rintro ⟨hk, hkD⟩
            rcases lt_or_eq_of_le hk with hlt | hkn
            · obtain ⟨ab, hab, h1, h2⟩ := (hcov k).mp (Finset.mem_sdiff.mpr
                ⟨Finset.mem_range.mpr hlt, hkD⟩)
              exact ⟨ab, Or.inl hab, h1, h2⟩
            · rw [hkn]
              exact ⟨(n, n), Or.inr rfl, le_rfl, le_rfl⟩
          · rintro ⟨ab, hab | h_eq, h1, h2⟩
            · have hk' := (hcov k).mpr ⟨ab, hab, h1, h2⟩
              rw [Finset.mem_sdiff, Finset.mem_range] at hk'
              exact ⟨le_of_lt hk'.1, hk'.2⟩
            · rw [h_eq] at h1 h2
              dsimp only at h1 h2
              have : k = n := by omega
              subst this
              exact ⟨le_rfl, hnD⟩
        · rw [List.length_append, List.length_singleton, hDcard]
          split_ifs at hlen
          split_ifs with hcond
          · omega
          · simp only [Nat.add_sub_cancel] at hcond
            exact absurd ⟨Nat.zero_lt_succ n, hnD⟩ hcond

/-- Any finite set `Finset.range n \ D` decomposes into a strictly ordered list of pairwise
disjoint intervals `[a, b]` of length at most `(D ∩ Finset.range n).card + 1`. -/
theorem exists_interval_partition_sdiff (n : ℕ) (D : Finset ℕ) :
    ∃ L : List (ℕ × ℕ),
      (∀ ab ∈ L, ab.1 ≤ ab.2 ∧ ab.2 < n) ∧
      L.Pairwise (fun x y ↦ x.2 < y.1) ∧
      (∀ k, k ∈ Finset.range n \ D ↔ ∃ ab ∈ L, ab.1 ≤ k ∧ k ≤ ab.2) ∧
      L.length ≤ (D ∩ Finset.range n).card + 1 := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_interval_partition_sdiff_aux n D
  refine ⟨L, h1, h2, h3, ?_⟩
  omega

end IntervalPartition

/-! ### 3. Induced Subwalks and Single-Interval Subpath Splicing -/

section SubpathSplicing

private lemma drop_take_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (a b k : ℕ) :
    ((p.take b).drop a).getVert k = p.getVert (min b (a + k)) := by
  rw [Walk.drop_getVert, Walk.take_getVert]

private lemma drop_take_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {a b : ℕ} (hb : b ≤ p.length) :
    ((p.take b).drop a).length = b - a := by
  rw [Walk.drop_length, Walk.take_length, Nat.min_eq_left hb]

lemma drop_take_support_mem_Icc {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} (p : G.Walk u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    ∀ x ∈ (((p.take b).drop a).copy (by simp [hab] : (p.take b).getVert a = p.getVert a)
        rfl).support,
      x ∈ (((Finset.Icc a b).image p.getVert : Finset V) : Set V) := by
  intro x hx
  rw [Walk.support_copy] at hx
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [drop_take_length p hb] at hk_le
  rw [drop_take_getVert p a b k, Nat.min_eq_right (by omega)] at hk_eq
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk_eq⟩

private lemma getVert_mem_Icc_image {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} (p : G.Walk u v) {a b i : ℕ} (hai : a ≤ i) (hib : i ≤ b) :
    p.getVert i ∈ (((Finset.Icc a b).image p.getVert : Finset V) : Set V) :=
  Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hai, hib⟩))

/-- The canonical induced subpath of `p : G.Walk u v` on the vertex interval `[a, b]`. -/
def inducedSubwalk {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) :
    (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩ :=
  ((((p.take b).drop a).copy (by simp [hab] : (p.take b).getVert a = p.getVert a) rfl).induce
    (((Finset.Icc a b).image p.getVert : Finset V) : Set V)
    (drop_take_support_mem_Icc p hab hb)).copy rfl rfl

theorem inducedSubwalk_map {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) :
    ((inducedSubwalk p a b hab hb).map
      (Embedding.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).toHom).copy
      (by simp) (by simp) =
      ((p.take b).drop a).copy (by simp [hab] : (p.take b).getVert a = p.getVert a) rfl := by
  apply Walk.ext_support
  rw [Walk.support_copy, Walk.support_map]
  dsimp only [inducedSubwalk]
  rw [Walk.support_copy, Walk.support_induce]
  change (List.pmap (fun x h ↦ ⟨x, h⟩) _ _).map Subtype.val = _
  rw [List.map_pmap]
  simp

theorem inducedSubwalk_length {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) :
    (inducedSubwalk p a b hab hb).length = b - a := by
  have h := congrArg Walk.length (inducedSubwalk_map p a b hab hb)
  rw [Walk.length_copy, Walk.length_map, Walk.length_copy, drop_take_length p hb] at h
  exact h

/-- If `p` is a path (or Hamiltonian walk), then `inducedSubwalk p a b hab hb` is a Hamiltonian
walk in the induced subgraph on `((Finset.Icc a b).image p.getVert)`. -/
theorem inducedSubwalk_isHamiltonian {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ p.length) :
    (inducedSubwalk p a b hab hb).IsHamiltonian := by
  let S := (Finset.Icc a b).image p.getVert
  have hpath_drop :
      (((p.take b).drop a).copy (by simp [hab] : (p.take b).getVert a = p.getVert a) rfl).IsPath :=
    by rw [Walk.isPath_copy]; exact (hp.take b).drop a
  have hmap_eq := congrArg Walk.support (inducedSubwalk_map p a b hab hb)
  rw [Walk.support_copy] at hmap_eq
  have hpath : (inducedSubwalk p a b hab hb).IsPath := by
    rw [Walk.isPath_def]
    have hmap : ((inducedSubwalk p a b hab hb).map
        (Embedding.induce (S : Set V)).toHom).support.Nodup := by
      rw [hmap_eq]
      exact hpath_drop.support_nodup
    rw [Walk.support_map] at hmap
    exact hmap.of_map Subtype.val
  refine hpath.isHamiltonian_of_mem fun ⟨x, hx⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_image] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [Finset.mem_Icc] at hi
  have hin : p.getVert i ∈
      ((inducedSubwalk p a b hab hb).map (Embedding.induce (S : Set V)).toHom).support := by
    rw [hmap_eq, Walk.support_copy]
    refine Walk.mem_support_iff_exists_getVert.mpr ⟨i - a, ?_, ?_⟩
    · rw [drop_take_getVert p a b, Nat.add_sub_cancel' hi.1, Nat.min_eq_right hi.2]
    · rw [drop_take_length p hb]
      omega
  rw [Walk.support_map, List.mem_map] at hin
  obtain ⟨y, hy, hyx⟩ := hin
  have hy_eq : y = ⟨p.getVert i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_Icc.mpr hi))⟩ := Subtype.ext hyx
  exact hy_eq ▸ hy

private lemma walk_isHamiltonian_of_length_of_forall_mem_support {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hlen : w.length = Fintype.card V - 1) (hmem : ∀ x : V, x ∈ w.support) :
    w.IsHamiltonian := by
  have hsurj : Function.Surjective (fun i : Fin w.support.dedup.length ↦ w.support.dedup[i]) := by
    intro x
    have hx : x ∈ w.support.dedup := List.mem_dedup.mpr (hmem x)
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, hi⟩, hix⟩
  have hcard_le : Fintype.card V ≤ w.support.dedup.length := by
    simpa using Fintype.card_le_of_surjective _ hsurj
  have hdedup_le : w.support.dedup.length ≤ w.support.length := w.support.dedup_sublist.length_le
  have hsupp_len : w.support.length = Fintype.card V := by
    rw [Walk.length_support, hlen]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hdedup_eq_len : w.support.dedup.length = w.support.length := by omega
  have hnd : w.support.Nodup := by
    rw [← w.support.dedup_sublist.eq_of_length hdedup_eq_len]
    exact List.nodup_dedup w.support
  exact (Walk.IsPath.mk' hnd).isHamiltonian_of_mem hmem

/-- Replace the subpath of `p` on `[a, b]` by any Hamiltonian walk `q` in the induced subgraph
on `((Finset.Icc a b).image p.getVert)` between the same interval endpoints. -/
def spliceSubwalk {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b)
    (q : (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩) :
    G.Walk u v :=
  (p.take a).append
    (((q.map (Embedding.induce _).toHom).copy (by simp) (by simp)).append (p.drop b))

theorem edges_spliceSubwalk {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b)
    (q : (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩) :
    (spliceSubwalk p a b hab q).edges =
      (p.take a).edges ++ (q.map (Embedding.induce _).toHom).edges ++ (p.drop b).edges := by
  rw [spliceSubwalk, Walk.edges_append, Walk.edges_append, Walk.edges_copy, List.append_assoc]

theorem spliceSubwalk_inducedSubwalk {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (p : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) :
    spliceSubwalk p a b hab (inducedSubwalk p a b hab hb) = p := by
  apply Walk.ext_support
  rw [spliceSubwalk, inducedSubwalk_map p a b hab hb]
  have h1 : ((p.take b).take a).append ((p.take b).drop a) = p.take b :=
    Walk.append_take_drop_eq (p.take b) a
  have h2 : ((p.take b).take a).support = (p.take a).support := by
    simp [Walk.support_take, Nat.min_eq_right hab]
  have h3 := congrArg Walk.support h1
  rw [Walk.support_append, h2] at h3
  have h4 := congrArg Walk.support (Walk.append_take_drop_eq p b)
  rw [Walk.support_append] at h4
  have hsub : ((p.take a).append
      ((((p.take b).drop a).copy (by simp [hab] : (p.take b).getVert a = p.getVert a)
        rfl).append (p.drop b))).support =
      ((p.take a).support ++ (((p.take b).drop a).copy
        (by simp [hab] : (p.take b).getVert a = p.getVert a) rfl).support.tail) ++
        (p.drop b).support.tail := by
    rw [Walk.support_append, Walk.support_append,
      List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.append_assoc]
  rw [hsub, Walk.support_copy, h3, h4]

private lemma card_image_getVert_Icc {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {a b : ℕ} (hb : b ≤ p.length) :
    ((Finset.Icc a b).image p.getVert).card = b + 1 - a := by
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  intro i hi j hj hij
  rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
  rcases hi with ⟨hi1, hi2⟩
  rcases hj with ⟨hj1, hj2⟩
  exact hp.getVert_injOn (le_trans hi2 hb) (le_trans hj2 hb) hij

theorem spliceSubwalk_isHamiltonian {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    {q : (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩}
    (hq : q.IsHamiltonian) :
    (spliceSubwalk p a b hab q).IsHamiltonian := by
  let _ := Fintype.ofFinite V
  have hlen : (spliceSubwalk p a b hab q).length = Fintype.card V - 1 := by
    have hqlen : q.length = b - a := by
      rw [hq.length_eq, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        card_image_getVert_Icc hp.isPath hb]
      omega
    rw [spliceSubwalk, Walk.length_append, Walk.length_append, Walk.length_copy,
      Walk.length_map, hqlen, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (by omega : a ≤ p.length), hp.length_eq]
    have : b ≤ Fintype.card V - 1 := hp.length_eq ▸ hb
    omega
  refine walk_isHamiltonian_of_length_of_forall_mem_support _ hlen fun x ↦ ?_
  obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support x)
  rw [spliceSubwalk, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.support_copy]
  by_cases hia : i ≤ a
  · refine Or.inl (Walk.mem_support_iff_exists_getVert.mpr ⟨i, ?_, ?_⟩)
    · rw [Walk.take_getVert, Nat.min_eq_right hia]
    · rw [Walk.take_length]; omega
  · by_cases hib : i ≤ b
    · right; left
      have hx_mem : p.getVert i ∈ (((Finset.Icc a b).image p.getVert : Finset V) : Set V) :=
        getVert_mem_Icc_image p (by omega) hib
      have hq_mem : (⟨p.getVert i, hx_mem⟩ :
          (((Finset.Icc a b).image p.getVert : Finset V) : Set V)) ∈ q.support :=
        hq.mem_support _
      rw [Walk.support_map, List.mem_map] at *
      exact ⟨_, hq_mem, rfl⟩
    · right; right
      refine Walk.mem_support_iff_exists_getVert.mpr ⟨i - b, ?_, ?_⟩
      · rw [Walk.drop_getVert, Nat.add_sub_cancel' (by omega)]
      · rw [Walk.drop_length]; omega

/-- The map sending a Hamiltonian walk `q` on the induced interval subgraph to the edge finset of
`spliceSubwalk p a b hab q` is injective. -/
theorem edges_toFinset_spliceSubwalk_injective {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    Function.Injective (fun q :
      { q : (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
          ⟨p.getVert a,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
          ⟨p.getVert b,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩ //
          q.IsHamiltonian } ↦
      (spliceSubwalk p a b hab q.1).edges.toFinset) := by
  intro q₁ q₂ hEq
  have hwalk : spliceSubwalk p a b hab q₁.1 = spliceSubwalk p a b hab q₂.1 := by
    refine (spliceSubwalk_isHamiltonian hp hab hb q₁.2).isPath.eq_of_mem_edges_iff
      (spliceSubwalk_isHamiltonian hp hab hb q₂.2).isPath fun e ↦ ?_
    simpa [List.mem_toFinset] using Finset.ext_iff.mp hEq e
  have hsupp := congrArg Walk.support hwalk
  dsimp only [spliceSubwalk] at hsupp
  rw [Walk.support_append_eq_support_dropLast_append,
    Walk.support_append, Walk.support_copy, Walk.support_append_eq_support_dropLast_append,
    Walk.support_append, Walk.support_copy] at hsupp
  have h1 := List.append_cancel_left hsupp
  have h2 := List.append_cancel_right h1
  rw [Walk.support_map, Walk.support_map] at h2
  exact Subtype.ext (Walk.ext_support ((List.map_injective_iff.mpr Subtype.val_injective) h2))

/-- If `q` is a Hamiltonian walk on the induced interval subgraph distinct from `inducedSubwalk`,
then `G` has at least `2` Hamiltonian `u`-`v` paths. -/
theorem two_le_hamPathCount_of_ne_inducedSubwalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    {q : (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).Walk
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩}
    (hq : q.IsHamiltonian) (hne : q ≠ inducedSubwalk p a b hab hb) :
    2 ≤ G.hamPathCount u v := by
  classical
  let p' := spliceSubwalk p a b hab q
  have hp' : p'.IsHamiltonian := spliceSubwalk_isHamiltonian hp hab hb hq
  have hind : (inducedSubwalk p a b hab hb).IsHamiltonian :=
    inducedSubwalk_isHamiltonian hp.isPath a b hab hb
  have hinj := edges_toFinset_spliceSubwalk_injective hp hab hb
  have hne_edges : p'.edges.toFinset ≠ p.edges.toFinset := by
    intro heq
    apply hne
    have := hinj (a₁ := ⟨q, hq⟩) (a₂ := ⟨inducedSubwalk p a b hab hb, hind⟩)
      (by simpa [p', spliceSubwalk_inducedSubwalk] using heq)
    exact congrArg Subtype.val this
  have hm1 : p.edges.toFinset ∈ G.hamPathEdgeSets u v :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hp, fun _ ↦ List.mem_toFinset⟩
  have hm2 : p'.edges.toFinset ∈ G.hamPathEdgeSets u v :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p', hp', fun _ ↦ List.mem_toFinset⟩
  rw [hamPathCount_def]
  have hpair_sub : ({p.edges.toFinset, p'.edges.toFinset} : Finset (Finset (Sym2 V))) ⊆
      G.hamPathEdgeSets u v := by
    intro S hS
    rw [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne_edges.symm] using Finset.card_le_card hpair_sub

/-- Splicing preserves the lower bound on `hamPathCount`: the Hamiltonian path count on an
induced interval subgraph is at most `G.hamPathCount u v`. -/
theorem hamPathCount_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (G.induce (((Finset.Icc a b).image p.getVert : Finset V) : Set V)).hamPathCount
      ⟨p.getVert a,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
      ⟨p.getVert b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩ ≤
      G.hamPathCount u v := by
  classical
  let S₀ := (Finset.Icc a b).image p.getVert
  let φ : Finset (Sym2 (S₀ : Set V)) → Finset (Sym2 V) := fun T ↦
    (p.take a).edges.toFinset ∪ (T.image (Sym2.map Subtype.val)) ∪ (p.drop b).edges.toFinset
  rw [hamPathCount_def, hamPathCount_def]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro T hT
    obtain ⟨q, hq, hTq⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hT
    refine mem_hamPathEdgeSets_iff_isHamiltonian.mpr
      ⟨spliceSubwalk p a b hab q, spliceSubwalk_isHamiltonian hp hab hb hq, fun e ↦ ?_⟩
    rw [edges_spliceSubwalk]
    simp only [φ, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append,
      Walk.edges_map, List.mem_map]
    constructor
    · rintro ((he | ⟨e', he', rfl⟩) | he)
      · left; left; exact he
      · left; right; exact ⟨e', (hTq e').mp he', rfl⟩
      · right; exact he
    · rintro ((he | ⟨e', he', rfl⟩) | he)
      · left; left; exact he
      · left; right; exact ⟨e', (hTq e').mpr he', rfl⟩
      · right; exact he
  · intro T₁ hT₁ T₂ hT₂ hEq
    obtain ⟨q₁, hq₁, hTq₁⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hT₁
    obtain ⟨q₂, hq₂, hTq₂⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hT₂
    have hE1 : φ T₁ = (spliceSubwalk p a b hab q₁).edges.toFinset := by
      ext e
      rw [edges_spliceSubwalk]
      simp only [φ, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append,
        Walk.edges_map, List.mem_map]
      constructor
      · rintro ((he | ⟨e', he', rfl⟩) | he)
        · left; left; exact he
        · left; right; exact ⟨e', (hTq₁ e').mp he', rfl⟩
        · right; exact he
      · rintro ((he | ⟨e', he', rfl⟩) | he)
        · left; left; exact he
        · left; right; exact ⟨e', (hTq₁ e').mpr he', rfl⟩
        · right; exact he
    have hE2 : φ T₂ = (spliceSubwalk p a b hab q₂).edges.toFinset := by
      ext e
      rw [edges_spliceSubwalk]
      simp only [φ, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append,
        Walk.edges_map, List.mem_map]
      constructor
      · rintro ((he | ⟨e', he', rfl⟩) | he)
        · left; left; exact he
        · left; right; exact ⟨e', (hTq₂ e').mp he', rfl⟩
        · right; exact he
      · rintro ((he | ⟨e', he', rfl⟩) | he)
        · left; left; exact he
        · left; right; exact ⟨e', (hTq₂ e').mpr he', rfl⟩
        · right; exact he
    have hq_eq : q₁ = q₂ := by
      have := edges_toFinset_spliceSubwalk_injective hp hab hb (a₁ := ⟨q₁, hq₁⟩) (a₂ := ⟨q₂, hq₂⟩)
        (by dsimp only; rw [← hE1, ← hE2, hEq])
      exact congrArg Subtype.val this
    subst hq_eq
    ext e
    rw [hTq₁ e, hTq₂ e]

end SubpathSplicing

/-! ### 4. Disjoint-Block Splicing for `lem:pathToCycles` -/

section BlockSplicing

/-- The `k`-th contiguous vertex block of size `n'` along a walk `p`. -/
def blockSet {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (k : Fin (Fintype.card V / n')) : Finset V :=
  (Finset.Ico (k.1 * n') ((k.1 + 1) * n')).image p.getVert

lemma blockSet_def {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (k : Fin (Fintype.card V / n')) :
    blockSet p n' k = (Finset.Ico (k.1 * n') ((k.1 + 1) * n')).image p.getVert := rfl

lemma blockSet_eq_Icc {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) {n' : ℕ} (hn' : 1 ≤ n') (k : Fin (Fintype.card V / n')) :
    blockSet p n' k = (Finset.Icc (k.1 * n') ((k.1 + 1) * n' - 1)).image p.getVert := by
  rw [blockSet_def]
  congr 1
  have hpos : 1 ≤ (k.1 + 1) * n' := Nat.mul_pos (Nat.succ_pos _) hn'
  ext i
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

lemma blockStart_mem_blockSet {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} (p : G.Walk u v) {n' : ℕ} (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    p.getVert (k.1 * n') ∈ (blockSet p n' k : Set V) := by
  rw [blockSet_def, Finset.mem_coe, Finset.mem_image]
  have hmul : k.1 * n' + n' = (k.1 + 1) * n' := by ring
  refine ⟨k.1 * n', Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩

lemma blockEnd_mem_blockSet {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} (p : G.Walk u v) {n' : ℕ} (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    p.getVert ((k.1 + 1) * n' - 1) ∈ (blockSet p n' k : Set V) := by
  rw [blockSet_def, Finset.mem_coe, Finset.mem_image]
  have hmul : k.1 * n' + n' = (k.1 + 1) * n' := by ring
  have hpos : 1 ≤ (k.1 + 1) * n' := Nat.mul_pos (Nat.succ_pos _) (by omega)
  exact ⟨(k.1 + 1) * n' - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩

/-- The starting endpoint of the `k`-th block in `G.induce (blockSet p n' k : Set V)`. -/
abbrev blockStart {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    (blockSet p n' k : Set V) :=
  ⟨p.getVert (k.1 * n'), blockStart_mem_blockSet p hn' k⟩

/-- The ending endpoint of the `k`-th block in `G.induce (blockSet p n' k : Set V)`. -/
abbrev blockEnd {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    (blockSet p n' k : Set V) :=
  ⟨p.getVert ((k.1 + 1) * n' - 1), blockEnd_mem_blockSet p hn' k⟩

@[simp]
lemma blockStart_val {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    (blockStart p n' hn' k).1 = p.getVert (k.1 * n') := rfl

@[simp]
lemma blockEnd_val {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (n' : ℕ) (hn' : 2 ≤ n') (k : Fin (Fintype.card V / n')) :
    (blockEnd p n' hn' k).1 = p.getVert ((k.1 + 1) * n' - 1) := rfl

lemma block_end_le_length {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    (k.1 + 1) * n' - 1 ≤ p.length := by
  have hmul : (k.1 + 1) * n' ≤ (Fintype.card V / n') * n' := Nat.mul_le_mul_right n' k.2
  have hdiv : (Fintype.card V / n') * n' ≤ Fintype.card V := Nat.div_mul_le_self _ _
  have hpos : 1 ≤ (k.1 + 1) * n' := Nat.mul_pos (Nat.succ_pos _) (by omega)
  rw [hp.length_eq]
  omega

/-- Each block `blockSet p n' k` along a Hamiltonian path has cardinality `n'`. -/
theorem blockSet_card {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    (blockSet p n' k).card = n' := by
  have hmul : k.1 * n' + n' = (k.1 + 1) * n' := by ring
  have hpos : 1 ≤ (k.1 + 1) * n' := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hle : k.1 * n' ≤ (k.1 + 1) * n' - 1 := by omega
  rw [blockSet_eq_Icc p (by omega),
    card_image_getVert_Icc hp.isPath (block_end_le_length hp hn' k)]
  omega

/-- The induced subgraph on `blockSet p n' k` has `n'` vertices. -/
theorem card_coe_blockSet {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    Fintype.card (blockSet p n' k : Set V) = n' := by
  simp [blockSet_card hp hn' k]

/-- The two endpoints of each `n'`-block (`2 ≤ n'`) are distinct. -/
theorem blockStart_ne_blockEnd {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    blockStart p n' hn' k ≠ blockEnd p n' hn' k := by
  intro heq
  have hval := congrArg Subtype.val heq
  dsimp only at hval
  have hle := block_end_le_length hp hn' k
  have hlt : k.1 * n' < (k.1 + 1) * n' - 1 := by
    have : k.1 * n' + n' = (k.1 + 1) * n' := by ring
    omega
  have hinj := hp.isPath.getVert_injOn (le_trans hlt.le hle) hle hval
  omega

/-- The canonical Hamiltonian walk induced by `p` on the `k`-th block `blockSet p n' k`. -/
def blockWalk {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    (G.induce (blockSet p n' k : Set V)).Walk
      (blockStart p n' hn' k) (blockEnd p n' hn' k) :=
  let a := k.1 * n'
  let b := (k.1 + 1) * n' - 1
  have hab : a ≤ b := by
    have : k.1 * n' + n' = (k.1 + 1) * n' := by ring
    dsimp [a, b]; omega
  have hb : b ≤ p.length := block_end_le_length hp hn' k
  have hsub : (((Finset.Icc a b).image p.getVert : Finset V) : Set V) ⊆ (blockSet p n' k : Set V) :=
    by rw [blockSet_eq_Icc p (by omega) k]
  ((inducedSubwalk p a b hab hb).map (G.induceHomOfLE hsub).toHom).copy
    (Subtype.ext rfl) (Subtype.ext rfl)

theorem blockWalk_isHamiltonian {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) :
    (blockWalk p hp hn' k).IsHamiltonian := by
  dsimp only [blockWalk]
  rw [Walk.isHamiltonian_copy]
  have hsub_eq : (((Finset.Icc (k.1 * n') ((k.1 + 1) * n' - 1)).image p.getVert : Finset V) :
      Set V) = (blockSet p n' k : Set V) := by
    rw [blockSet_eq_Icc p (by omega) k]
  have hbij : Function.Bijective (G.induceHomOfLE hsub_eq.le) := by
    constructor
    · intro a b hab
      exact Subtype.ext (congrArg (fun x : (blockSet p n' k : Set V) ↦ x.1) hab)
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, hsub_eq.symm ▸ hx⟩, Subtype.ext rfl⟩
  exact (inducedSubwalk_isHamiltonian hp.isPath _ _ _ _).map hbij

/-- Evaluate vertex `t` (`t ≤ n' - 1`) of the `k`-th block walk `blockWalk p hp hn' k` in `G`. -/
theorem blockWalk_getVert_val {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (k : Fin (Fintype.card V / n')) {t : ℕ} (ht : t ≤ n' - 1) :
    ((blockWalk p hp hn' k).getVert t).1 = p.getVert (k.1 * n' + t) := by
  have hmul : k.1 * n' + n' = (k.1 + 1) * n' := by ring
  dsimp only [blockWalk]
  rw [Walk.getVert_copy, Walk.getVert_map]
  change ((inducedSubwalk p (k.1 * n') ((k.1 + 1) * n' - 1) _ _).getVert t).1 = _
  have hmap := congrArg (fun w ↦ w.getVert t)
    (inducedSubwalk_map p (k.1 * n') ((k.1 + 1) * n' - 1) (by omega)
      (block_end_le_length hp hn' k))
  rw [Walk.getVert_copy, Walk.getVert_map, Walk.getVert_copy, Walk.drop_getVert,
    Walk.take_getVert] at hmap
  dsimp only [RelEmbedding.coe_toRelHom, RelEmbedding.coe_toEmbedding] at hmap
  have hmin : min ((k.1 + 1) * n' - 1) (k.1 * n' + t) = k.1 * n' + t := min_eq_right (by omega)
  rwa [hmin] at hmap

/-- Auxiliary prefix splicing over blocks `0, ..., j`. -/
def splicePrefix {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] {u v : V}
    (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian }) :
    ∀ (j : ℕ), j < Fintype.card V / n' →
      G.Walk u (p.getVert ((j + 1) * n' - 1))
  | 0, hj =>
    ((q ⟨0, hj⟩).1.map (Embedding.induce _).toHom).copy
      (by simp) (by simp)
  | j + 1, hj =>
    have hj' : j < Fintype.card V / n' := Nat.lt_of_succ_lt hj
    have hadj : G.Adj (p.getVert ((j + 1) * n' - 1)) (p.getVert ((j + 1) * n')) := by
      have hlen : (j + 1) * n' - 1 < p.length := by
        have hmul : (j + 1 + 1) * n' ≤ (Fintype.card V / n') * n' :=
          Nat.mul_le_mul_right n' hj
        have hdiv : (Fintype.card V / n') * n' ≤ Fintype.card V := Nat.div_mul_le_self _ _
        have hstep : (j + 1) * n' + n' = (j + 1 + 1) * n' := by ring
        rw [hp.length_eq]
        omega
      have h1 : (j + 1) * n' - 1 + 1 = (j + 1) * n' := by
        have : 1 ≤ (j + 1) * n' := Nat.mul_pos (Nat.succ_pos _) (by omega)
        omega
      simpa [h1] using p.adj_getVert_succ hlen
    (splicePrefix p hp hn' q j hj').append
      (Walk.cons hadj
        (((q ⟨j + 1, hj⟩).1.map (Embedding.induce _).toHom).copy (by simp) (by simp)))

private lemma splicePrefix_support_length {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian })
    (j : ℕ) (hj : j < Fintype.card V / n') :
    (splicePrefix p hp hn' q j hj).support.length = (j + 1) * n' := by
  induction j with
  | zero =>
    rw [splicePrefix, Walk.support_copy, Walk.support_map, List.length_map,
      (q ⟨0, hj⟩).2.length_support, card_coe_blockSet hp hn' ⟨0, hj⟩, Nat.one_mul]
  | succ j ih =>
    have hj' : j < Fintype.card V / n' := Nat.lt_of_succ_lt hj
    rw [splicePrefix, Walk.support_append, List.length_append, Walk.support_cons, List.tail_cons,
      Walk.support_copy, Walk.support_map, List.length_map, (q ⟨j + 1, hj⟩).2.length_support,
      card_coe_blockSet hp hn' ⟨j + 1, hj⟩, ih hj']
    ring

private lemma mem_splicePrefix_support {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian })
    (j : ℕ) (hj : j < Fintype.card V / n') :
    ∀ k ≤ j, ∀ (hk : k < Fintype.card V / n'), ∀ x ∈ (blockSet p n' ⟨k, hk⟩ : Set V),
      x ∈ (splicePrefix p hp hn' q j hj).support := by
  induction j with
  | zero =>
    intro k hk _ x hx
    have hk0 : k = 0 := by omega
    subst hk0
    rw [splicePrefix, Walk.support_copy, Walk.support_map, List.mem_map]
    exact ⟨⟨x, hx⟩, (q ⟨0, hj⟩).2.mem_support ⟨x, hx⟩, rfl⟩
  | succ j ih =>
    intro k hk hk_m x hx
    rw [splicePrefix, Walk.mem_support_append_iff]
    rcases Nat.le_or_eq_of_le_succ hk with hle | rfl
    · exact Or.inl (ih (Nat.lt_of_succ_lt hj) k hle hk_m x hx)
    · right
      rw [Walk.support_cons, List.mem_cons, Walk.support_copy, Walk.support_map, List.mem_map]
      exact Or.inr ⟨⟨x, hx⟩, (q ⟨j + 1, hj⟩).2.mem_support ⟨x, hx⟩, rfl⟩

private lemma splicePrefix_support_inj {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (q₁ q₂ : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian })
    (j : ℕ) (hj : j < Fintype.card V / n')
    (hsupp : (splicePrefix p hp hn' q₁ j hj).support =
      (splicePrefix p hp hn' q₂ j hj).support) :
    ∀ k ≤ j, ∀ (hk : k < Fintype.card V / n'), q₁ ⟨k, hk⟩ = q₂ ⟨k, hk⟩ := by
  induction j with
  | zero =>
    intro k hk _
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp only [splicePrefix] at hsupp
    rw [Walk.support_copy, Walk.support_copy, Walk.support_map, Walk.support_map] at hsupp
    exact Subtype.ext (Walk.ext_support
      ((List.map_injective_iff.mpr Subtype.val_injective) hsupp))
  | succ j ih =>
    have hj' : j < Fintype.card V / n' := Nat.lt_of_succ_lt hj
    dsimp only [splicePrefix] at hsupp
    rw [Walk.support_append, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_cons, List.tail_cons, Walk.support_copy, Walk.support_copy,
      Walk.support_map, Walk.support_map] at hsupp
    have hlen : (splicePrefix p hp hn' q₁ j hj').support.length =
        (splicePrefix p hp hn' q₂ j hj').support.length := by
      rw [splicePrefix_support_length p hp hn' q₁ j hj',
        splicePrefix_support_length p hp hn' q₂ j hj']
    obtain ⟨hleft, hright⟩ := List.append_inj hsupp hlen
    intro k hk hk_m
    rcases Nat.le_or_eq_of_le_succ hk with hle | rfl
    · exact ih hj' hleft k hle hk_m
    · exact Subtype.ext (Walk.ext_support
        ((List.map_injective_iff.mpr Subtype.val_injective) hright))

/-- Splice independent Hamiltonian walks `q k` on the disjoint `n'`-blocks `blockSet p n' k`
back into a single Hamiltonian `u`-`v` walk in `G`. -/
def spliceBlocks {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsHamiltonian) {n' : ℕ} (hn' : 2 ≤ n')
    (q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian }) :
    G.Walk u v :=
  if hm : 0 < Fintype.card V / n' then
    ((splicePrefix p hp hn' q (Fintype.card V / n' - 1) (Nat.sub_lt hm Nat.one_pos)).copy rfl
      (by rw [Nat.sub_add_cancel hm])).append (p.drop ((Fintype.card V / n') * n' - 1))
  else
    p

/-- Every walk produced by `spliceBlocks` is a Hamiltonian `u`-`v` path in `G`. -/
theorem spliceBlocks_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian)
    {n' : ℕ} (hn' : 2 ≤ n')
    (q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian }) :
    (spliceBlocks p hp hn' q).IsHamiltonian := by
  by_cases hm : 0 < Fintype.card V / n'
  · dsimp only [spliceBlocks]
    split_ifs
    let m := Fintype.card V / n'
    have hm_mul : m * n' ≤ Fintype.card V := Nat.div_mul_le_self _ _
    have hm_pos : 1 ≤ m * n' := Nat.mul_pos hm (by omega)
    have hdrop_le : m * n' - 1 ≤ p.length := by rw [hp.length_eq]; omega
    have hlen :
        (((splicePrefix p hp hn' q (m - 1) (Nat.sub_lt hm Nat.one_pos)).copy rfl
            (by rw [Nat.sub_add_cancel hm])).append (p.drop (m * n' - 1))).length =
          Fintype.card V - 1 := by
      rw [Walk.length_append, Walk.length_copy, Walk.drop_length, hp.length_eq]
      have hpre_len :
          (splicePrefix p hp hn' q (m - 1) (Nat.sub_lt hm Nat.one_pos)).length = m * n' - 1 := by
        have hsupp := splicePrefix_support_length p hp hn' q (m - 1) (Nat.sub_lt hm Nat.one_pos)
        have hm_rhs : (m - 1 + 1) * n' = m * n' := by rw [Nat.sub_add_cancel hm]
        have hsupp' :
            (splicePrefix p hp hn' q (m - 1) (Nat.sub_lt hm Nat.one_pos)).length + 1 = m * n' := by
          rw [← Walk.length_support]
          exact hsupp.trans hm_rhs
        omega
      rw [hpre_len]
      omega
    refine walk_isHamiltonian_of_length_of_forall_mem_support _ hlen fun x ↦ ?_
    obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support x)
    rw [Walk.mem_support_append_iff, Walk.support_copy]
    by_cases him : i < m * n'
    · left
      let k := i / n'
      have hk_lt : k < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hk_le : k ≤ m - 1 := Nat.le_pred_of_lt hk_lt
      have hx_mem : p.getVert i ∈ (blockSet p n' ⟨k, hk_lt⟩ : Set V) := by
        rw [blockSet_def, Finset.mem_coe, Finset.mem_image]
        refine ⟨i, Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self i n', ?_⟩, rfl⟩
        have hdiv : i < (i / n' + 1) * n' := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add (by omega)
        exact hdiv
      exact mem_splicePrefix_support p hp hn' q (m - 1) (Nat.sub_lt hm Nat.one_pos) k hk_le
        hk_lt (p.getVert i) hx_mem
    · right
      refine Walk.mem_support_iff_exists_getVert.mpr ⟨i - (m * n' - 1), ?_, ?_⟩
      · rw [Walk.drop_getVert, Nat.add_sub_cancel' (by dsimp only [m] at *; omega)]
      · rw [Walk.drop_length]; dsimp only [m] at *; omega
  · dsimp only [spliceBlocks]
    split_ifs
    exact hp

/-- Distinct tuples `q` of block Hamiltonian paths produce distinct edge finsets under
`spliceBlocks`. -/
theorem edges_toFinset_spliceBlocks_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsHamiltonian)
    {n' : ℕ} (hn' : 2 ≤ n') :
    Function.Injective (fun q : ∀ k : Fin (Fintype.card V / n'),
      { w : (G.induce (blockSet p n' k : Set V)).Walk
          (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian } ↦
      (spliceBlocks p hp hn' q).edges.toFinset) := by
  intro q₁ q₂ hEq
  by_cases hm : 0 < Fintype.card V / n'
  · have hwalk : spliceBlocks p hp hn' q₁ = spliceBlocks p hp hn' q₂ := by
      refine (spliceBlocks_isHamiltonian p hp hn' q₁).isPath.eq_of_mem_edges_iff
        (spliceBlocks_isHamiltonian p hp hn' q₂).isPath fun e ↦ ?_
      simpa [List.mem_toFinset] using Finset.ext_iff.mp hEq e
    have hsupp := congrArg Walk.support hwalk
    dsimp only [spliceBlocks] at hsupp
    split_ifs at hsupp
    rw [Walk.support_append, Walk.support_append, Walk.support_copy,
      Walk.support_copy] at hsupp
    have hpre := List.append_cancel_right hsupp
    have hq_all := splicePrefix_support_inj p hp hn' q₁ q₂ (Fintype.card V / n' - 1)
      (Nat.sub_lt hm Nat.one_pos) hpre
    funext k
    exact hq_all k.1 (Nat.le_pred_of_lt k.2) k.2
  · funext k
    exact Fin.elim0 ⟨k.1, by omega⟩

end BlockSplicing

/-! ### 5. List-to-Walk Hamiltonian Helper -/

section ListToWalk

/-- Construct a `G.Walk a b` directly from a vertex list `l` satisfying `l.IsChain G.Adj`,
`l.head? = some a`, and `l.getLast? = some b`. -/
def walkOfHamList {V : Type*} {G : SimpleGraph V} {a b : V} (l : List V)
    (hchain : l.IsChain G.Adj) (hl0 : l.head? = some a) (hll : l.getLast? = some b) :
    G.Walk a b :=
  have hne : l ≠ [] := fun h ↦ by simp [h] at hl0
  have ha : l.head hne = a := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hl0)
  have hb : l.getLast hne = b :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hll)
  (Walk.ofSupport l hne hchain).copy ha hb

@[simp]
theorem walkOfHamList_support {V : Type*} {G : SimpleGraph V} {a b : V} (l : List V)
    (hchain : l.IsChain G.Adj) (hl0 : l.head? = some a) (hll : l.getLast? = some b) :
    (walkOfHamList l hchain hl0 hll).support = l := by
  simp [walkOfHamList]

theorem walkOfHamList_edges {V : Type*} {G : SimpleGraph V} {a b : V} (l : List V)
    (hchain : l.IsChain G.Adj) (hl0 : l.head? = some a) (hll : l.getLast? = some b) :
    (walkOfHamList l hchain hl0 hll).edges = List.zipWith (s(·, ·)) l l.tail := by
  rw [Walk.edges_eq_zipWith_support, walkOfHamList_support]

/-- A walk constructed via `walkOfHamList` from a duplicate-free list of length `Fintype.card V`
is Hamiltonian. -/
theorem walkOfHamList_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (l : List V)
    (hnd : l.Nodup) (hlen : l.length = Fintype.card V)
    (hchain : l.IsChain G.Adj) (hl0 : l.head? = some a) (hll : l.getLast? = some b) :
    (walkOfHamList l hchain hl0 hll).IsHamiltonian := by
  rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨Walk.IsPath.mk' (by rw [walkOfHamList_support]; exact hnd), ?_⟩
  have hlen_supp : (walkOfHamList l hchain hl0 hll).length + 1 = l.length := by
    rw [← Walk.length_support, walkOfHamList_support]
  omega

end ListToWalk

end Papers.arxiv_2606_02279

