module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiang Guo, Baoyindureng Wu,
   "Counterexamples to two conjectures on modular edge colorings of graphs", arXiv:2608.10687,
   https://arxiv.org/abs/2608.10687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ModularColoring
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Definitions, Conjectures, and Graph Constructions

This module defines the core mathematical objects used in the formalization of
*Counterexamples to two conjectures on modular edge colorings of graphs* (`arXiv:2608.10687`),
built on `SimpleGraph.IsZeroModGraph` and `SimpleGraph.modChromaticIndex` from
`PaperLib.Combinatorics.EdgeColoring.ModularColoring`.

## Main declarations

- `BotlerColucciKohayakawaConjecture`, `botlerColucciKohayakawaConjecture_iff_forall_finite`:
  the additive-constant conjecture `χ_k'(G) ≤ k + C`.
- `BertheEtAlConjecture`, `bertheEtAlConjecture_iff_forall_finite`:
  the `k + o(k)` conjecture for `$0_k$-graphs`.
- `theta`, `tSeq`, `gFun`: optimal part-size parameter sequence and objective function.
- `IsInBipartiteFamily`: the bipartite graph family `\mathcal{B}_{k,t}` with vertex partition
  `X ⊔ Y` (`|X| = 2k - t`, `|Y| = 2k`) and degree set `{k, 2k}`.
- `blockBipartiteGraph`, `blockX`, `blockY`: explicit simple member of `\mathcal{B}_{k,t}`.
- `edgeSwitchGraph`: deleting edges `au, bv` and adding `ab, uv` to produce nonbipartite examples.

## Source correspondence

- : `BotlerColucciKohayakawaConjecture`.
- : `BertheEtAlConjecture`.
- Section 3: `theta`, `tSeq`, `gFun`.
- Section 4: `IsInBipartiteFamily`, `blockBipartiteGraph`,
  `blockX`, `blockY`.
- Section 4: `edgeSwitchGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_10687

open Filter Finset

/-! ### 1. Conjectures on Modular Edge Colorings -/

section Conjectures

/-- **Botler--Colucci--Kohayakawa Conjecture (2023)**: there exists an absolute constant `C : ℕ`
such that `G.modChromaticIndex k ≤ k + C` for every integer `k ≥ 2` and every finite simple graph
`G`. -/
def BotlerColucciKohayakawaConjecture : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.modChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞)

/-- Definitional expansion of `BotlerColucciKohayakawaConjecture`. -/
lemma botlerColucciKohayakawaConjecture_def :
    BotlerColucciKohayakawaConjecture =
      (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞)) :=
  rfl

/-- Logical characterization of `BotlerColucciKohayakawaConjecture`. -/
@[simp, grind =]
theorem botlerColucciKohayakawaConjecture_iff :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) :=
  Iff.rfl

private def finIsoOfEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨_, _, _, hadj, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]
      exact hadj
    · intro hadj
      exact ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩

/-- `BotlerColucciKohayakawaConjecture` holds iff it holds over all `[Finite V]` vertex types in
any universe `u`. -/
theorem botlerColucciKohayakawaConjecture_iff_forall_finite.{u} :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.modChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun k hk V _ G ↦ ?_⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
    have hiso : G ≃g G' := finIsoOfEquiv G e
    rw [hiso.modChromaticIndex_eq]
    exact hC k hk n G'
  · rintro ⟨C, hC⟩
    refine ⟨C, fun k hk n G ↦ ?_⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.map Equiv.ulift.symm.toEmbedding
    have hiso : G ≃g G' := finIsoOfEquiv G Equiv.ulift.symm
    rw [hiso.modChromaticIndex_eq]
    exact hC k hk (ULift.{u} (Fin n)) G'

/-- **Berthe et al. Conjecture (2026)**: there exists a function `f : ℕ → ℝ` with `f(k) = o(k)`
such that every finite `$0_k$-graph` `G` (`k ≥ 2`) satisfies `χ_k'(G) ≤ k + f(k)`. -/
def BertheEtAlConjecture : Prop :=
  ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsZeroModGraph k → ((G.modChromaticIndex k).toNat : ℝ) ≤ (k : ℝ) + f k

/-- Definitional expansion of `BertheEtAlConjecture`. -/
lemma bertheEtAlConjecture_def :
    BertheEtAlConjecture =
      (∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsZeroModGraph k → ((G.modChromaticIndex k).toNat : ℝ) ≤ (k : ℝ) + f k) :=
  rfl

/-- Logical characterization of `BertheEtAlConjecture`. -/
@[simp, grind =]
theorem bertheEtAlConjecture_iff :
    BertheEtAlConjecture ↔
      ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.IsZeroModGraph k → ((G.modChromaticIndex k).toNat : ℝ) ≤ (k : ℝ) + f k :=
  Iff.rfl

/-- `BertheEtAlConjecture` holds iff it holds over all `[Finite V]` `$0_k$-graphs` in any
universe `u`. -/
theorem bertheEtAlConjecture_iff_forall_finite.{u} :
    BertheEtAlConjecture ↔
      ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
        ∀ k : ℕ, 2 ≤ k → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
          G.IsZeroModGraph k → ((G.modChromaticIndex k).toNat : ℝ) ≤ (k : ℝ) + f k := by
  constructor
  · rintro ⟨f, hfo, hf⟩
    refine ⟨f, hfo, fun k hk V _ G hG ↦ ?_⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
    have hiso : G ≃g G' := finIsoOfEquiv G e
    have hG' : G'.IsZeroModGraph k := (hiso.isZeroModGraph_iff k).mp hG
    rw [hiso.modChromaticIndex_eq]
    exact hf k hk n G' hG'
  · rintro ⟨f, hfo, hf⟩
    refine ⟨f, hfo, fun k hk n G hG ↦ ?_⟩
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.map Equiv.ulift.symm.toEmbedding
    have hiso : G ≃g G' := finIsoOfEquiv G Equiv.ulift.symm
    have hG' : G'.IsZeroModGraph k := (hiso.isZeroModGraph_iff k).mp hG
    rw [hiso.modChromaticIndex_eq]
    exact hf k hk (ULift.{u} (Fin n)) G' hG'

end Conjectures

/-! ### 2. Parameter Choice for the Lower Bound -/

section Parameters

/-- Optimal real root `\theta_k = (4k - 1 - \sqrt{8k^2 + 1}) / 2` maximizing `t(k - t)/(2k - t)`
over integers `1 ≤ t ≤ k - 1`. -/
noncomputable def theta (k : ℕ) : ℝ :=
  (4 * (k : ℝ) - 1 - Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2

/-- Definitional expansion of `theta`. -/
lemma theta_def :
    theta = fun k : ℕ ↦ (4 * (k : ℝ) - 1 - Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 :=
  rfl

/-- Evaluation lemma for `theta`. -/
@[simp, grind =]
theorem theta_apply (k : ℕ) :
    theta k = (4 * (k : ℝ) - 1 - Real.sqrt (8 * (k : ℝ) ^ 2 + 1)) / 2 :=
  rfl

/-- Chosen integer part size `t_k = \lceil \theta_k \rceil` (as a natural number via
`Int.toNat`). -/
noncomputable def tSeq (k : ℕ) : ℕ :=
  Int.toNat ⌈theta k⌉

/-- Definitional expansion of `tSeq`. -/
lemma tSeq_def : tSeq = fun k : ℕ ↦ Int.toNat ⌈theta k⌉ :=
  rfl

/-- Evaluation lemma for `tSeq`. -/
@[simp, grind =]
theorem tSeq_apply (k : ℕ) : tSeq k = Int.toNat ⌈theta k⌉ :=
  rfl

/-- Objective function `g_k(t) = t(k - t)/(2k - t)` appearing in the lower bound. -/
noncomputable def gFun (k t : ℕ) : ℝ :=
  (t : ℝ) * ((k : ℝ) - t) / (2 * (k : ℝ) - t)

/-- Definitional expansion of `gFun`. -/
lemma gFun_def :
    gFun = fun k t : ℕ ↦ (t : ℝ) * ((k : ℝ) - t) / (2 * (k : ℝ) - t) :=
  rfl

/-- Evaluation lemma for `gFun`. -/
@[simp, grind =]
theorem gFun_apply (k t : ℕ) :
    gFun k t = (t : ℝ) * ((k : ℝ) - t) / (2 * (k : ℝ) - t) :=
  rfl

end Parameters

/-! ### 3. The Bipartite Graph Family `\mathcal{B}_{k,t}` and Concrete Member -/

section BipartiteFamily

/-- A finite simple graph `G` with vertex partition `(X, Y)` belongs to the bipartite family
`\mathcal{B}_{k,t}` (`IsInBipartiteFamily G X Y k t`) if `G.IsBipartiteWith X Y`, `X ∪ Y = univ`,
`#X = 2 * k - t`, `#Y = 2 * k`, the set `A = {v ∈ X | G.degree v = 2 * k}` has cardinality `t`,
and every vertex outside `A` has degree `k`. -/
structure IsInBipartiteFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (k t : ℕ) : Prop where
  bipartiteWith : G.IsBipartiteWith (X : Set V) (Y : Set V)
  union_parts : X ∪ Y = Finset.univ
  card_X : #X = 2 * k - t
  card_Y : #Y = 2 * k
  card_heavy : #{v ∈ X | G.degree v = 2 * k} = t
  deg_not_heavy : ∀ v : V, v ∉ ({x ∈ X | G.degree x = 2 * k}) → G.degree v = k

/-- Construction helper for `IsInBipartiteFamily`. -/
theorem isInBipartiteFamily_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (k t : ℕ) :
    IsInBipartiteFamily G X Y k t ↔
      G.IsBipartiteWith (X : Set V) (Y : Set V) ∧ X ∪ Y = Finset.univ ∧
        #X = 2 * k - t ∧ #Y = 2 * k ∧ #{v ∈ X | G.degree v = 2 * k} = t ∧
          ∀ v : V, v ∉ ({x ∈ X | G.degree x = 2 * k}) → G.degree v = k :=
  ⟨fun h ↦ ⟨h.bipartiteWith, h.union_parts, h.card_X, h.card_Y, h.card_heavy, h.deg_not_heavy⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Disjointness of the two parts `X` and `Y` in `IsInBipartiteFamily`. -/
theorem IsInBipartiteFamily.disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {k t : ℕ}
    (h : IsInBipartiteFamily G X Y k t) : Disjoint X Y :=
  Finset.disjoint_coe.mp h.bipartiteWith.disjoint

/-- Explicit member of `\mathcal{B}_{k,t}` on `Fin (4 * k - t)`:
`X` is `{0, ..., 2k - t - 1}` split into `B₁ = [0, k - t)`, `A = [k - t, k)`, and
`B₂ = [k, 2k - t)`, while `Y` is `{2k - t, ..., 4k - t - 1}` split into
`Y₁ = [2k - t, 3k - t)` and `Y₂ = [3k - t, 4k - t)`, with `A` complete to `Y` and `B_i` complete
to `Y_i`. -/
def blockBipartiteGraph (k t : ℕ) : SimpleGraph (Fin (4 * k - t)) where
  Adj u v :=
    (u.val < 2 * k - t ∧ 2 * k - t ≤ v.val ∧
      ((k - t ≤ u.val ∧ u.val < k) ∨
        (u.val < k - t ∧ v.val < 3 * k - t) ∨
        (k ≤ u.val ∧ 3 * k - t ≤ v.val))) ∨
    (v.val < 2 * k - t ∧ 2 * k - t ≤ u.val ∧
      ((k - t ≤ v.val ∧ v.val < k) ∨
        (v.val < k - t ∧ u.val < 3 * k - t) ∨
        (k ≤ v.val ∧ 3 * k - t ≤ u.val)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `blockBipartiteGraph`. -/
@[simp]
theorem blockBipartiteGraph_adj (k t : ℕ) (u v : Fin (4 * k - t)) :
    (blockBipartiteGraph k t).Adj u v ↔
      (u.val < 2 * k - t ∧ 2 * k - t ≤ v.val ∧
        ((k - t ≤ u.val ∧ u.val < k) ∨
          (u.val < k - t ∧ v.val < 3 * k - t) ∨
          (k ≤ u.val ∧ 3 * k - t ≤ v.val))) ∨
      (v.val < 2 * k - t ∧ 2 * k - t ≤ u.val ∧
        ((k - t ≤ v.val ∧ v.val < k) ∨
          (v.val < k - t ∧ u.val < 3 * k - t) ∨
          (k ≤ v.val ∧ 3 * k - t ≤ u.val))) :=
  Iff.rfl

/-- Decidable adjacency instance for `blockBipartiteGraph`. -/
scoped instance instDecidableRelBlockBipartiteGraphAdj (k t : ℕ) :
    DecidableRel (blockBipartiteGraph k t).Adj :=
  fun u v ↦ decidable_of_iff' _ (blockBipartiteGraph_adj k t u v)

/-- Left part `X` of `blockBipartiteGraph k t`, consisting of indices `< 2 * k - t`. -/
def blockX (k t : ℕ) : Finset (Fin (4 * k - t)) :=
  Finset.univ.filter fun u : Fin (4 * k - t) ↦ u.val < 2 * k - t

/-- Membership characterization for `blockX`. -/
@[simp, grind =]
theorem mem_blockX (k t : ℕ) (u : Fin (4 * k - t)) :
    u ∈ blockX k t ↔ u.val < 2 * k - t := by
  simp [blockX]

/-- Right part `Y` of `blockBipartiteGraph k t`, consisting of indices `≥ 2 * k - t`. -/
def blockY (k t : ℕ) : Finset (Fin (4 * k - t)) :=
  Finset.univ.filter fun u : Fin (4 * k - t) ↦ 2 * k - t ≤ u.val

/-- Membership characterization for `blockY`. -/
@[simp, grind =]
theorem mem_blockY (k t : ℕ) (u : Fin (4 * k - t)) :
    u ∈ blockY k t ↔ 2 * k - t ≤ u.val := by
  simp [blockY]

end BipartiteFamily

/-! ### 4. Edge-Switch Operation for Nonbipartite Examples -/

section EdgeSwitch

variable {V : Type*}

/-- Graph obtained from `G` by deleting edges `s(a, u)` and `s(b, v)` and adding edges
`s(a, b)` and `s(u, v)`. -/
def edgeSwitchGraph (G : SimpleGraph V) (a b u v : V) : SimpleGraph V :=
  (G.deleteEdges {s(a, u), s(b, v)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b), s(u, v)}

/-- Definitional expansion of `edgeSwitchGraph`. -/
lemma edgeSwitchGraph_def (G : SimpleGraph V) (a b u v : V) :
    edgeSwitchGraph G a b u v =
      (G.deleteEdges {s(a, u), s(b, v)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b), s(u, v)} :=
  rfl

/-- Adjacency characterization for `edgeSwitchGraph`. -/
@[simp]
theorem edgeSwitchGraph_adj (G : SimpleGraph V) (a b u v x y : V) :
    (edgeSwitchGraph G a b u v).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(a, u) ∧ s(x, y) ≠ s(b, v)) ∨
        ((s(x, y) = s(a, b) ∨ s(x, y) = s(u, v)) ∧ x ≠ y) := by
  simp [edgeSwitchGraph, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, and_assoc]

/-- Decidable adjacency instance for `edgeSwitchGraph`. -/
scoped instance instDecidableRelEdgeSwitchGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b u v : V) : DecidableRel (edgeSwitchGraph G a b u v).Adj :=
  fun x y ↦ decidable_of_iff' _ (edgeSwitchGraph_adj G a b u v x y)

end EdgeSwitch

end Papers.arxiv_2608_10687
