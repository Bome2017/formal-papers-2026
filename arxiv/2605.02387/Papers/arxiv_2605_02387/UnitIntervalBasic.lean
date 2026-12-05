module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2605_02387.SplitAndBipartiteChain
public import Papers.arxiv_2605_02387.TriviallyPerfect

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 4.1: Unit Interval Graphs (UIG) — Characterizations, Orderings, and Anchors

This module formalizes Section 4.1 (`main.tex:612-838`) of Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Forbidden induced subgraphs (Figure 7 `\ref{3graphes}`, `main.tex:688-732`)**: `clawGraph3`
  (reusing `SimpleGraph.clawGraph 3`), `threeSunGraph`, `netGraph`, and `bullGraph`.
- **Graph classes**: `IsProperIntervalGraph`, `IsUnitIntervalGraph`, `IsIndifferenceGraph`.
- **Vertex orderings (`main.tex:736-751`)**: `IsIntervalOrdering`,
  `IsConsecutiveNeighborhoodOrdering`, `IsLeftRightOrdering`, `IsIndifferenceOrdering`,
  `IsSimplicialEliminationOrdering`, `IsBisimplicialEliminationOrdering`, and `IsAnchor`.
- **Theorem `\ref{basic}` (`main.tex:674-687`)**: 5-way characterization
  (`tfae_isUnitIntervalGraph`) of finite proper/unit interval graphs via junction trees
  (`IsJunctionTree`), clique paths, and greedy unit-interval realizers, with zero megatheorems.
- **Remark (`main.tex:735`)**: `isUnitIntervalGraph_compl_of_isBipartiteChain`.
- **Proposition `\ref{propAnchor}` (`main.tex:756-758`)**: `isAnchor_of_min_degree_last_layer` and
  `isAnchor_last_of_maxBFS` (the last vertex visited by `maxBFS` on a connected UIG is an anchor).
- **Theorem `\ref{caracordres}` (`main.tex:759-791`)**: 5-way ordering characterization
  (`tfae_uig_orderings`).
- **Corollary `\ref{cestdejacela}` (`main.tex:832-835`)** and the 3-vertex separation witness
  (`main.tex:829-831`, `witness_bisimplicial_not_leftRight`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section ForbiddenGraphsAndDefs

variable {V W : Type*}

/-- The claw graph `K_{1,3}` (Figure 7 `\ref{3graphes}`), reusing `SimpleGraph.clawGraph 3`. -/
abbrev clawGraph3 : SimpleGraph (Option (Fin 3)) := SimpleGraph.clawGraph 3

/-- Adjacency boolean predicate for `threeSunGraph`: central triangle `{1, 3, 4}` (`b, d, e`)
with ears `0 ~ {1, 3}` (`a`), `2 ~ {1, 4}` (`c`), `5 ~ {3, 4}` (`f`). -/
@[expose] def threeSunAdj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 => true
  | 2, 1 | 1, 2 | 2, 4 | 4, 2 => true
  | 5, 3 | 3, 5 | 5, 4 | 4, 5 => true
  | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 => true
  | _, _ => false

/-- The 3-sun graph on `Fin 6` (Figure 7 `\ref{3graphes}`, `main.tex:694-719`). -/
@[expose] def threeSunGraph : SimpleGraph (Fin 6) where
  Adj u v := threeSunAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelThreeSunGraphAdj : DecidableRel threeSunGraph.Adj := fun u v ↦ by
  change Decidable (threeSunAdj u v = true); infer_instance

/-- Adjacency boolean predicate for `netGraph`: central triangle `{1, 2, 3}` (`h, i, j`) with
pendant leaves `0 ~ 1` (`g`), `4 ~ 2` (`k`), `5 ~ 3` (`l`). -/
@[expose] def netAdj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 4, 2 | 2, 4 | 5, 3 | 3, 5 => true
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => true
  | _, _ => false

/-- The net graph on `Fin 6` (Figure 7 `\ref{3graphes}`, `main.tex:709-725`). -/
@[expose] def netGraph : SimpleGraph (Fin 6) where
  Adj u v := netAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelNetGraphAdj : DecidableRel netGraph.Adj := fun u v ↦ by
  change Decidable (netAdj u v = true); infer_instance

/-- Adjacency boolean predicate for `bullGraph`: triangle `{0, 1, 2}` (nose `0`, base `{1, 2}`)
with pendant horns `3 ~ 1`, `4 ~ 2`. -/
@[expose] def bullAdj (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
  | 3, 1 | 1, 3 | 4, 2 | 2, 4 => true
  | _, _ => false

/-- The bull graph on `Fin 5` (`main.tex:901, 1013`). -/
@[expose] def bullGraph : SimpleGraph (Fin 5) where
  Adj u v := bullAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelBullGraphAdj : DecidableRel bullGraph.Adj := fun u v ↦ by
  change Decidable (bullAdj u v = true); infer_instance

/-- Construct an induced claw `K_{1,3}` embedding from center `c` and 3 pairwise non-adjacent
neighbors `x, y, z`. -/
def clawEmbeddingOf {G : SimpleGraph V} {c x y z : V}
    (hcx : G.Adj c x) (hcy : G.Adj c y) (hcz : G.Adj c z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    clawGraph3 ↪g G where
  toFun
    | none => c
    | some 0 => x
    | some 1 => y
    | some 2 => z
  inj' := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · fin_cases b
      · exact (hcx.ne hab).elim
      · exact (hcy.ne hab).elim
      · exact (hcz.ne hab).elim
    · fin_cases a
      · exact (hcx.ne hab.symm).elim
      · exact (hcy.ne hab.symm).elim
      · exact (hcz.ne hab.symm).elim
    · fin_cases a <;> fin_cases b
      all_goals first | rfl | exact (hxy hab).elim | exact (hxy hab.symm).elim |
        exact (hxz hab).elim | exact (hxz hab.symm).elim |
        exact (hyz hab).elim | exact (hyz hab.symm).elim
  map_rel_iff' := by
    have hnyx : ¬ G.Adj y x := fun h ↦ hnxy h.symm
    have hnzx : ¬ G.Adj z x := fun h ↦ hnxz h.symm
    have hnzy : ¬ G.Adj z y := fun h ↦ hnyz h.symm
    intro a b
    rcases a with _ | a <;> rcases b with _ | b
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · fin_cases b
      · exact iff_of_true hcx (by decide)
      · exact iff_of_true hcy (by decide)
      · exact iff_of_true hcz (by decide)
    · fin_cases a
      · exact iff_of_true hcx.symm (by decide)
      · exact iff_of_true hcy.symm (by decide)
      · exact iff_of_true hcz.symm (by decide)
    · fin_cases a <;> fin_cases b
      all_goals first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_false hnxy (by decide) | exact iff_of_false hnyx (by decide)
        | exact iff_of_false hnxz (by decide) | exact iff_of_false hnzx (by decide)
        | exact iff_of_false hnyz (by decide) | exact iff_of_false hnzy (by decide)

/-- Construct an induced 3-sun embedding from triangle `{b, d, e}` and ears `a ~ {b, d}`,
`c ~ {b, e}`, `f ~ {d, e}`. Distinctness of all 6 vertices follows automatically. -/
def threeSunEmbeddingOf {G : SimpleGraph V} {a b c d e f : V}
    (hbd : G.Adj b d) (hbe : G.Adj b e) (hde : G.Adj d e)
    (hab : G.Adj a b) (had : G.Adj a d) (hcb : G.Adj c b) (hce : G.Adj c e)
    (hfd : G.Adj f d) (hfe : G.Adj f e)
    (hnac : ¬ G.Adj a c) (hnae : ¬ G.Adj a e) (hnaf : ¬ G.Adj a f)
    (hnbf : ¬ G.Adj b f) (hncd : ¬ G.Adj c d) (hncf : ¬ G.Adj c f) :
    threeSunGraph ↪g G where
  toFun
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => e
    | 5 => f
  inj' := by
    have h1 : a ≠ c := fun h ↦ hncd (h ▸ had)
    have h2 : a ≠ e := fun h ↦ hnaf (h ▸ hfe.symm)
    have h3 : a ≠ f := fun h ↦ hnbf (h ▸ hab.symm)
    have h4 : b ≠ f := fun h ↦ hnaf (h ▸ hab)
    have h5 : c ≠ d := fun h ↦ hncf (h ▸ hfd.symm)
    have h6 : c ≠ f := fun h ↦ hnbf (h ▸ hcb.symm)
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij
    all_goals first | rfl | exact (h1 hij).elim | exact (h1 hij.symm).elim |
      exact (h2 hij).elim | exact (h2 hij.symm).elim | exact (h3 hij).elim |
      exact (h3 hij.symm).elim | exact (h4 hij).elim | exact (h4 hij.symm).elim |
      exact (h5 hij).elim | exact (h5 hij.symm).elim | exact (h6 hij).elim |
      exact (h6 hij.symm).elim | exact (hab.ne hij).elim | exact (hab.ne hij.symm).elim |
      exact (had.ne hij).elim | exact (had.ne hij.symm).elim | exact (hbd.ne hij).elim |
      exact (hbd.ne hij.symm).elim | exact (hbe.ne hij).elim | exact (hbe.ne hij.symm).elim |
      exact (hde.ne hij).elim | exact (hde.ne hij.symm).elim | exact (hcb.ne hij).elim |
      exact (hcb.ne hij.symm).elim | exact (hce.ne hij).elim | exact (hce.ne hij.symm).elim |
      exact (hfd.ne hij).elim | exact (hfd.ne hij.symm).elim | exact (hfe.ne hij).elim |
      exact (hfe.ne hij.symm).elim
  map_rel_iff' := by
    have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
    have hnea : ¬ G.Adj e a := fun h ↦ hnae h.symm
    have hnfa : ¬ G.Adj f a := fun h ↦ hnaf h.symm
    have hnfb : ¬ G.Adj f b := fun h ↦ hnbf h.symm
    have hndc : ¬ G.Adj d c := fun h ↦ hncd h.symm
    have hnfc : ¬ G.Adj f c := fun h ↦ hncf h.symm
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [threeSunGraph, threeSunAdj]
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hbd (by decide) | exact iff_of_true hbd.symm (by decide)
      | exact iff_of_true hbe (by decide) | exact iff_of_true hbe.symm (by decide)
      | exact iff_of_true hde (by decide) | exact iff_of_true hde.symm (by decide)
      | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true had (by decide) | exact iff_of_true had.symm (by decide)
      | exact iff_of_true hcb (by decide) | exact iff_of_true hcb.symm (by decide)
      | exact iff_of_true hce (by decide) | exact iff_of_true hce.symm (by decide)
      | exact iff_of_true hfd (by decide) | exact iff_of_true hfd.symm (by decide)
      | exact iff_of_true hfe (by decide) | exact iff_of_true hfe.symm (by decide)
      | exact iff_of_false hnac (by decide) | exact iff_of_false hnca (by decide)
      | exact iff_of_false hnae (by decide) | exact iff_of_false hnea (by decide)
      | exact iff_of_false hnaf (by decide) | exact iff_of_false hnfa (by decide)
      | exact iff_of_false hnbf (by decide) | exact iff_of_false hnfb (by decide)
      | exact iff_of_false hncd (by decide) | exact iff_of_false hndc (by decide)
      | exact iff_of_false hncf (by decide) | exact iff_of_false hnfc (by decide)

/-- Construct an induced net embedding from triangle `{h, i, j}` and pendant leaves `g ~ h`,
`k ~ i`, `l ~ j`. Distinctness of all 6 vertices follows automatically. -/
def netEmbeddingOf {G : SimpleGraph V} {g h i j k l : V}
    (hhi : G.Adj h i) (hhj : G.Adj h j) (hij : G.Adj i j)
    (hgh : G.Adj g h) (hki : G.Adj k i) (hlj : G.Adj l j)
    (hngi : ¬ G.Adj g i) (hngj : ¬ G.Adj g j) (hngk : ¬ G.Adj g k) (hngl : ¬ G.Adj g l)
    (hnhk : ¬ G.Adj h k) (hnhl : ¬ G.Adj h l) (hnil : ¬ G.Adj i l) (hnjk : ¬ G.Adj j k)
    (hnkl : ¬ G.Adj k l) :
    netGraph ↪g G where
  toFun
    | 0 => g
    | 1 => h
    | 2 => i
    | 3 => j
    | 4 => k
    | 5 => l
  inj' := by
    have e1 : g ≠ i := fun e ↦ hngj (e ▸ hij)
    have e2 : g ≠ j := fun e ↦ hngi (e ▸ hij.symm)
    have e3 : g ≠ k := fun e ↦ hnhk (e ▸ hgh.symm)
    have e4 : g ≠ l := fun e ↦ hnhl (e ▸ hgh.symm)
    have e5 : h ≠ k := fun e ↦ hnjk (e ▸ hhj.symm)
    have e6 : h ≠ l := fun e ↦ hnil (e ▸ hhi.symm)
    have e7 : i ≠ l := fun e ↦ hnhl (e ▸ hhi)
    have e8 : j ≠ k := fun e ↦ hnhk (e ▸ hhj)
    have e9 : k ≠ l := fun e ↦ hnil (e ▸ hki.symm)
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only at hab
    all_goals first | rfl | exact (e1 hab).elim | exact (e1 hab.symm).elim |
      exact (e2 hab).elim | exact (e2 hab.symm).elim | exact (e3 hab).elim |
      exact (e3 hab.symm).elim | exact (e4 hab).elim | exact (e4 hab.symm).elim |
      exact (e5 hab).elim | exact (e5 hab.symm).elim | exact (e6 hab).elim |
      exact (e6 hab.symm).elim | exact (e7 hab).elim | exact (e7 hab.symm).elim |
      exact (e8 hab).elim | exact (e8 hab.symm).elim | exact (e9 hab).elim |
      exact (e9 hab.symm).elim | exact (hhi.ne hab).elim | exact (hhi.ne hab.symm).elim |
      exact (hhj.ne hab).elim | exact (hhj.ne hab.symm).elim | exact (hij.ne hab).elim |
      exact (hij.ne hab.symm).elim | exact (hgh.ne hab).elim | exact (hgh.ne hab.symm).elim |
      exact (hki.ne hab).elim | exact (hki.ne hab.symm).elim | exact (hlj.ne hab).elim |
      exact (hlj.ne hab.symm).elim
  map_rel_iff' := by
    have hnig : ¬ G.Adj i g := fun x ↦ hngi x.symm
    have hnjg : ¬ G.Adj j g := fun x ↦ hngj x.symm
    have hnkg : ¬ G.Adj k g := fun x ↦ hngk x.symm
    have hnlg : ¬ G.Adj l g := fun x ↦ hngl x.symm
    have hnkh : ¬ G.Adj k h := fun x ↦ hnhk x.symm
    have hnlh : ¬ G.Adj l h := fun x ↦ hnhl x.symm
    have hnli : ¬ G.Adj l i := fun x ↦ hnil x.symm
    have hnkj : ¬ G.Adj k j := fun x ↦ hnjk x.symm
    have hnlk : ¬ G.Adj l k := fun x ↦ hnkl x.symm
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only [netGraph, netAdj]
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hhi (by decide) | exact iff_of_true hhi.symm (by decide)
      | exact iff_of_true hhj (by decide) | exact iff_of_true hhj.symm (by decide)
      | exact iff_of_true hij (by decide) | exact iff_of_true hij.symm (by decide)
      | exact iff_of_true hgh (by decide) | exact iff_of_true hgh.symm (by decide)
      | exact iff_of_true hki (by decide) | exact iff_of_true hki.symm (by decide)
      | exact iff_of_true hlj (by decide) | exact iff_of_true hlj.symm (by decide)
      | exact iff_of_false hngi (by decide) | exact iff_of_false hnig (by decide)
      | exact iff_of_false hngj (by decide) | exact iff_of_false hnjg (by decide)
      | exact iff_of_false hngk (by decide) | exact iff_of_false hnkg (by decide)
      | exact iff_of_false hngl (by decide) | exact iff_of_false hnlg (by decide)
      | exact iff_of_false hnhk (by decide) | exact iff_of_false hnkh (by decide)
      | exact iff_of_false hnhl (by decide) | exact iff_of_false hnlh (by decide)
      | exact iff_of_false hnil (by decide) | exact iff_of_false hnli (by decide)
      | exact iff_of_false hnjk (by decide) | exact iff_of_false hnkj (by decide)
      | exact iff_of_false hnkl (by decide) | exact iff_of_false hnlk (by decide)

/-- Construct an induced bull embedding from triangle `{x, b, v}` (nose `x`) and horns `u ~ b`,
`w ~ v`. Distinctness of all 5 vertices follows automatically. -/
def bullEmbeddingOf {G : SimpleGraph V} {x b v u w : V}
    (hxb : G.Adj x b) (hxv : G.Adj x v) (hbv : G.Adj b v)
    (hub : G.Adj u b) (hwv : G.Adj w v)
    (hnxu : ¬ G.Adj x u) (hnxw : ¬ G.Adj x w) (hnuv : ¬ G.Adj u v)
    (hnwb : ¬ G.Adj w b) (hnuw : ¬ G.Adj u w) :
    bullGraph ↪g G where
  toFun
    | 0 => x
    | 1 => b
    | 2 => v
    | 3 => u
    | 4 => w
  inj' := by
    have e1 : x ≠ u := fun e ↦ hnuv (e ▸ hxv)
    have e2 : x ≠ w := fun e ↦ hnwb (e ▸ hxb)
    have e3 : u ≠ v := fun e ↦ hnxu (e ▸ hxv)
    have e4 : w ≠ b := fun e ↦ hnxw (e ▸ hxb)
    have e5 : u ≠ w := fun e ↦ hnwb (e ▸ hub)
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij
    all_goals first | rfl | exact (e1 hij).elim | exact (e1 hij.symm).elim |
      exact (e2 hij).elim | exact (e2 hij.symm).elim | exact (e3 hij).elim |
      exact (e3 hij.symm).elim | exact (e4 hij).elim | exact (e4 hij.symm).elim |
      exact (e5 hij).elim | exact (e5 hij.symm).elim | exact (hxb.ne hij).elim |
      exact (hxb.ne hij.symm).elim | exact (hxv.ne hij).elim | exact (hxv.ne hij.symm).elim |
      exact (hbv.ne hij).elim | exact (hbv.ne hij.symm).elim | exact (hub.ne hij).elim |
      exact (hub.ne hij.symm).elim | exact (hwv.ne hij).elim | exact (hwv.ne hij.symm).elim
  map_rel_iff' := by
    have hnux : ¬ G.Adj u x := fun h ↦ hnxu h.symm
    have hnwx : ¬ G.Adj w x := fun h ↦ hnxw h.symm
    have hnvu : ¬ G.Adj v u := fun h ↦ hnuv h.symm
    have hnbw : ¬ G.Adj b w := fun h ↦ hnwb h.symm
    have hnwu : ¬ G.Adj w u := fun h ↦ hnuw h.symm
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [bullGraph, bullAdj]
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hxb (by decide) | exact iff_of_true hxb.symm (by decide)
      | exact iff_of_true hxv (by decide) | exact iff_of_true hxv.symm (by decide)
      | exact iff_of_true hbv (by decide) | exact iff_of_true hbv.symm (by decide)
      | exact iff_of_true hub (by decide) | exact iff_of_true hub.symm (by decide)
      | exact iff_of_true hwv (by decide) | exact iff_of_true hwv.symm (by decide)
      | exact iff_of_false hnxu (by decide) | exact iff_of_false hnux (by decide)
      | exact iff_of_false hnxw (by decide) | exact iff_of_false hnwx (by decide)
      | exact iff_of_false hnuv (by decide) | exact iff_of_false hnvu (by decide)
      | exact iff_of_false hnwb (by decide) | exact iff_of_false hnbw (by decide)
      | exact iff_of_false hnuw (by decide) | exact iff_of_false hnwu (by decide)

/-- A simple graph `G` is a *proper interval graph* (`main.tex:679`) if it is the intersection graph
of closed real intervals none of which is contained in another. -/
def IsProperIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
    (∀ u v : V, u ≠ v →
      (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) ∧
    ∀ u v : V, u ≠ v → ¬ Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v)

theorem isProperIntervalGraph_iff {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔
      ∃ (l r : V → ℝ), (∀ v, l v ≤ r v) ∧
        (∀ u v : V, u ≠ v →
          (G.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)) ∧
        ∀ u v : V, u ≠ v → ¬ Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v) :=
  Iff.rfl

/-- A simple graph `G` is a *unit interval graph* (UIG, `main.tex:618, 680`) if it is the
intersection graph of closed unit-length intervals `[p v, p v + 1]` on the real line. -/
def IsUnitIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ, ∀ u v : V, u ≠ v →
    (G.Adj u v ↔ (Set.Icc (p u) (p u + 1) ∩ Set.Icc (p v) (p v + 1)).Nonempty)

theorem isUnitIntervalGraph_iff {G : SimpleGraph V} :
    IsUnitIntervalGraph G ↔
      ∃ p : V → ℝ, ∀ u v : V, u ≠ v →
        (G.Adj u v ↔ (Set.Icc (p u) (p u + 1) ∩ Set.Icc (p v) (p v + 1)).Nonempty) :=
  Iff.rfl

/-- A simple graph `G` is an *indifference graph* (`main.tex:681-682`) if each vertex `v` can be
assigned `k v : ℝ` such that distinct vertices `u, v` are adjacent iff `|k u - k v| ≤ 1`. -/
def IsIndifferenceGraph (G : SimpleGraph V) : Prop :=
  ∃ k : V → ℝ, ∀ u v : V, u ≠ v → (G.Adj u v ↔ |k u - k v| ≤ 1)

theorem isIndifferenceGraph_iff {G : SimpleGraph V} :
    IsIndifferenceGraph G ↔ ∃ k : V → ℝ, ∀ u v : V, u ≠ v → (G.Adj u v ↔ |k u - k v| ≤ 1) :=
  Iff.rfl

/-- Closed-interval intersection criterion: `[a, b]` and `[c, d]` (with `a ≤ b`, `c ≤ d`) intersect
iff `a ≤ d` and `c ≤ b`. -/
theorem icc_inter_nonempty_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨le_trans h1 h4, le_trans h3 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨max a c, ⟨le_max_left _ _, max_le hab h2⟩, ⟨le_max_right _ _, max_le h1 hcd⟩⟩

/-- Unit-interval intersection criterion: `[a, a + 1]` and `[b, b + 1]` intersect iff
`|a - b| ≤ 1`. -/
theorem icc_unit_inter_nonempty_iff {a b : ℝ} :
    (Set.Icc a (a + 1) ∩ Set.Icc b (b + 1)).Nonempty ↔ |a - b| ≤ 1 := by
  rw [icc_inter_nonempty_iff (by linarith) (by linarith), abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `IsUnitIntervalGraph G` is equivalent to `IsIndifferenceGraph G`. -/
theorem isUnitIntervalGraph_iff_isIndifferenceGraph {G : SimpleGraph V} :
    IsUnitIntervalGraph G ↔ IsIndifferenceGraph G := by
  simp only [IsUnitIntervalGraph, IsIndifferenceGraph, icc_unit_inter_nonempty_iff]

/-- Equal positive length `c > 0` rescales to unit length `1` (`main.tex:680`). -/
theorem isUnitIntervalGraph_iff_sameLength {G : SimpleGraph V} :
    IsUnitIntervalGraph G ↔
      ∃ (c : ℝ) (p : V → ℝ), 0 < c ∧ ∀ u v : V, u ≠ v →
        (G.Adj u v ↔ (Set.Icc (p u) (p u + c) ∩ Set.Icc (p v) (p v + c)).Nonempty) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨1, p, zero_lt_one, hp⟩
  · rintro ⟨c, p, hc, hp⟩
    refine ⟨fun v ↦ p v / c, fun u v huv ↦ ?_⟩
    rw [hp u v huv, icc_inter_nonempty_iff (by linarith) (by linarith),
      icc_inter_nonempty_iff (by linarith) (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [div_le_iff₀ hc]; linarith [div_mul_cancel₀ (p v) hc.ne']
      · rw [div_le_iff₀ hc]; linarith [div_mul_cancel₀ (p u) hc.ne']
    · rintro ⟨h1, h2⟩
      constructor
      · have := (div_le_iff₀ hc).mp h1
        linarith [div_mul_cancel₀ (p v) hc.ne']
      · have := (div_le_iff₀ hc).mp h2
        linarith [div_mul_cancel₀ (p u) hc.ne']

/-- An *Interval Ordering* (`main.tex:738`) of a UIG `G`: sorted by leftmost bound of a
unit-interval realizer. -/
def IsIntervalOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∃ p : V → ℝ, (∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1)) ∧
    Monotone (fun i ↦ p (σ i))

theorem isIntervalOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsIntervalOrdering G σ ↔
      ∃ p : V → ℝ, (∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1)) ∧
        Monotone (fun i ↦ p (σ i)) :=
  Iff.rfl

/-- A *Consecutive Neighborhood Ordering* (CNO, `main.tex:740`) of `G`: for every vertex `v`, the
closed neighborhood `N[v]` occurs consecutively in `σ`. -/
def IsConsecutiveNeighborhoodOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ (v : V) ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
    (σ i = v ∨ G.Adj v (σ i)) → (σ k = v ∨ G.Adj v (σ k)) → (σ j = v ∨ G.Adj v (σ j))

theorem isConsecutiveNeighborhoodOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsConsecutiveNeighborhoodOrdering G σ ↔
      ∀ (v : V) ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
        (σ i = v ∨ G.Adj v (σ i)) → (σ k = v ∨ G.Adj v (σ k)) → (σ j = v ∨ G.Adj v (σ j)) :=
  Iff.rfl

/-- A *Left-Right Ordering* (`main.tex:742`) of `G`: whenever `a < b < c` in `σ` and `a ~ c`, both
`a ~ b` and `b ~ c`. -/
def IsLeftRightOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) ∧ G.Adj (σ j) (σ k)

theorem isLeftRightOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsLeftRightOrdering G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → G.Adj (σ i) (σ k) →
        G.Adj (σ i) (σ j) ∧ G.Adj (σ j) (σ k) :=
  Iff.rfl

/-- An *Indifference Ordering* (`main.tex:744`) of `G`: for every induced `P₃` `(a, b, c)` with
center `b`, `b` lies strictly between `a` and `c` in `σ`. -/
def IsIndifferenceOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → ¬ G.Adj a c → a ≠ c →
    (σ.symm a < σ.symm b ∧ σ.symm b < σ.symm c) ∨
    (σ.symm c < σ.symm b ∧ σ.symm b < σ.symm a)

theorem isIndifferenceOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsIndifferenceOrdering G σ ↔
      ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → ¬ G.Adj a c → a ≠ c →
        (σ.symm a < σ.symm b ∧ σ.symm b < σ.symm c) ∨
        (σ.symm c < σ.symm b ∧ σ.symm b < σ.symm a) :=
  Iff.rfl

/-- A *Simplicial Elimination Ordering* (`main.tex:746`) of `G`: for every vertex `v`, the neighbors
of `v` preceding it in `σ` form a clique. -/
def IsSimplicialEliminationOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < k → j < k → i ≠ j →
    G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) → G.Adj (σ i) (σ j)

theorem isSimplicialEliminationOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsSimplicialEliminationOrdering G σ ↔
      ∀ ⦃i j k : Fin n⦄, i < k → j < k → i ≠ j →
        G.Adj (σ i) (σ k) → G.Adj (σ j) (σ k) → G.Adj (σ i) (σ j) :=
  Iff.rfl

/-- A *Bisimplicial Elimination Ordering* (`main.tex:748`) of `G`: both `σ` and its mirror
`mirrorOrder σ` are simplicial elimination orderings. -/
def IsBisimplicialEliminationOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  IsSimplicialEliminationOrdering G σ ∧ IsSimplicialEliminationOrdering G (mirrorOrder σ)

theorem isBisimplicialEliminationOrdering_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsBisimplicialEliminationOrdering G σ ↔
      IsSimplicialEliminationOrdering G σ ∧ IsSimplicialEliminationOrdering G (mirrorOrder σ) :=
  Iff.rfl

/-- A vertex `x` is an *anchor* of a UIG `G` (`main.tex:754`) if there exists a unit-interval
realizer of `G` in which `x` has the leftmost interval. -/
def IsAnchor (G : SimpleGraph V) (x : V) : Prop :=
  ∃ p : V → ℝ, (∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1)) ∧ ∀ v : V, p x ≤ p v

theorem isAnchor_iff {G : SimpleGraph V} {x : V} :
    IsAnchor G x ↔
      ∃ p : V → ℝ, (∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1)) ∧ ∀ v : V, p x ≤ p v :=
  Iff.rfl

/-- Every anchor of `G` is simplicial in `G` (`main.tex:888`). -/
theorem IsAnchor.isSimplicial {G : SimpleGraph V} {x : V} (hx : IsAnchor G x)
    : G.IsSimplicial x := by
  obtain ⟨p, hp, hmin⟩ := hx
  rw [SimpleGraph.isSimplicial_iff]
  intro u hu v hv huv
  have hxu : G.Adj x u := hu
  have hxv : G.Adj x v := hv
  have h1 : |p x - p u| ≤ 1 := (hp x u hxu.ne).mp hxu
  have h2 : |p x - p v| ≤ 1 := (hp x v hxv.ne).mp hxv
  have h3 : p x ≤ p u := hmin u
  have h4 : p x ≤ p v := hmin v
  rw [abs_le] at h1 h2
  exact (hp u v huv).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

end ForbiddenGraphsAndDefs

section OrderingPatternEquivalences

variable {V : Type*}

/-- `IsSimplicialEliminationOrdering G σ` is equivalent to avoiding the chordal pattern
(first pattern of Figure 8 `\ref{3patterns}`). -/
theorem isSimplicialEliminationOrdering_iff_avoidsChordalPattern {G : SimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} :
    IsSimplicialEliminationOrdering G σ ↔ AvoidsChordalPattern G σ := by
  rw [isSimplicialEliminationOrdering_iff, avoidsChordalPattern_iff]
  constructor
  · intro h i j k hij hjk hik hjk_adj
    exact h (lt_trans hij hjk) hjk (ne_of_lt hij) hik hjk_adj
  · intro h i j k hik hjk hij hadj1 hadj2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h hlt hjk hadj1 hadj2
    · exact (h hgt hik hadj2 hadj1).symm

/-- `IsSimplicialEliminationOrdering G (mirrorOrder σ)` is equivalent to avoiding the co-chordal
pattern (second pattern of Figure 8 `\ref{3patterns}`), i.e., `G.IsPerfectElimination σ`. -/
theorem isSimplicialEliminationOrdering_mirror_iff_avoidsCoChordalPattern {G : SimpleGraph V}
    {n : ℕ} {σ : Fin n ≃ V} :
    IsSimplicialEliminationOrdering G (mirrorOrder σ) ↔ AvoidsCoChordalPattern G σ := by
  rw [isSimplicialEliminationOrdering_iff_avoidsChordalPattern, avoidsChordalPattern_iff,
    avoidsCoChordalPattern_iff]
  constructor
  · intro h i j k hij hjk hik hij_adj
    have hkj' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
    have hji' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have h1 := h hkj' hji' (by simpa [mirrorOrder_apply] using hik.symm)
      (by simpa [mirrorOrder_apply] using hij_adj.symm)
    simpa [mirrorOrder_apply] using h1.symm
  · intro h i j k hij hjk hik hjk_adj
    have hkj' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
    have hji' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have h1 := h hkj' hji' (by simpa [mirrorOrder_apply] using hik.symm)
      (by simpa [mirrorOrder_apply] using hjk_adj.symm)
    simpa [mirrorOrder_apply] using h1.symm

/-- `IsSimplicialEliminationOrdering G (mirrorOrder σ)` is literally `G.IsPerfectElimination σ`. -/
theorem isSimplicialEliminationOrdering_mirror_iff_isPerfectElimination {G : SimpleGraph V}
    {n : ℕ} {σ : Fin n ≃ V} :
    IsSimplicialEliminationOrdering G (mirrorOrder σ) ↔ G.IsPerfectElimination σ := by
  rw [isSimplicialEliminationOrdering_mirror_iff_avoidsCoChordalPattern, avoidsCoChordalPattern_iff,
    SimpleGraph.isPerfectElimination_iff]
  constructor
  · intro h i j k hij hik hjk hab hac
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact h hij hlt hac hab
    · exact (h hik hgt hab hac).symm
  · intro h i j k hij hjk hik hab
    exact h hij (lt_trans hij hjk) (ne_of_lt hjk) hab hik

/-- Both `IsBisimplicialEliminationOrdering G σ` and `IsIndifferenceOrdering G σ` are equivalent to
avoiding the first two patterns of Figure 8 (`AvoidsChordalPattern` and `AvoidsCoChordalPattern`,
`main.tex:827`). -/
theorem isBisimplicialEliminationOrdering_iff_patterns {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsBisimplicialEliminationOrdering G σ ↔
      AvoidsChordalPattern G σ ∧ AvoidsCoChordalPattern G σ := by
  rw [isBisimplicialEliminationOrdering_iff,
    isSimplicialEliminationOrdering_iff_avoidsChordalPattern,
    isSimplicialEliminationOrdering_mirror_iff_avoidsCoChordalPattern]

theorem isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering {G : SimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} :
    IsIndifferenceOrdering G σ ↔ IsBisimplicialEliminationOrdering G σ := by
  rw [isIndifferenceOrdering_iff, isBisimplicialEliminationOrdering_iff_patterns,
    avoidsChordalPattern_iff, avoidsCoChordalPattern_iff]
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hik hjk_adj ↦ ?_, fun i j k hij hjk hik hij_adj ↦ ?_⟩
    · by_contra hnij
      have hne : σ i ≠ σ j := σ.injective.ne (ne_of_lt hij)
      rcases h hik hjk_adj.symm hnij hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Equiv.symm_apply_apply] at h1 h2
      · exact not_lt_of_gt hjk h2
      · exact not_lt_of_gt hij (lt_trans h1 h2)
    · by_contra hnjk
      have hne : σ j ≠ σ k := σ.injective.ne (ne_of_lt hjk)
      rcases h hij_adj.symm hik hnjk hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Equiv.symm_apply_apply] at h1 h2
      · exact not_lt_of_gt hij h1
      · exact not_lt_of_gt hjk (lt_trans h1 h2)
  · rintro ⟨hC, hCo⟩ a b c hab hbc hnac hac
    have hne_ab : σ.symm a ≠ σ.symm b := σ.symm.injective.ne hab.ne
    have hne_bc : σ.symm b ≠ σ.symm c := σ.symm.injective.ne hbc.ne
    have hne_ac : σ.symm a ≠ σ.symm c := σ.symm.injective.ne hac
    rcases lt_or_gt_of_ne hne_ab with hab_lt | hba_lt <;>
      rcases lt_or_gt_of_ne hne_bc with hbc_lt | hcb_lt
    · exact Or.inl ⟨hab_lt, hbc_lt⟩
    · rcases lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
      · exact (hnac (by
          simpa using hC hac_lt hcb_lt (by simpa using hab) (by simpa using hbc.symm))).elim
      · exact (hnac (by
          simpa using (hC hca_lt hab_lt (by simpa using hbc.symm)
            (by simpa using hab)).symm)).elim
    · rcases lt_or_gt_of_ne hne_ac with hac_lt | hca_lt
      · exact (hnac (by
          simpa using hCo hba_lt hac_lt (by simpa using hbc) (by simpa using hab.symm))).elim
      · exact (hnac (by
          simpa using (hCo hbc_lt hca_lt (by simpa using hab.symm)
            (by simpa using hbc)).symm)).elim
    · exact Or.inr ⟨hcb_lt, hba_lt⟩

/-- `IsLeftRightOrdering G σ` is equivalent to avoiding all three patterns of Figure 8
(`main.tex:826`). -/
theorem isLeftRightOrdering_iff_patterns {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    IsLeftRightOrdering G σ ↔
      AvoidsChordalPattern G σ ∧ AvoidsCoChordalPattern G σ ∧ AvoidsCocomp G σ := by
  rw [isLeftRightOrdering_iff, avoidsChordalPattern_iff,
    avoidsCoChordalPattern_iff, avoidsCocomp_iff]
  constructor
  · intro h
    refine ⟨fun i j k hij hjk hik _ ↦ (h hij hjk hik).1,
      fun i j k hij hjk hik _ ↦ (h hij hjk hik).2,
      fun i j k hij hjk hik ↦ Or.inl (h hij hjk hik).1⟩
  · rintro ⟨hC, hCo, hCC⟩ i j k hij hjk hik
    rcases hCC hij hjk hik with hab | hbc
    · exact ⟨hab, hCo hij hjk hik hab⟩
    · exact ⟨hC hij hjk hik hbc, hbc⟩

/-- `IsConsecutiveNeighborhoodOrdering G σ` is equivalent to `IsLeftRightOrdering G σ`
(`main.tex:774, 826`). -/
theorem isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering {G : SimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} :
    IsConsecutiveNeighborhoodOrdering G σ ↔ IsLeftRightOrdering G σ := by
  rw [isConsecutiveNeighborhoodOrdering_iff, isLeftRightOrdering_iff]
  constructor
  · intro h i j k hij hjk hik
    have h1 := h (σ i) (le_of_lt hij) (le_of_lt hjk) (Or.inl rfl) (Or.inr hik)
    have h2 := h (σ k) (le_of_lt hij) (le_of_lt hjk) (Or.inr hik.symm) (Or.inl rfl)
    refine ⟨h1.resolve_left (σ.injective.ne (ne_of_gt hij)),
      (h2.resolve_left (σ.injective.ne (ne_of_lt hjk))).symm⟩
  · intro h v i j k hij hjk hi hk
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact hi
    rcases eq_or_lt_of_le hjk with rfl | hjk_lt
    · exact hk
    by_cases hv : σ j = v
    · exact Or.inl hv
    right
    rcases hi with rfl | hvi <;> rcases hk with hkv | hvk
    · exact (ne_of_lt (lt_trans hij_lt hjk_lt) (σ.injective hkv.symm)).elim
    · exact (h hij_lt hjk_lt hvk).1
    · rw [← hkv] at hvi ⊢
      exact (h hij_lt hjk_lt hvi.symm).2.symm
    · have hne_iv : σ.symm (σ i) ≠ σ.symm v := σ.symm.injective.ne hvi.ne.symm
      have hne_jv : σ.symm (σ j) ≠ σ.symm v := σ.symm.injective.ne hv
      have hne_kv : σ.symm (σ k) ≠ σ.symm v := σ.symm.injective.ne hvk.ne.symm
      simp only [Equiv.symm_apply_apply] at hne_iv hne_jv hne_kv
      rcases lt_or_gt_of_ne hne_jv with hjl | hlj
      · have hil : i < σ.symm v := lt_trans hij_lt hjl
        have h1 := h hij_lt hjl (by simpa using hvi.symm)
        exact (by simpa using h1.2.symm)
      · have hlk : σ.symm v < k := lt_trans hlj hjk_lt
        have h1 := h hlj hjk_lt (by simpa using hvk)
        exact (by simpa using h1.1)

/-- **Corollary `\ref{cestdejacela}`** (`main.tex:832-835`): a bisimplicial elimination ordering
(equivalently, an indifference ordering) that also avoids the cocomparability pattern is a
Left-Right ordering. -/
theorem isLeftRightOrdering_of_bisimplicial_and_cocomp {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hbi : IsBisimplicialEliminationOrdering G σ) (hcc : AvoidsCocomp G σ) :
    IsLeftRightOrdering G σ := by
  rw [isLeftRightOrdering_iff_patterns]
  have ⟨h1, h2⟩ := isBisimplicialEliminationOrdering_iff_patterns.mp hbi
  exact ⟨h1, h2, hcc⟩

theorem isLeftRightOrdering_of_indifference_and_cocomp {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hind : IsIndifferenceOrdering G σ) (hcc : AvoidsCocomp G σ) :
    IsLeftRightOrdering G σ :=
  isLeftRightOrdering_of_bisimplicial_and_cocomp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mp hind) hcc

/-- Reversing a Left-Right ordering yields a Left-Right ordering. -/
theorem IsLeftRightOrdering.mirror {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (h : IsLeftRightOrdering G σ) : IsLeftRightOrdering G (mirrorOrder σ) := by
  rw [isLeftRightOrdering_iff] at h ⊢
  intro i j k hij hjk hik
  have h1 := h (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
    (by simpa [mirrorOrder_apply] using hik.symm)
  exact ⟨by simpa [mirrorOrder_apply] using h1.2.symm,
    by simpa [mirrorOrder_apply] using h1.1.symm⟩

/-- Reversing a bisimplicial elimination ordering yields a bisimplicial elimination ordering. -/
theorem IsBisimplicialEliminationOrdering.mirror {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (h : IsBisimplicialEliminationOrdering G σ) :
    IsBisimplicialEliminationOrdering G (mirrorOrder σ) := by
  rw [isBisimplicialEliminationOrdering_iff, mirrorOrder_mirrorOrder]
  exact ⟨h.2, h.1⟩

/-- Every interval ordering of a unit-interval realizer is a Left-Right ordering (`main.tex:771`).
-/
theorem IsIntervalOrdering.isLeftRightOrdering {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (h : IsIntervalOrdering G σ) : IsLeftRightOrdering G σ := by
  obtain ⟨p, hp, hmono⟩ := h
  rw [isLeftRightOrdering_iff]
  intro i j k hij hjk hik
  have h1 : p (σ i) ≤ p (σ j) := hmono (le_of_lt hij)
  have h2 : p (σ j) ≤ p (σ k) := hmono (le_of_lt hjk)
  have h3 : |p (σ i) - p (σ k)| ≤ 1 := (hp _ _ hik.ne).mp hik
  rw [abs_le] at h3
  refine ⟨(hp _ _ (σ.injective.ne (ne_of_lt hij))).mpr (abs_le.mpr ⟨by linarith, by linarith⟩),
    (hp _ _ (σ.injective.ne (ne_of_lt hjk))).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

end OrderingPatternEquivalences

section GreedyRealizerAndTheoremBasic

variable {V : Type*}

/-- Greedy strictly-increasing unit-interval realizer from any Left-Right ordering: produces
`p : Fin n → ℝ` strictly increasing with `G.Adj (σ i) (σ j) → p j - p i < 1` and
`¬ G.Adj (σ i) (σ j) → 1 < p j - p i` for all `i < j`. -/
theorem exists_strict_unit_realizer_of_isLeftRightOrdering {G : SimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} (hLR : IsLeftRightOrdering G σ) :
    ∃ p : Fin n → ℝ,
      (∀ ⦃i j : Fin n⦄, i < j → p i < p j) ∧
      (∀ ⦃i j : Fin n⦄, i < j → G.Adj (σ i) (σ j) → p j - p i < 1) ∧
      (∀ ⦃i j : Fin n⦄, i < j → ¬ G.Adj (σ i) (σ j) → 1 < p j - p i) := by
  classical
  have hpref : ∀ m (hm : m ≤ n),
      ∃ p : Fin m → ℝ,
        (∀ ⦃i j : Fin m⦄, i < j → p i < p j) ∧
        (∀ ⦃i j : Fin m⦄, i < j →
          G.Adj (σ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) (σ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) →
          p j - p i < 1) ∧
        (∀ ⦃i j : Fin m⦄, i < j →
          ¬ G.Adj (σ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) (σ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) →
          1 < p j - p i) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hinc, hadj_lt, hnadj_gt⟩ := ih (Nat.le_of_succ_le hm)
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨fun _ ↦ 0, fun i j hij ↦ by omega, fun i j hij _ ↦ by omega,
          fun i j hij _ ↦ by omega⟩
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let last : Fin m := ⟨m - 1, by omega⟩
        let kFin : Fin n := ⟨m, hm⟩
        let S : Finset (Fin m) :=
          Finset.univ.filter (fun i ↦ G.Adj (σ ⟨i.val,
            lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩)
            (σ kFin))
        let x : ℝ :=
          if hS : S.Nonempty then
            let j0 := S.min' hS
            let L := if hj0 : 0 < j0.val then
              max (p last) (p ⟨j0.val - 1, by omega⟩ + 1)
            else p last
            (L + (p j0 + 1)) / 2
          else p last + 2
        have hx_gt_last : p last < x := by
          dsimp only [x]
          split_ifs with hS hj0
          · set j0 := S.min' hS
            have hj0_adj : G.Adj (σ ⟨j0.val, by omega⟩) (σ kFin) :=
              (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            have hlast_lt : p last < p j0 + 1 := by
              rcases eq_or_lt_of_le (show j0 ≤ last by change j0.val ≤ m - 1; omega) with
                heq | hlt
              · rw [heq]; linarith
              · have h1 := (hLR (i := ⟨j0.val, by omega⟩) (j := ⟨last.val, by omega⟩) (k := kFin)
                  hlt (by change m - 1 < m; omega) hj0_adj).1
                linarith [hadj_lt hlt h1]
            have hprev_lt : p ⟨j0.val - 1, by omega⟩ + 1 < p j0 + 1 := by
              have := hinc (show (⟨j0.val - 1, by omega⟩ : Fin m) < j0 by
                change j0.val - 1 < j0.val; omega)
              linarith
            have hmax : max (p last) (p ⟨j0.val - 1, by omega⟩ + 1) < p j0 + 1 :=
              max_lt hlast_lt hprev_lt
            linarith [le_max_left (p last) (p ⟨j0.val - 1, by omega⟩ + 1)]
          · set j0 := S.min' hS
            have hj0_adj : G.Adj (σ ⟨j0.val, by omega⟩) (σ kFin) :=
              (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            have hlast_lt : p last < p j0 + 1 := by
              rcases eq_or_lt_of_le (show j0 ≤ last by change j0.val ≤ m - 1; omega) with
                heq | hlt
              · rw [heq]; linarith
              · have h1 := (hLR (i := ⟨j0.val, by omega⟩) (j := ⟨last.val, by omega⟩) (k := kFin)
                  hlt (by change m - 1 < m; omega) hj0_adj).1
                linarith [hadj_lt hlt h1]
            linarith
          · linarith
        have hx_adj : ∀ i : Fin m,
            G.Adj (σ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) (σ kFin) →
            x - p i < 1 := by
          intro i hi
          have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          set j0 := S.min' hS
          have hj0_le : j0 ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          have hp_le : p j0 ≤ p i := by
            rcases eq_or_lt_of_le hj0_le with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hinc hlt)
          have hj0_adj : G.Adj (σ ⟨j0.val, by omega⟩) (σ kFin) :=
            (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          have hlast_lt : p last < p j0 + 1 := by
            rcases eq_or_lt_of_le (show j0 ≤ last by change j0.val ≤ m - 1; omega) with heq | hlt
            · rw [heq]; linarith
            · have h1 := (hLR (i := ⟨j0.val, by omega⟩) (j := ⟨last.val, by omega⟩) (k := kFin)
                hlt (by change m - 1 < m; omega) hj0_adj).1
              linarith [hadj_lt hlt h1]
          have hx_lt : x < p j0 + 1 := by
            dsimp only [x]
            simp only [hS, ↓reduceDIte]
            split_ifs with hj0
            · have hprev_lt : p ⟨j0.val - 1, by omega⟩ + 1 < p j0 + 1 := by
                have := hinc (show (⟨j0.val - 1, by omega⟩ : Fin m) < j0 by
                  change j0.val - 1 < j0.val; omega)
                linarith
              have hmax := max_lt hlast_lt hprev_lt
              linarith
            · linarith
          linarith
        have hx_nadj : ∀ i : Fin m,
            ¬ G.Adj (σ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) (σ kFin) →
            1 < x - p i := by
          intro i hni
          by_cases hS : S.Nonempty
          · set j0 := S.min' hS
            have hj0_adj : G.Adj (σ ⟨j0.val, by omega⟩) (σ kFin) :=
              (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
            have hi_lt : i < j0 := by
              by_contra hge
              push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hlt
              · exact hni hj0_adj
              · exact hni (hLR (i := ⟨j0.val, by omega⟩) (j := ⟨i.val, by omega⟩) (k := kFin)
                  hlt (by change i.val < m; omega) hj0_adj).2
            have hj0_pos : 0 < j0.val := by change i.val < j0.val at hi_lt; omega
            have hi_le_prev : i ≤ ⟨j0.val - 1, by omega⟩ := by
              change i.val ≤ j0.val - 1; change i.val < j0.val at hi_lt; omega
            have hp_le : p i ≤ p ⟨j0.val - 1, by omega⟩ := by
              rcases eq_or_lt_of_le hi_le_prev with heq | hlt
              · rw [heq]
              · exact le_of_lt (hinc hlt)
            have hlast_lt : p last < p j0 + 1 := by
              rcases eq_or_lt_of_le (show j0 ≤ last by change j0.val ≤ m - 1; omega) with heq | hlt
              · rw [heq]; linarith
              · have h1 := (hLR (i := ⟨j0.val, by omega⟩) (j := ⟨last.val, by omega⟩) (k := kFin)
                  hlt (by change m - 1 < m; omega) hj0_adj).1
                linarith [hadj_lt hlt h1]
            have hprev_lt : p ⟨j0.val - 1, by omega⟩ + 1 < p j0 + 1 := by
              have := hinc (show (⟨j0.val - 1, by omega⟩ : Fin m) < j0 by
                change j0.val - 1 < j0.val; omega)
              linarith
            have hx_gt : p ⟨j0.val - 1, by omega⟩ + 1 < x := by
              have hj0_pos' : 0 < (S.min' hS).val := hj0_pos
              dsimp only [x]
              simp only [hS, hj0_pos', ↓reduceDIte]
              have hmax := max_lt hlast_lt hprev_lt
              linarith [le_max_right (p last) (p ⟨j0.val - 1, by omega⟩ + 1)]
            linarith
          · have hp_le : p i ≤ p last := by
              rcases eq_or_lt_of_le (show i ≤ last by change i.val ≤ m - 1; omega) with rfl | hlt
              · exact le_rfl
              · exact le_of_lt (hinc hlt)
            have hx_eq : x = p last + 2 := by dsimp only [x]; simp only [hS, ↓reduceDIte]
            linarith
        let p' : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val < m then p ⟨i.val, hi⟩ else x
        refine ⟨p', fun i j hij ↦ ?_, fun i j hij hadj ↦ ?_, fun i j hij hnadj ↦ ?_⟩
        · have hi : i.val < m := by omega
          by_cases hj : j.val < m
          · simp only [p', hi, hj, ↓reduceDIte]
            exact hinc (show (⟨i.val, hi⟩ : Fin m) < ⟨j.val, hj⟩ from hij)
          · simp only [p', hi, hj, ↓reduceDIte]
            rcases eq_or_lt_of_le (show (⟨i.val, hi⟩ : Fin m) ≤ last by
              change i.val ≤ m - 1; omega) with heq | hlt
            · rw [heq]; exact hx_gt_last
            · exact lt_trans (hinc hlt) hx_gt_last
        · have hi : i.val < m := by omega
          by_cases hj : j.val < m
          · simp only [p', hi, hj, ↓reduceDIte]
            exact hadj_lt (show (⟨i.val, hi⟩ : Fin m) < ⟨j.val, hj⟩ from hij) hadj
          · simp only [p', hi, hj, ↓reduceDIte]
            have hjm : j.val = m := by omega
            have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin n) = kFin := Fin.ext hjm
            rw [hj_eq] at hadj
            exact hx_adj ⟨i.val, hi⟩ hadj
        · have hi : i.val < m := by omega
          by_cases hj : j.val < m
          · simp only [p', hi, hj, ↓reduceDIte]
            exact hnadj_gt (show (⟨i.val, hi⟩ : Fin m) < ⟨j.val, hj⟩ from hij) hnadj
          · simp only [p', hi, hj, ↓reduceDIte]
            have hjm : j.val = m := by omega
            have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin n) = kFin := Fin.ext hjm
            rw [hj_eq] at hnadj
            exact hx_nadj ⟨i.val, hi⟩ hnadj
  simpa using hpref n le_rfl

/-- Every graph with a Left-Right ordering admits a strict unit-interval realizer with the same
ordering (so `IsIntervalOrdering`, `IsProperIntervalGraph`, `IsUnitIntervalGraph`, and
`IsIndifferenceGraph` all follow immediately). -/
theorem IsLeftRightOrdering.isIntervalOrdering {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hLR : IsLeftRightOrdering G σ) : IsIntervalOrdering G σ := by
  obtain ⟨p, hinc, hadj, hnadj⟩ := exists_strict_unit_realizer_of_isLeftRightOrdering hLR
  refine ⟨fun v ↦ p (σ.symm v), fun u v huv ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases lt_or_gt_of_ne (σ.symm.injective.ne huv) with hlt | hgt
    · constructor
      · intro h
        have h1 := hadj hlt (by simpa using h)
        have h2 := hinc hlt
        rw [abs_le]; constructor <;> linarith
      · intro h
        by_contra hna
        have h1 := hnadj hlt (by simpa using hna)
        rw [abs_le] at h; linarith
    · constructor
      · intro h
        have h1 := hadj hgt (by simpa using h.symm)
        have h2 := hinc hgt
        rw [abs_le]; constructor <;> linarith
      · intro h
        by_contra hna
        have h1 := hnadj hgt (by simpa using fun hx ↦ hna hx.symm)
        rw [abs_le] at h; linarith
  · simp only [Equiv.symm_apply_apply]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hinc hlt)

theorem IsLeftRightOrdering.isProperIntervalGraph {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hLR : IsLeftRightOrdering G σ) : IsProperIntervalGraph G := by
  obtain ⟨p, hinc, hadj, hnadj⟩ := exists_strict_unit_realizer_of_isLeftRightOrdering hLR
  refine ⟨fun v ↦ p (σ.symm v), fun v ↦ p (σ.symm v) + 1, fun _ ↦ by linarith, fun u v huv ↦ ?_,
    fun u v huv hsub ↦ ?_⟩
  · rw [icc_unit_inter_nonempty_iff]
    rcases lt_or_gt_of_ne (σ.symm.injective.ne huv) with hlt | hgt
    · constructor
      · intro h; have h1 := hadj hlt (by simpa using h); have h2 := hinc hlt
        rw [abs_le]; constructor <;> linarith
      · intro h; by_contra hna; have h1 := hnadj hlt (by simpa using hna)
        rw [abs_le] at h; linarith
    · constructor
      · intro h; have h1 := hadj hgt (by simpa using h.symm); have h2 := hinc hgt
        rw [abs_le]; constructor <;> linarith
      · intro h; by_contra hna; have h1 := hnadj hgt (by simpa using fun hx ↦ hna hx.symm)
        rw [abs_le] at h; linarith
  · have h1 := hsub (Set.left_mem_Icc.mpr (by linarith : p (σ.symm u) ≤ p (σ.symm u) + 1))
    have h2 := hsub (Set.right_mem_Icc.mpr (by linarith : p (σ.symm u) ≤ p (σ.symm u) + 1))
    have heq : p (σ.symm u) = p (σ.symm v) := by linarith [h1.1, h2.2]
    rcases lt_or_gt_of_ne (σ.symm.injective.ne huv) with hlt | hgt
    · linarith [hinc hlt]
    · linarith [hinc hgt]

/-- Every finite unit interval graph admits an interval ordering (hence a Left-Right ordering and
a proper interval representation). -/
theorem IsUnitIntervalGraph.exists_isIntervalOrdering [Fintype V] {G : SimpleGraph V}
    (h : IsUnitIntervalGraph G) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsIntervalOrdering G σ := by
  classical
  obtain ⟨p, hp⟩ := isUnitIntervalGraph_iff_isIndifferenceGraph.mp h
  let e0 := (Fintype.equivFin V).symm
  let L := (priorityList e0).mergeSort (fun u v ↦ decide (p u ≤ p v))
  have hperm : L.Perm (priorityList e0) := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (nodup_priorityList e0)
  have hmem : ∀ v : V, v ∈ L := fun v ↦ hperm.mem_iff.mpr (mem_priorityList e0 v)
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, length_priorityList]
  have hpair : L.Pairwise (fun u v ↦ p u ≤ p v) := by
    have hpw := List.pairwise_mergeSort (l := priorityList e0) (le := fun u v ↦ decide (p u ≤ p v))
      (trans := fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (total := fun a b ↦ by
        simp only [Bool.or_eq_true_iff, decide_eq_true_eq]; exact le_total (p a) (p b))
    exact hpw.imp fun hab ↦ by simpa using hab
  let σ := listToEquiv L hlen hnd hmem
  refine ⟨σ, p, hp, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt

theorem IsUnitIntervalGraph.isProperIntervalGraph [Finite V] {G : SimpleGraph V}
    (h : IsUnitIntervalGraph G) : IsProperIntervalGraph G := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := h.exists_isIntervalOrdering
  exact hσ.isLeftRightOrdering.isProperIntervalGraph

/-- Every proper interval graph is an interval graph and `K_{1,3}`-free (`Theorem \ref{basic}`,
`(i) → (iii)`). -/
theorem IsProperIntervalGraph.isInterval_and_clawFree {G : SimpleGraph V}
    (h : IsProperIntervalGraph G) :
    IsIntervalGraph G ∧ IsEmpty (clawGraph3 ↪g G) := by
  obtain ⟨l, r, hlr, hadj, hprop⟩ := h
  refine ⟨isIntervalGraph_iff.mpr ⟨l, r, hlr, hadj⟩, ⟨fun f ↦ ?_⟩⟩
  let c := f none
  let x := f (some 0)
  let y := f (some 1)
  let z := f (some 2)
  have hcx : G.Adj c x := f.map_adj_iff.mpr (by simp [clawGraph3])
  have hcy : G.Adj c y := f.map_adj_iff.mpr (by simp [clawGraph3])
  have hcz : G.Adj c z := f.map_adj_iff.mpr (by simp [clawGraph3])
  have hnxy : ¬ G.Adj x y := fun h ↦ by simpa [clawGraph3] using f.map_adj_iff.mp h
  have hnxz : ¬ G.Adj x z := fun h ↦ by simpa [clawGraph3] using f.map_adj_iff.mp h
  have hnyz : ¬ G.Adj y z := fun h ↦ by simpa [clawGraph3] using f.map_adj_iff.mp h
  have hxy : x ≠ y := f.injective.ne (by decide)
  have hxz : x ≠ z := f.injective.ne (by decide)
  have hyz : y ≠ z := f.injective.ne (by decide)
  -- Three pairwise disjoint intervals all intersecting `[l c, r c]` force the middle one to lie
  -- inside `[l c, r c]`, contradicting `hprop`!
  have hdisj : ∀ u v : V, u ≠ v → ¬ G.Adj u v → r u < l v ∨ r v < l u := fun u v huv hna ↦ by
    have hnot := (icc_inter_nonempty_iff (hlr u) (hlr v)).not.mp ((hadj u v huv).not.mp hna)
    rw [not_and_or, not_le, not_le] at hnot
    exact hnot.symm
  have hsub_of_mid : ∀ a b d : V, b ≠ c → r a < l b → r b < l d →
      G.Adj c a → G.Adj c d → False := fun a b d hbc hab hbd hca hcd ↦ by
    have h1 := (icc_inter_nonempty_iff (hlr c) (hlr a)).mp ((hadj c a hca.ne).mp hca)
    have h2 := (icc_inter_nonempty_iff (hlr c) (hlr d)).mp ((hadj c d hcd.ne).mp hcd)
    exact hprop b c hbc fun t ⟨ht1, ht2⟩ ↦ ⟨by linarith [h1.1], by linarith [h2.2]⟩
  rcases hdisj x y hxy hnxy with h1 | h1 <;>
    rcases hdisj x z hxz hnxz with h2 | h2 <;>
    rcases hdisj y z hyz hnyz with h3 | h3
  · exact hsub_of_mid x y z hcy.ne.symm h1 h3 hcx hcz
  · exact hsub_of_mid x z y hcz.ne.symm h2 h3 hcx hcy
  · linarith [hlr x, hlr y, hlr z]
  · exact hsub_of_mid z x y hcx.ne.symm h2 h1 hcz hcy
  · exact hsub_of_mid y x z hcx.ne.symm h1 h2 hcy hcz
  · linarith [hlr x, hlr y, hlr z]
  · exact hsub_of_mid y z x hcz.ne.symm h3 h2 hcy hcx
  · exact hsub_of_mid z y x hcy.ne.symm h3 h1 hcz hcx

/-- Asteroidal-triple obstruction: no interval graph contains 3 pairwise non-adjacent vertices
where each pair is connected by a walk avoiding the closed neighborhood of the third. -/
private lemma not_isIntervalGraph_of_asteroidalTriple {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c)
    (pab : G.Walk a b) (hpab : ∀ v ∈ pab.support, v ≠ c ∧ ¬ G.Adj c v)
    (pac : G.Walk a c) (hpac : ∀ v ∈ pac.support, v ≠ b ∧ ¬ G.Adj b v)
    (pbc : G.Walk b c) (hpbc : ∀ v ∈ pbc.support, v ≠ a ∧ ¬ G.Adj a v) :
    ¬ IsIntervalGraph G := by
  intro hI
  obtain ⟨l, r, hlr, hadj⟩ := isIntervalGraph_iff.mp hI
  have hcross : ∀ {u w m : V} (p : G.Walk u w),
      r u < l m → r m < l w → ∃ v ∈ p.support, v = m ∨ G.Adj m v := by
    intro u w m p
    induction p with
    | @nil u' => intro h1 h2; linarith [hlr m, hlr u']
    | @cons x y z hxy q ih =>
      intro hx hz
      by_cases hy : r y < l m
      · obtain ⟨v, hv, hvm⟩ := ih hy hz
        exact ⟨v, List.mem_cons_of_mem x hv, hvm⟩
      · push Not at hy
        refine ⟨y, List.mem_cons_of_mem x q.start_mem_support, ?_⟩
        by_cases hym : y = m
        · exact Or.inl hym
        · right
          have h1 := (icc_inter_nonempty_iff (hlr x) (hlr y)).mp ((hadj x y hxy.ne).mp hxy)
          exact (hadj m y (Ne.symm hym)).mpr ((icc_inter_nonempty_iff (hlr m) (hlr y)).mpr
            ⟨by linarith [hlr m], by linarith [hlr m, h1.2]⟩)
  have hdisj : ∀ u v : V, u ≠ v → ¬ G.Adj u v → r u < l v ∨ r v < l u := fun u v huv hna ↦ by
    have hnot := (icc_inter_nonempty_iff (hlr u) (hlr v)).not.mp ((hadj u v huv).not.mp hna)
    rw [not_and_or, not_le, not_le] at hnot
    exact hnot.symm
  rcases hdisj a b hab hnab with h1 | h1 <;>
    rcases hdisj a c hac hnac with h2 | h2 <;>
    rcases hdisj b c hbc hnbc with h3 | h3
  · obtain ⟨v, hv, hvm⟩ := hcross pac h1 h3
    rcases hvm with rfl | hbad
    · exact (hpac _ hv).1 rfl
    · exact (hpac _ hv).2 hbad
  · obtain ⟨v, hv, hvm⟩ := hcross pab h2 h3
    rcases hvm with rfl | hbad
    · exact (hpab _ hv).1 rfl
    · exact (hpab _ hv).2 hbad
  · linarith [hlr a, hlr b, hlr c]
  · obtain ⟨v, hv, hvm⟩ := hcross pbc.reverse h2 h1
    rcases hvm with rfl | hbad
    · exact (hpbc _ (by simpa using hv)).1 rfl
    · exact (hpbc _ (by simpa using hv)).2 hbad
  · obtain ⟨v, hv, hvm⟩ := hcross pbc h1 h2
    rcases hvm with rfl | hbad
    · exact (hpbc _ hv).1 rfl
    · exact (hpbc _ hv).2 hbad
  · linarith [hlr a, hlr b, hlr c]
  · obtain ⟨v, hv, hvm⟩ := hcross pab.reverse h3 h2
    rcases hvm with rfl | hbad
    · exact (hpab _ (by simpa using hv)).1 rfl
    · exact (hpab _ (by simpa using hv)).2 hbad
  · obtain ⟨v, hv, hvm⟩ := hcross pac.reverse h3 h1
    rcases hvm with rfl | hbad
    · exact (hpac _ (by simpa using hv)).1 rfl
    · exact (hpac _ (by simpa using hv)).2 hbad

theorem not_isIntervalGraph_threeSunGraph : ¬ IsIntervalGraph threeSunGraph := by
  have h01 : threeSunGraph.Adj 0 1 := by decide
  have h12 : threeSunGraph.Adj 1 2 := by decide
  have h03 : threeSunGraph.Adj 0 3 := by decide
  have h35 : threeSunGraph.Adj 3 5 := by decide
  have h24 : threeSunGraph.Adj 2 4 := by decide
  have h45 : threeSunGraph.Adj 4 5 := by decide
  exact not_isIntervalGraph_of_asteroidalTriple (a := 0) (b := 2) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Walk.cons h01 (Walk.cons h12 Walk.nil))
      (by
        intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl <;> decide)
    (Walk.cons h03 (Walk.cons h35 Walk.nil))
      (by
        intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl <;> decide)
    (Walk.cons h24 (Walk.cons h45 Walk.nil))
      (by
        intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl <;> decide)

theorem not_isIntervalGraph_netGraph : ¬ IsIntervalGraph netGraph := by
  have h01 : netGraph.Adj 0 1 := by decide
  have h12 : netGraph.Adj 1 2 := by decide
  have h24 : netGraph.Adj 2 4 := by decide
  have h13 : netGraph.Adj 1 3 := by decide
  have h35 : netGraph.Adj 3 5 := by decide
  have h23 : netGraph.Adj 2 3 := by decide
  exact not_isIntervalGraph_of_asteroidalTriple (a := 0) (b := 4) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h24 Walk.nil)))
    (by
      intro v hv
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide)
    (Walk.cons h01 (Walk.cons h13 (Walk.cons h35 Walk.nil)))
    (by
      intro v hv
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide)
    (Walk.cons h24.symm (Walk.cons h23 (Walk.cons h35 Walk.nil)))
    (by
      intro v hv
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide)

/-- `IsIntervalGraph` is hereditary under induced embeddings. -/
theorem IsIntervalGraph.of_embedding {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsIntervalGraph G) (f : H ↪g G) : IsIntervalGraph H := by
  obtain ⟨l, r, hlr, hadj⟩ := isIntervalGraph_iff.mp hG
  exact isIntervalGraph_iff.mpr ⟨l ∘ f, r ∘ f, fun w ↦ hlr (f w), fun u v huv ↦ by
    rw [← f.map_adj_iff]; exact hadj (f u) (f v) (f.injective.ne huv)⟩

/-- Every `K_{1,3}`-free interval graph is chordal and `(K_{1,3}, 3-sun, net)`-free
(`Theorem \ref{basic}`, `(iii) → (iv)`). -/
theorem IsIntervalGraph.chordal_and_forbidden_free [Finite V] {G : SimpleGraph V}
    (hI : IsIntervalGraph G) (hClaw : IsEmpty (clawGraph3 ↪g G)) :
    G.IsChordal ∧ IsEmpty (clawGraph3 ↪g G) ∧ IsEmpty (threeSunGraph ↪g G) ∧
      IsEmpty (netGraph ↪g G) :=
  ⟨hI.isChordal, hClaw, ⟨fun f ↦ not_isIntervalGraph_threeSunGraph (hI.of_embedding f)⟩,
    ⟨fun f ↦ not_isIntervalGraph_netGraph (hI.of_embedding f)⟩⟩

end GreedyRealizerAndTheoremBasic

end Papers.arxiv_2605_02387
