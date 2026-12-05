module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2611_23018.PetersenConstruction

/-!
# Consequences: Smallest Member, Edge Spectrum, Asymptotics, and Induced Subgraphs

This module formalizes Section 2.4 (`subsec:consequences`) and the affirmative resolution of
Grötschel's 1978 question (Section 1) from `arXiv:2611.23018v1`:

* The $200$-vertex, $310$-edge bipartite hypotraceable graph
  `Papers.arxiv_2611_23018.petersenEmptyGraph` ($G_0$) with $20$ vertices of degree $4$ and $180$
  vertices of degree $3$, resolving Grötschel's question affirmatively
  (`Papers.arxiv_2611_23018.exists_isBipartite_isHypotraceable`).
* The ladder-based family `Papers.arxiv_2611_23018.petersenLadderGraph` ($G_S$) for
  $L_r \le S \le K_{r,r}$ ($r \ge 1$) on $200 + 2r$ vertices and $312 + |E(S)|$ edges.
* Theorem 7(i) (`thm:edges`): for every even $n \ge 200$, existence of a bipartite hypotraceable
  graph of order $n$ with $20$ vertices of degree $4$ and all others of degree $3$; and for every
  even $n \ge 202$, attainment of every edge count $m \in [3n/2 + 10, (n - 200)^2 / 4 + 312]$.
* Theorem 7(ii) (`thm:edges`, `thm:asymptotics`): the maximum edge count
  `Papers.arxiv_2611_23018.maxBipartiteHypotraceableEdges` of a bipartite hypotraceable graph of
  even order $n$ satisfies $(1/4 + o(1)) n^2$, and the isomorphism-class count
  `bipartiteHypotraceableIsoCount` satisfies $h(n) \ge 2^{(1/4 + o(1)) n^2}$.
* Theorem 7(iii) (`thm:edges`, `thm:induced`): every finite bipartite graph on $s \ge 1$ vertices
  occurs as an induced subgraph of a bipartite hypotraceable graph on $2s + 202$ vertices.

## Main declarations

* `Papers.arxiv_2611_23018.petersenEmptyConfig`, `Papers.arxiv_2611_23018.petersenEmptyGraph`: the
  $200$-vertex graph $G_0$.
* `Papers.arxiv_2611_23018.exists_isBipartite_isHypotraceable`: affirmative answer to Grötschel's
  question.
* `Papers.arxiv_2611_23018.petersenLadderConfig`, `Papers.arxiv_2611_23018.petersenLadderGraph`:
  the $(200 + 2r)$-vertex graphs $G_S$.
* `Papers.arxiv_2611_23018.exists_bipartite_hypotraceable_degFour_degThree`,
  `Papers.arxiv_2611_23018.exists_bipartite_hypotraceable_card_edgeFinset`: Theorem 7(i).
* `Papers.arxiv_2611_23018.maxBipartiteHypotraceableEdges`,
  `Papers.arxiv_2611_23018.bipartiteHypotraceableIsoCount`,
  `Papers.arxiv_2611_23018.maxBipartiteHypotraceableEdges_isLittleO`,
  `Papers.arxiv_2611_23018.maxBipartiteHypotraceableEdges_tendsto`,
  `Papers.arxiv_2611_23018.bipartiteHypotraceableIsoCount_ge_pow_factorial`,
  `Papers.arxiv_2611_23018.bipartiteHypotraceableIsoCount_asymptotic_lower`: Theorem 7(ii).
* `Papers.arxiv_2611_23018.exists_bipartite_hypotraceable_induced_iso`: Theorem 7(iii).

## Source correspondence

Anchored to `main.tex` (`arXiv:2611.23018v1`, Sections 1 and 2.4):

* Grötschel's 1978 question (Section 1): `exists_isBipartite_isHypotraceable`.
* Family members $G_0$ and $G_S$ (`subsec:consequences`): `petersenEmptyGraph`,
  `petersenLadderGraph`.
* Theorem 7 (`\label{thm:edges}`) part (i):
  `exists_bipartite_hypotraceable_degFour_degThree`,
  `exists_bipartite_hypotraceable_card_edgeFinset`.
* Theorem 7 (`\label{thm:edges}`, `\label{thm:asymptotics}`) part (ii):
  `maxBipartiteHypotraceableEdges_isLittleO`, `maxBipartiteHypotraceableEdges_tendsto`,
  `bipartiteHypotraceableIsoCount_ge_pow_factorial`,
  `bipartiteHypotraceableIsoCount_asymptotic_lower`.
* Theorem 7 (`\label{thm:edges}`, `\label{thm:induced}`) part (iii):
  `exists_bipartite_hypotraceable_induced_iso`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

section TransportHelpers

private lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsBipartite) : H.IsBipartite :=
  hG.of_hom e.symm.toHom

private lemma card_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card]
  exact (Set.toFinset_card G.edgeSet).symm

private lemma card_filter_degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : ℕ) :
    (Finset.univ.filter (fun w : W ↦ H.degree w = d)).card =
      (Finset.univ.filter (fun v : V ↦ G.degree v = d)).card := by
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← e.symm.degree_eq w] at hw
    exact hw
  · exact e.symm.injective h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rw [e.degree_eq v]
    exact hv

private lemma card_filter_sigma_terminals (C : Fin 5 → CenterGraph.{0})
    [∀ e, Fintype (C e).Vertex] [∀ e, DecidableEq (C e).Vertex] :
    (Finset.univ.filter (fun v : Σ e : Fin 5, XVertex (C e).Vertex ↦
      v.2 = xTermCL ∨ v.2 = xTermDL ∨ v.2 = xTermCR ∨ v.2 = xTermDR)).card = 20 := by
  classical
  have hbij :
      (Finset.univ.filter (fun v : Σ e : Fin 5, XVertex (C e).Vertex ↦
        v.2 = xTermCL ∨ v.2 = xTermDL ∨ v.2 = xTermCR ∨ v.2 = xTermDR)).card =
      (Finset.univ.sigma (fun e : Fin 5 ↦
        Finset.univ.filter (fun v : XVertex (C e).Vertex ↦
          v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR))).card := by
    refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hx
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
  rw [hbij, Finset.card_sigma]
  have h4 : ∀ e : Fin 5,
      (Finset.univ.filter (fun v : XVertex (C e).Vertex ↦
        v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR)).card = 4 := by
    intro e
    have hset : Finset.univ.filter (fun v : XVertex (C e).Vertex ↦
        v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR) =
        {xTermCL, xTermDL, xTermCR, xTermDR} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    rw [hset]
    rw [Finset.card_insert_of_notMem (by simp [xTermCL_ne_xTermDL, xTermCL_ne_xTermCR,
        xTermCL_ne_xTermDR]),
      Finset.card_insert_of_notMem (by simp [xTermDL_ne_xTermCR, xTermDL_ne_xTermDR]),
      Finset.card_pair (xTermCR_ne_xTermDR (C e))]
  simp [h4]

end TransportHelpers

section EmptyGraph

/-- The configuration assigning `CenterGraph.empty` to each of the five Petersen gadgets. -/
def petersenEmptyConfig : Fin 5 → CenterGraph.{0} := fun _ ↦ CenterGraph.empty

/-- Definitional equation for `petersenEmptyConfig`. -/
theorem petersenEmptyConfig_def (e : Fin 5) :
    petersenEmptyConfig e = CenterGraph.empty :=
  rfl

/-- `Fintype` instance on the vertex type of `petersenEmptyConfig e`. -/
instance instFintypePetersenEmptyVertex (e : Fin 5) :
    Fintype (petersenEmptyConfig e).Vertex :=
  inferInstanceAs (Fintype PEmpty.{1})

/-- `DecidableEq` instance on the vertex type of `petersenEmptyConfig e`. -/
instance instDecidableEqPetersenEmptyVertex (e : Fin 5) :
    DecidableEq (petersenEmptyConfig e).Vertex :=
  inferInstanceAs (DecidableEq PEmpty.{1})

/-- `DecidableRel` instance for `(xGraph (petersenEmptyConfig e)).Adj`. -/
instance instDecidableRelXGraphPetersenEmptyAdj (e : Fin 5) :
    DecidableRel (xGraph (petersenEmptyConfig e)).Adj :=
  instDecidableRelXGraphEmptyAdj

/-- The `200`-vertex, `310`-edge bipartite hypotraceable graph `G_0` obtained by choosing all
five center graphs to be `CenterGraph.empty`. -/
def petersenEmptyGraph :
    SimpleGraph (Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) :=
  petersenUnionGraph petersenEmptyConfig

/-- Definitional equation for `petersenEmptyGraph`. -/
theorem petersenEmptyGraph_def :
    petersenEmptyGraph = petersenUnionGraph petersenEmptyConfig :=
  rfl

/-- `DecidableRel` instance for `petersenEmptyGraph.Adj`. -/
instance instDecidableRelPetersenEmptyGraphAdj :
    DecidableRel petersenEmptyGraph.Adj :=
  instDecidableRelPetersenUnionGraphAdj petersenEmptyConfig

/-- `petersenEmptyGraph` has `200` vertices. -/
theorem card_petersenEmpty_vertex :
    Fintype.card (Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) = 200 := by
  rw [card_petersenUnion_vertex]
  have hzero : ∀ e : Fin 5, Fintype.card (petersenEmptyConfig e).Vertex = 0 := fun _ ↦
    Fintype.card_eq_zero_iff.mpr ⟨PEmpty.elim⟩
  simp [hzero]

/-- `petersenEmptyGraph` has `310` edges. -/
theorem card_edgeFinset_petersenEmptyGraph :
    #petersenEmptyGraph.edgeFinset = 310 := by
  have hcard : #petersenEmptyGraph.edgeFinset =
      #(petersenUnionGraph petersenEmptyConfig).edgeFinset := by
    congr 1
  rw [hcard, card_edgeFinset_petersenUnionGraph petersenEmptyConfig]
  have h60 : ∀ e : Fin 5, #(xGraph (petersenEmptyConfig e)).edgeFinset = 60 := by
    intro e
    change #(xGraph CenterGraph.empty).edgeFinset = 60
    convert card_edgeFinset_xGraph_empty.{0}
  simp [h60]

/-- `petersenEmptyGraph` is bipartite. -/
theorem isBipartite_petersenEmptyGraph : petersenEmptyGraph.IsBipartite :=
  petersenEmptyGraph_def ▸ isBipartite_petersenUnionGraph (fun _ ↦ isAdmissible_empty)

/-- `petersenEmptyGraph` is hypotraceable. -/
theorem isHypotraceable_petersenEmptyGraph : IsHypotraceable petersenEmptyGraph :=
  petersenEmptyGraph_def ▸ isHypotraceable_petersenUnionGraph (fun _ ↦ isAdmissible_empty)

/-- Exact degree characterization in `petersenEmptyGraph`: every terminal has degree `4`, and
every non-terminal vertex has degree `3`. -/
theorem degree_petersenEmptyGraph
    (x : Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) :
    petersenEmptyGraph.degree x =
      if x.2 = xTermCL ∨ x.2 = xTermDL ∨ x.2 = xTermCR ∨ x.2 = xTermDR then 4 else 3 := by
  have hdeg : petersenEmptyGraph.degree x =
      (petersenUnionGraph petersenEmptyConfig).degree x := by
    congr 1
  rw [hdeg, degree_petersenUnionGraph petersenEmptyConfig x]
  have hx : (xGraph (petersenEmptyConfig x.1)).degree x.2 = 3 := by
    rcases x with ⟨e, v⟩
    cases v with
    | left u => exact degree_xGraph_left _ u
    | center u => exact PEmpty.elim u
    | right u => exact degree_xGraph_right _ u
  change (xGraph (petersenEmptyConfig x.1)).degree x.2 + _ = _
  rw [hx]
  split_ifs <;> rfl

/-- In `petersenEmptyGraph`, a vertex has degree `4` if and only if it is one of the `20`
terminals. -/
theorem degree_petersenEmptyGraph_eq_four_iff
    (x : Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) :
    petersenEmptyGraph.degree x = 4 ↔
      x.2 = xTermCL ∨ x.2 = xTermDL ∨ x.2 = xTermCR ∨ x.2 = xTermDR := by
  rw [degree_petersenEmptyGraph]
  split_ifs with h <;> simp [h]

/-- `petersenEmptyGraph` has exactly `20` vertices of degree `4`. -/
theorem card_filter_degree_four_petersenEmptyGraph :
    (Finset.univ.filter (fun v ↦ petersenEmptyGraph.degree v = 4)).card = 20 := by
  have hfilt : Finset.univ.filter (fun v ↦ petersenEmptyGraph.degree v = 4) =
      Finset.univ.filter (fun v : Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex ↦
        v.2 = xTermCL ∨ v.2 = xTermDL ∨ v.2 = xTermCR ∨ v.2 = xTermDR) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_petersenEmptyGraph_eq_four_iff]
  rw [hfilt, card_filter_sigma_terminals petersenEmptyConfig]

/-- `petersenEmptyGraph` has exactly `180` vertices of degree `3`. -/
theorem card_filter_degree_three_petersenEmptyGraph :
    (Finset.univ.filter (fun v ↦ petersenEmptyGraph.degree v = 3)).card = 180 := by
  have hcomp : Finset.univ.filter (fun v ↦ petersenEmptyGraph.degree v = 3) =
      (Finset.univ.filter (fun v ↦ petersenEmptyGraph.degree v = 4))ᶜ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    have hdeg := degree_petersenEmptyGraph v
    split_ifs at hdeg <;> omega
  rw [hcomp, Finset.card_compl, card_petersenEmpty_vertex,
    card_filter_degree_four_petersenEmptyGraph]

/-- Affirmative resolution of Grötschel's 1978 question: there exists a bipartite hypotraceable
graph (witnessed on `Fin 200`). -/
theorem exists_isBipartite_isHypotraceable :
    ∃ G : SimpleGraph (Fin 200), G.IsBipartite ∧ IsHypotraceable G := by
  let e : (Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) ≃ Fin 200 :=
    Fintype.equivFinOfCardEq card_petersenEmpty_vertex
  let G : SimpleGraph (Fin 200) := petersenEmptyGraph.comap e.symm
  let iso : petersenEmptyGraph ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G] }
  exact ⟨G, isBipartite_of_iso iso isBipartite_petersenEmptyGraph,
    (Equiv.isHypotraceable_iff iso).mp isHypotraceable_petersenEmptyGraph⟩

end EmptyGraph

section LadderFamily

/-- The five-center configuration placing `centerGraphLadder r S hr` in fiber `0` and
`CenterGraph.empty` in fibers `1, 2, 3, 4`. -/
def petersenLadderConfig (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) (e : Fin 5) :
    CenterGraph.{0} :=
  match e.1 with
  | 0 => centerGraphLadder r S hr
  | _ + 1 => CenterGraph.empty

/-- At fiber `0`, `petersenLadderConfig` evaluates to `centerGraphLadder r S hr`. -/
theorem petersenLadderConfig_zero (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    petersenLadderConfig r S hr 0 = centerGraphLadder r S hr :=
  rfl

/-- At nonzero fibers `⟨k + 1, hk⟩`, `petersenLadderConfig` evaluates to `CenterGraph.empty`. -/
theorem petersenLadderConfig_succ (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r)
    (k : ℕ) (hk : k + 1 < 5) :
    petersenLadderConfig r S hr ⟨k + 1, hk⟩ = CenterGraph.empty :=
  rfl

/-- At any nonzero fiber `e ≠ 0`, `petersenLadderConfig` evaluates to `CenterGraph.empty`. -/
theorem petersenLadderConfig_of_ne_zero (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r)
    {e : Fin 5} (he : e ≠ 0) :
    petersenLadderConfig r S hr e = CenterGraph.empty := by
  rcases e with ⟨_ | k, hk⟩
  · exact False.elim (he rfl)
  · rfl

/-- The vertex type of `petersenLadderConfig r S hr 0` is `Fin r × Bool`. -/
theorem petersenLadderConfig_vertex_zero (r : ℕ) (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) : (petersenLadderConfig r S hr 0).Vertex = (Fin r × Bool) :=
  rfl

/-- The vertex type of `petersenLadderConfig r S hr ⟨k + 1, hk⟩` is `PEmpty`. -/
theorem petersenLadderConfig_vertex_succ (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r)
    (k : ℕ) (hk : k + 1 < 5) :
    (petersenLadderConfig r S hr ⟨k + 1, hk⟩).Vertex = PEmpty.{1} :=
  rfl

/-- The vertex type of `petersenLadderConfig r S hr e` is independent of the graph `S`. -/
theorem petersenLadderConfig_vertex_eq (r : ℕ) (S₁ S₂ : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) (e : Fin 5) :
    (petersenLadderConfig r S₁ hr e).Vertex = (petersenLadderConfig r S₂ hr e).Vertex := by
  rcases e with ⟨_ | k, hk⟩ <;> rfl

/-- `Fintype` instance on `(petersenLadderConfig r S hr e).Vertex`. -/
instance instFintypePetersenLadderVertex (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r)
    (e : Fin 5) : Fintype (petersenLadderConfig r S hr e).Vertex :=
  match e with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin r × Bool))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype PEmpty.{1})

/-- `DecidableEq` instance on `(petersenLadderConfig r S hr e).Vertex`. -/
instance instDecidableEqPetersenLadderVertex (r : ℕ) (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) (e : Fin 5) : DecidableEq (petersenLadderConfig r S hr e).Vertex :=
  match e with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin r × Bool))
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq PEmpty.{1})

/-- `DecidableRel` instance for `(xGraph (petersenLadderConfig r S hr e)).Adj`. -/
instance instDecidableRelXGraphPetersenLadderAdj (r : ℕ) (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) [DecidableRel S.Adj] (e : Fin 5) :
    DecidableRel (xGraph (petersenLadderConfig r S hr e)).Adj :=
  match e with
  | ⟨0, _⟩ =>
    instDecidableRelXGraphNonemptyAdj S ↑(ladderPartX r) ↑(ladderPartY r)
      (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr)
  | ⟨_ + 1, _⟩ => instDecidableRelXGraphEmptyAdj

/-- The `(200 + 2 * r)`-vertex graph `G_S` obtained by placing `X(S)` in one fiber of the Petersen
construction and `X(∅)` in the remaining four fibers. -/
def petersenLadderGraph (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    SimpleGraph (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) :=
  petersenUnionGraph (petersenLadderConfig r S hr)

/-- Definitional equation for `petersenLadderGraph`. -/
theorem petersenLadderGraph_def (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    petersenLadderGraph r S hr = petersenUnionGraph (petersenLadderConfig r S hr) :=
  rfl

/-- `DecidableRel` instance for `(petersenLadderGraph r S hr).Adj`. -/
instance instDecidableRelPetersenLadderGraphAdj (r : ℕ) (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) [DecidableRel S.Adj] :
    DecidableRel (petersenLadderGraph r S hr).Adj :=
  instDecidableRelPetersenUnionGraphAdj (petersenLadderConfig r S hr)

/-- `petersenLadderGraph r S hr` has `200 + 2 * r` vertices. -/
theorem card_petersenLadder_vertex (r : ℕ) (S : SimpleGraph (Fin r × Bool)) (hr : 1 ≤ r) :
    Fintype.card (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) = 200 + 2 * r := by
  rw [card_petersenUnion_vertex, Fin.sum_univ_five]
  have h0 : Fintype.card (petersenLadderConfig r S hr 0).Vertex = 2 * r := by
    change Fintype.card (Fin r × Bool) = 2 * r
    simp [mul_comm]
  have h1 : Fintype.card (petersenLadderConfig r S hr 1).Vertex = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨PEmpty.elim⟩
  have h2 : Fintype.card (petersenLadderConfig r S hr 2).Vertex = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨PEmpty.elim⟩
  have h3 : Fintype.card (petersenLadderConfig r S hr 3).Vertex = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨PEmpty.elim⟩
  have h4 : Fintype.card (petersenLadderConfig r S hr 4).Vertex = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨PEmpty.elim⟩
  rw [h0, h1, h2, h3, h4]
  omega

/-- `petersenLadderGraph r S hr` has `312 + #S.edgeFinset` edges. -/
theorem card_edgeFinset_petersenLadderGraph (r : ℕ) (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) [DecidableRel S.Adj] :
    #(petersenLadderGraph r S hr).edgeFinset = 312 + #S.edgeFinset := by
  have hcard : #(petersenLadderGraph r S hr).edgeFinset =
      #(petersenUnionGraph (petersenLadderConfig r S hr)).edgeFinset := by
    congr 1
  rw [hcard, card_edgeFinset_petersenUnionGraph (petersenLadderConfig r S hr), Fin.sum_univ_five]
  have h0 : #(xGraph (petersenLadderConfig r S hr 0)).edgeFinset = 62 + #S.edgeFinset := by
    have heq : #(xGraph (petersenLadderConfig r S hr 0)).edgeFinset =
        #(xGraph (.nonempty S ↑(ladderPartX r) ↑(ladderPartY r)
          (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr))).edgeFinset := by
      congr 1
    rw [heq, card_edgeFinset_xGraph_nonempty]
  have hempty : ∀ e : Fin 5, e ≠ 0 →
      #(xGraph (petersenLadderConfig r S hr e)).edgeFinset = 60 := by
    intro e he
    rcases e with ⟨_ | k, hk⟩
    · exact False.elim (he rfl)
    · change #(xGraph CenterGraph.empty).edgeFinset = 60
      convert card_edgeFinset_xGraph_empty.{0}
  rw [h0, hempty 1 (by decide), hempty 2 (by decide), hempty 3 (by decide),
    hempty 4 (by decide)]
  omega

private lemma isAdmissible_petersenLadderConfig {r : ℕ} {S : SimpleGraph (Fin r × Bool)}
    (hr : 1 ≤ r) (hLS : ladderGraph r ≤ S)
    (hSK : S ≤ completeBipartiteFinBool r) (e : Fin 5) :
    (petersenLadderConfig r S hr e).IsAdmissible := by
  rcases e with ⟨_ | k, hk⟩
  · exact isAdmissible_centerGraphLadder hr hLS hSK
  · exact isAdmissible_empty

/-- `petersenLadderGraph r S hr` is bipartite whenever `L_r ≤ S ≤ K_{r,r}`. -/
theorem isBipartite_petersenLadderGraph {r : ℕ} {S : SimpleGraph (Fin r × Bool)} (hr : 1 ≤ r)
    (hLS : ladderGraph r ≤ S) (hSK : S ≤ completeBipartiteFinBool r) :
    (petersenLadderGraph r S hr).IsBipartite :=
  petersenLadderGraph_def r S hr ▸
    isBipartite_petersenUnionGraph (isAdmissible_petersenLadderConfig hr hLS hSK)

/-- `petersenLadderGraph r S hr` is hypotraceable whenever `L_r ≤ S ≤ K_{r,r}`. -/
theorem isHypotraceable_petersenLadderGraph {r : ℕ} {S : SimpleGraph (Fin r × Bool)}
    (hr : 1 ≤ r) (hLS : ladderGraph r ≤ S) (hSK : S ≤ completeBipartiteFinBool r) :
    IsHypotraceable (petersenLadderGraph r S hr) :=
  petersenLadderGraph_def r S hr ▸
    isHypotraceable_petersenUnionGraph (isAdmissible_petersenLadderConfig hr hLS hSK)

private lemma pair_false_ne_ladderYL {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (i, false) ≠ ladderYL hr := fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)

private lemma pair_false_ne_ladderYR {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (i, false) ≠ ladderYR hr := fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)

private lemma pair_true_ne_ladderXL {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (i, true) ≠ ladderXL hr := fun h ↦ Bool.false_ne_true (congrArg Prod.snd h).symm

private lemma pair_true_ne_ladderXR {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (i, true) ≠ ladderXR hr := fun h ↦ Bool.false_ne_true (congrArg Prod.snd h).symm

private lemma degree_xGraph_ladder_center {r : ℕ} (hr : 1 ≤ r) (w : Fin r × Bool) :
    (xGraph (.nonempty (ladderGraph r) ↑(ladderPartX r) ↑(ladderPartY r)
      (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr))).degree (.center w) = 3 := by
  rw [degree_xGraph_center]
  rcases w with ⟨i, b⟩
  by_cases hr1 : r = 1
  · subst hr1
    fin_cases i
    have hdeg := degree_ladderGraph_zero hr b
    simp only [↓reduceIte] at hdeg
    cases b
    · have hdeg' : (ladderGraph 1).degree (0, false) = 1 := hdeg
      have hxL : (0, false) = ladderXL hr := rfl
      have hxR : (0, false) = ladderXR hr := rfl
      have hyL : (0, false) ≠ ladderYL hr := pair_false_ne_ladderYL hr 0
      have hyR : (0, false) ≠ ladderYR hr := pair_false_ne_ladderYR hr 0
      simp [hdeg', ← hxL, ← hxR, hyL, hyR]
    · have hdeg' : (ladderGraph 1).degree (0, true) = 1 := hdeg
      have hxL : (0, true) ≠ ladderXL hr := pair_true_ne_ladderXL hr 0
      have hxR : (0, true) ≠ ladderXR hr := pair_true_ne_ladderXR hr 0
      have hyL : (0, true) = ladderYL hr := rfl
      have hyR : (0, true) = ladderYR hr := rfl
      simp [hdeg', hxL, hxR, ← hyL, ← hyR]
  · have hr2 : 2 ≤ r := by omega
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, hr⟩ := Fin.ext hi0
      subst hi_eq
      have hdeg := degree_ladderGraph_zero hr b
      simp only [hr1, ↓reduceIte] at hdeg
      cases b
      · have hxL : (⟨0, hr⟩, false) = ladderXL hr := rfl
        have hxR : (⟨0, hr⟩, false) ≠ ladderXR hr := by
          rw [hxL]
          exact ladderXL_ne_ladderXR hr2
        have hyL : (⟨0, hr⟩, false) ≠ ladderYL hr := pair_false_ne_ladderYL hr ⟨0, hr⟩
        have hyR : (⟨0, hr⟩, false) ≠ ladderYR hr := pair_false_ne_ladderYR hr ⟨0, hr⟩
        simp [hdeg, ← hxL, hxR, hyL, hyR]
      · have hxL : (⟨0, hr⟩, true) ≠ ladderXL hr := pair_true_ne_ladderXL hr ⟨0, hr⟩
        have hxR : (⟨0, hr⟩, true) ≠ ladderXR hr := pair_true_ne_ladderXR hr ⟨0, hr⟩
        have hyL : (⟨0, hr⟩, true) = ladderYL hr := rfl
        have hyR : (⟨0, hr⟩, true) ≠ ladderYR hr := by
          rw [hyL]
          exact ladderYL_ne_ladderYR hr2
        simp [hdeg, hxL, hxR, ← hyL, hyR]
    · by_cases hir : i.1 = r - 1
      · have hi_eq : i = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := Fin.ext hir
        subst hi_eq
        have hdeg := degree_ladderGraph_last hr b
        simp only [hr1, ↓reduceIte] at hdeg
        cases b
        · have hxR : (⟨r - 1, Nat.sub_lt hr one_pos⟩, false) = ladderXR hr := rfl
          have hxL : (⟨r - 1, Nat.sub_lt hr one_pos⟩, false) ≠ ladderXL hr := by
            rw [hxR]
            exact (ladderXL_ne_ladderXR hr2).symm
          have hyL : (⟨r - 1, Nat.sub_lt hr one_pos⟩, false) ≠ ladderYL hr :=
            pair_false_ne_ladderYL hr _
          have hyR : (⟨r - 1, Nat.sub_lt hr one_pos⟩, false) ≠ ladderYR hr :=
            pair_false_ne_ladderYR hr _
          simp [hdeg, hxL, ← hxR, hyL, hyR]
        · have hxL : (⟨r - 1, Nat.sub_lt hr one_pos⟩, true) ≠ ladderXL hr :=
            pair_true_ne_ladderXL hr _
          have hxR : (⟨r - 1, Nat.sub_lt hr one_pos⟩, true) ≠ ladderXR hr :=
            pair_true_ne_ladderXR hr _
          have hyR : (⟨r - 1, Nat.sub_lt hr one_pos⟩, true) = ladderYR hr := rfl
          have hyL : (⟨r - 1, Nat.sub_lt hr one_pos⟩, true) ≠ ladderYL hr := by
            rw [hyR]
            exact (ladderYL_ne_ladderYR hr2).symm
          simp [hdeg, hxL, hxR, hyL, ← hyR]
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hi_lt : i.1 + 1 < r := by have := i.isLt; omega
        have hdeg := degree_ladderGraph_interior hi_pos hi_lt b
        have hxL : (i, b) ≠ ladderXL hr := by
          intro h
          have hv := congrArg (fun p : Fin r × Bool ↦ p.1.1) h
          change i.1 = 0 at hv
          omega
        have hxR : (i, b) ≠ ladderXR hr := by
          intro h
          have hv := congrArg (fun p : Fin r × Bool ↦ p.1.1) h
          change i.1 = r - 1 at hv
          omega
        have hyL : (i, b) ≠ ladderYL hr := by
          intro h
          have hv := congrArg (fun p : Fin r × Bool ↦ p.1.1) h
          change i.1 = 0 at hv
          omega
        have hyR : (i, b) ≠ ladderYR hr := by
          intro h
          have hv := congrArg (fun p : Fin r × Bool ↦ p.1.1) h
          change i.1 = r - 1 at hv
          omega
        simp [hdeg, hxL, hxR, hyL, hyR]

/-- Exact degree formula for `petersenLadderGraph r (ladderGraph r) hr`: terminals have degree `4`
and all other vertices have degree `3`. -/
theorem degree_petersenLadderGraph_ladder {r : ℕ} (hr : 1 ≤ r)
    (x : Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex) :
    (petersenLadderGraph r (ladderGraph r) hr).degree x =
      if x.2 = xTermCL ∨ x.2 = xTermDL ∨ x.2 = xTermCR ∨ x.2 = xTermDR then 4 else 3 := by
  have hdeg : (petersenLadderGraph r (ladderGraph r) hr).degree x =
      (petersenUnionGraph (petersenLadderConfig r (ladderGraph r) hr)).degree x := by
    congr 1
  rw [hdeg, degree_petersenUnionGraph (petersenLadderConfig r (ladderGraph r) hr) x]
  have hx : (xGraph (petersenLadderConfig r (ladderGraph r) hr x.1)).degree x.2 = 3 := by
    rcases x with ⟨⟨_ | k, hk⟩, v⟩
    · cases v with
      | left u => exact degree_xGraph_left _ u
      | center w =>
        dsimp only
        have hsub :
            (xGraph (petersenLadderConfig r (ladderGraph r) hr ⟨0, hk⟩)).degree (.center w) =
            (xGraph (.nonempty (ladderGraph r) ↑(ladderPartX r) ↑(ladderPartY r)
              (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr))).degree
                (.center (w : Fin r × Bool)) := by
          congr 1
        rw [hsub]
        exact degree_xGraph_ladder_center hr w
      | right u => exact degree_xGraph_right _ u
    · cases v with
      | left u => exact degree_xGraph_left _ u
      | center w => exact PEmpty.elim w
      | right u => exact degree_xGraph_right _ u
  change (xGraph (petersenLadderConfig r (ladderGraph r) hr x.1)).degree x.2 + _ = _
  rw [hx]
  split_ifs <;> rfl

/-- In `petersenLadderGraph r (ladderGraph r) hr`, every vertex of degree other than `4` has
degree `3`. -/
theorem degree_petersenLadderGraph_of_ne_four {r : ℕ} (hr : 1 ≤ r)
    (x : Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex)
    (h4 : (petersenLadderGraph r (ladderGraph r) hr).degree x ≠ 4) :
    (petersenLadderGraph r (ladderGraph r) hr).degree x = 3 := by
  have hdeg := degree_petersenLadderGraph_ladder hr x
  split_ifs at hdeg with h
  · exact False.elim (h4 hdeg)
  · exact hdeg

/-- `petersenLadderGraph r (ladderGraph r) hr` has exactly `20` vertices of degree `4`. -/
theorem card_filter_degree_four_petersenLadderGraph {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter (fun v ↦
      (petersenLadderGraph r (ladderGraph r) hr).degree v = 4)).card = 20 := by
  have hfilt :
      Finset.univ.filter (fun v ↦ (petersenLadderGraph r (ladderGraph r) hr).degree v = 4) =
      Finset.univ.filter (fun v :
        Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex ↦
        v.2 = xTermCL ∨ v.2 = xTermDL ∨ v.2 = xTermCR ∨ v.2 = xTermDR) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [degree_petersenLadderGraph_ladder hr v]
    split_ifs with h <;> simp [h]
  rw [hfilt, card_filter_sigma_terminals (petersenLadderConfig r (ladderGraph r) hr)]

end LadderFamily

section TheoremTwoPartI

/-- Theorem 2(i), degree-regularity part: for every even `n ≥ 200`, there exists a bipartite
hypotraceable graph on `Fin n` with exactly `20` vertices of degree `4` and all remaining vertices
of degree `3`. -/
theorem exists_bipartite_hypotraceable_degFour_degThree {n : ℕ} (hn : Even n)
    (hn200 : 200 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ IsHypotraceable G ∧
      ∀ [DecidableRel G.Adj],
        (Finset.univ.filter (fun v ↦ G.degree v = 4)).card = 20 ∧
        ∀ v : Fin n, G.degree v = 4 ∨ G.degree v = 3 := by
  classical
  by_cases hn200eq : n = 200
  · subst hn200eq
    let e : (Σ e : Fin 5, XVertex (petersenEmptyConfig e).Vertex) ≃ Fin 200 :=
      Fintype.equivFinOfCardEq card_petersenEmpty_vertex
    let G : SimpleGraph (Fin 200) := petersenEmptyGraph.comap e.symm
    let iso : petersenEmptyGraph ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by simp [G] }
    refine ⟨G, isBipartite_of_iso iso isBipartite_petersenEmptyGraph,
      (Equiv.isHypotraceable_iff iso).mp isHypotraceable_petersenEmptyGraph,
      fun [DecidableRel G.Adj] ↦ ⟨?_, fun v ↦ ?_⟩⟩
    · rw [card_filter_degree_eq_of_iso iso 4]
      exact card_filter_degree_four_petersenEmptyGraph
    · have hdeg_eq : G.degree v = petersenEmptyGraph.degree (e.symm v) := by
        have h := iso.degree_eq (e.symm v)
        have hv : iso (e.symm v) = v := e.apply_symm_apply v
        rw [hv] at h
        exact h
      rw [hdeg_eq]
      have hdeg := degree_petersenEmptyGraph (e.symm v)
      split_ifs at hdeg <;> simp [hdeg]
  · obtain ⟨k, rfl⟩ := hn
    let r : ℕ := k - 100
    have hr : 1 ≤ r := by omega
    have hcard : Fintype.card
        (Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex) = k + k := by
      rw [card_petersenLadder_vertex]
      omega
    let e : (Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex) ≃
        Fin (k + k) :=
      Fintype.equivFinOfCardEq hcard
    let G : SimpleGraph (Fin (k + k)) :=
      (petersenLadderGraph r (ladderGraph r) hr).comap e.symm
    let iso : petersenLadderGraph r (ladderGraph r) hr ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by simp [G] }
    have hLS : ladderGraph r ≤ ladderGraph r := le_rfl
    have hSK := ladderGraph_le_completeBipartiteFinBool r
    refine ⟨G, isBipartite_of_iso iso (isBipartite_petersenLadderGraph hr hLS hSK),
      (Equiv.isHypotraceable_iff iso).mp (isHypotraceable_petersenLadderGraph hr hLS hSK),
      fun [DecidableRel G.Adj] ↦ ⟨?_, fun v ↦ ?_⟩⟩
    · rw [card_filter_degree_eq_of_iso iso 4]
      exact card_filter_degree_four_petersenLadderGraph hr
    · have hdeg_eq : G.degree v =
          (petersenLadderGraph r (ladderGraph r) hr).degree (e.symm v) := by
        have h := iso.degree_eq (e.symm v)
        have hv : iso (e.symm v) = v := e.apply_symm_apply v
        rw [hv] at h
        exact h
      rw [hdeg_eq]
      by_cases h4 : (petersenLadderGraph r (ladderGraph r) hr).degree (e.symm v) = 4
      · exact Or.inl h4
      · exact Or.inr (degree_petersenLadderGraph_of_ne_four hr (e.symm v) h4)

/-- Theorem 2(i), edge-spectrum part: for every even `n ≥ 202` and every `m` with
`3 * n / 2 + 10 ≤ m ≤ (n - 200) ^ 2 / 4 + 312`, there exists a bipartite hypotraceable graph on
`Fin n` with exactly `m` edges. -/
theorem exists_bipartite_hypotraceable_card_edgeFinset {n m : ℕ} (hn : Even n) (hn202 : 202 ≤ n)
    (hm_lo : 3 * n / 2 + 10 ≤ m) (hm_hi : m ≤ (n - 200) ^ 2 / 4 + 312) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ IsHypotraceable G ∧
      ∀ [DecidableRel G.Adj], #G.edgeFinset = m := by
  classical
  obtain ⟨k, rfl⟩ := hn
  let r : ℕ := k - 100
  have hr : 1 ≤ r := by omega
  have hlo : 312 + (3 * r - 2) ≤ m := by omega
  have hhi : m ≤ 312 + r ^ 2 := by
    have hsq : (k + k - 200) ^ 2 / 4 = r ^ 2 := by
      have hk : k + k - 200 = 2 * r := by omega
      rw [hk]
      have hmul : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    omega
  let t : ℕ := m - (312 + (3 * r - 2))
  have ht : t ≤ (nonLadderBipartiteEdges r).card := by
    rw [card_nonLadderBipartiteEdges hr]
    omega
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq ht
  let S := ladderAddEdges r E'
  have hLS : ladderGraph r ≤ S := ladderGraph_le_ladderAddEdges r E'
  have hSK : S ≤ completeBipartiteFinBool r := ladderAddEdges_le_completeBipartiteFinBool hE'sub
  have hcard : Fintype.card
      (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) = k + k := by
    rw [card_petersenLadder_vertex]
    omega
  let e : (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) ≃ Fin (k + k) :=
    Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin (k + k)) := (petersenLadderGraph r S hr).comap e.symm
  let iso : petersenLadderGraph r S hr ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [G] }
  refine ⟨G, isBipartite_of_iso iso (isBipartite_petersenLadderGraph hr hLS hSK),
    (Equiv.isHypotraceable_iff iso).mp (isHypotraceable_petersenLadderGraph hr hLS hSK),
    fun [DecidableRel G.Adj] ↦ ?_⟩
  rw [← iso.card_edgeFinset_eq, card_edgeFinset_petersenLadderGraph,
    card_edgeFinset_ladderAddEdges hr hE'sub, hE'card]
  omega

end TheoremTwoPartI

section TheoremTwoPartII

/-- The maximum number of edges among bipartite hypotraceable graphs on `Fin n`. -/
noncomputable def maxBipartiteHypotraceableEdges (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
    G.IsBipartite ∧ IsHypotraceable G ∧ Nat.card G.edgeSet = m}

/-- Definitional equation for `maxBipartiteHypotraceableEdges`. -/
theorem maxBipartiteHypotraceableEdges_def (n : ℕ) :
    maxBipartiteHypotraceableEdges n =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
        G.IsBipartite ∧ IsHypotraceable G ∧ Nat.card G.edgeSet = m} :=
  rfl

/-- The set of edge counts of bipartite hypotraceable graphs on `Fin n` is bounded above. -/
theorem bddAbove_bipartiteHypotraceableEdges (n : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ IsHypotraceable G ∧ Nat.card G.edgeSet = m} := by
  classical
  refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, _, _, rfl⟩
  exact Nat.card_le_card_of_injective (Subtype.val : G.edgeSet → Sym2 (Fin n))
    Subtype.coe_injective

/-- For even `n ≥ 200`, there exists at least one bipartite hypotraceable graph on `Fin n`, so the
set of edge counts in `maxBipartiteHypotraceableEdges n` is nonempty. -/
theorem nonempty_bipartiteHypotraceableEdges {n : ℕ} (hn : Even n) (hn200 : 200 ≤ n) :
    {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ IsHypotraceable G ∧ Nat.card G.edgeSet = m}.Nonempty := by
  obtain ⟨G, hbip, hhyp, _⟩ := exists_bipartite_hypotraceable_degFour_degThree hn hn200
  exact ⟨Nat.card G.edgeSet, G, hbip, hhyp, rfl⟩

/-- Every finite bipartite graph `G` satisfies `4 * #G.edgeFinset ≤ (Fintype.card V) ^ 2`. -/
theorem four_mul_card_edgeFinset_le_sq_of_isBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    4 * #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
  classical
  obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hG
  let A : Finset V := s.toFinset
  let B : Finset V := t.toFinset
  have hAB : G.IsBipartiteWith ↑A ↑B := by
    simpa [A, B] using hst
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hAB.disjoint
  have hsum_card : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ (A ∪ B)
  have hedge : #G.edgeFinset ≤ A.card * B.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hAB]
    calc ∑ v ∈ A, G.degree v
        ≤ ∑ _v ∈ A, B.card := Finset.sum_le_sum fun v hv ↦ isBipartiteWith_degree_le hAB hv
      _ = A.card * B.card := by simp [smul_eq_mul]
  have h4 : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  have hsq : (A.card + B.card) ^ 2 ≤ (Fintype.card V) ^ 2 :=
    Nat.pow_le_pow_left hsum_card 2
  omega

/-- Every finite bipartite graph `G` satisfies `4 * Nat.card G.edgeSet ≤ (Fintype.card V) ^ 2`. -/
theorem four_mul_card_edgeSet_le_sq_of_isBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsBipartite) :
    4 * Nat.card G.edgeSet ≤ (Fintype.card V) ^ 2 := by
  classical
  rw [card_edgeSet_eq_card_edgeFinset]
  exact four_mul_card_edgeFinset_le_sq_of_isBipartite G hG

private lemma four_mul_maxBipartiteHypotraceableEdges_le (n : ℕ) :
    4 * maxBipartiteHypotraceableEdges n ≤ n ^ 2 := by
  rw [maxBipartiteHypotraceableEdges_def]
  have hle : sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ IsHypotraceable G ∧ Nat.card G.edgeSet = m} ≤ n ^ 2 / 4 := by
    refine csSup_le' ?_
    rintro m ⟨G, hbip, _, rfl⟩
    have h4 := four_mul_card_edgeSet_le_sq_of_isBipartite G hbip
    rw [Fintype.card_fin] at h4
    omega
  omega

private lemma maxBipartiteHypotraceableEdges_ge_of_even {k : ℕ} (hk : 101 ≤ k) :
    312 + (k - 100) ^ 2 ≤ maxBipartiteHypotraceableEdges (2 * k) := by
  have hev : Even (2 * k) := ⟨k, two_mul k⟩
  have h202 : 202 ≤ 2 * k := by omega
  have hm_lo : 3 * (2 * k) / 2 + 10 ≤ (2 * k - 200) ^ 2 / 4 + 312 := by
    have hsub : 2 * k - 200 = 2 * (k - 100) := by omega
    rw [hsub]
    have hmul : (2 * (k - 100)) ^ 2 = 4 * (k - 100) ^ 2 := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hsq : 3 * (k - 100) ≤ (k - 100) ^ 2 + 2 := by
      rcases k - 100 with _ | _ | d
      · omega
      · decide
      · nlinarith
    omega
  obtain ⟨G, hbip, hhyp, hcard⟩ :=
    exists_bipartite_hypotraceable_card_edgeFinset hev h202 hm_lo le_rfl
  have hedge_eq : Nat.card G.edgeSet = (2 * k - 200) ^ 2 / 4 + 312 := by
    classical
    rw [card_edgeSet_eq_card_edgeFinset]
    exact hcard
  have hsub : (2 * k - 200) ^ 2 / 4 + 312 = 312 + (k - 100) ^ 2 := by
    have h1 : 2 * k - 200 = 2 * (k - 100) := by omega
    rw [h1]
    have hmul : (2 * (k - 100)) ^ 2 = 4 * (k - 100) ^ 2 := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    omega
  rw [← hsub, ← hedge_eq, maxBipartiteHypotraceableEdges_def]
  exact le_csSup (bddAbove_bipartiteHypotraceableEdges (2 * k)) ⟨G, hbip, hhyp, rfl⟩

/-- Theorem 2(ii), edge-asymptotic part:
`maxBipartiteHypotraceableEdges (2 * k) - (1 / 4) * (2 * k)^2` is `o((2 * k)^2)` as `k → ∞`. -/
theorem maxBipartiteHypotraceableEdges_isLittleO :
    (fun k : ℕ ↦
        (maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2)
      =o[Filter.atTop] (fun k : ℕ ↦ (2 * k : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (50 / c)
  rw [Filter.eventually_atTop]
  refine ⟨max 101 K, fun k hk ↦ ?_⟩
  have hk101 : 101 ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hup_nat := four_mul_maxBipartiteHypotraceableEdges_le (2 * k)
  have hup :
      (maxBipartiteHypotraceableEdges (2 * k) : ℝ) ≤ (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2 := by
    have hup_r :
        (4 : ℝ) * (maxBipartiteHypotraceableEdges (2 * k) : ℝ) ≤ (2 * k : ℝ) ^ 2 := by
      exact_mod_cast hup_nat
    linarith
  have hlo_nat := maxBipartiteHypotraceableEdges_ge_of_even hk101
  have hlo :
      (312 : ℝ) + ((k : ℝ) - 100) ^ 2 ≤ (maxBipartiteHypotraceableEdges (2 * k) : ℝ) := by
    have hr : ((k - 100 : ℕ) : ℝ) = (k : ℝ) - 100 := by
      rw [Nat.cast_sub (by omega : 100 ≤ k)]
      norm_num
    rw [← hr]
    exact_mod_cast hlo_nat
  have hdiff_nonpos :
      (maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2 ≤ 0 := by
    linarith
  have hdiff_ge :
      -200 * (k : ℝ) ≤
        (maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2 := by
    nlinarith
  have hnorm_le :
      ‖(maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2‖ ≤
        200 * (k : ℝ) := by
    rw [Real.norm_of_nonpos hdiff_nonpos]
    linarith
  have h50 : 50 / c < (k : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hkK)
  have hc_mul : 50 ≤ c * (k : ℝ) := by
    have := mul_lt_mul_of_pos_right h50 hc
    rw [div_mul_cancel₀ _ hc.ne'] at this
    linarith
  have hrhs : 200 * (k : ℝ) ≤ c * ‖(2 * k : ℝ) ^ 2‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := hk_pos.le
    calc 200 * (k : ℝ)
        = (4 * 50) * (k : ℝ) := by ring
      _ ≤ (4 * (c * (k : ℝ))) * (k : ℝ) := by
          gcongr
      _ = c * (2 * (k : ℝ)) ^ 2 := by ring
  exact hnorm_le.trans hrhs

/-- Theorem 2(ii), edge-density limit: `maxBipartiteHypotraceableEdges (2 * k) / (2 * k)^2`
converges to `1 / 4` as `k → ∞`. -/
theorem maxBipartiteHypotraceableEdges_tendsto :
    Filter.Tendsto
      (fun k : ℕ ↦ (maxBipartiteHypotraceableEdges (2 * k) : ℝ) / ((2 * k : ℝ) ^ 2))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have h_eq : ∀ᶠ k in Filter.atTop,
      (maxBipartiteHypotraceableEdges (2 * k) : ℝ) / ((2 * k : ℝ) ^ 2) =
        1 / 4 +
          ((maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2) /
            ((2 * k : ℝ) ^ 2) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    have hk0 : (2 * k : ℝ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      positivity
    field_simp
    ring
  have h0 : Filter.Tendsto (fun k : ℕ ↦
      ((maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2) /
        ((2 * k : ℝ) ^ 2)) Filter.atTop (nhds 0) :=
    maxBipartiteHypotraceableEdges_isLittleO.tendsto_div_nhds_zero
  have hadd : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) +
      ((maxBipartiteHypotraceableEdges (2 * k) : ℝ) - (1 / 4 : ℝ) * (2 * k : ℝ) ^ 2) /
        ((2 * k : ℝ) ^ 2)) Filter.atTop (nhds (1 / 4 + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at hadd
  exact hadd.congr' (Filter.EventuallyEq.symm h_eq)

/-- The subtype of bipartite hypotraceable graphs on `Fin n`. -/
def BipartiteHypotraceableGraph (n : ℕ) : Type :=
  {G : SimpleGraph (Fin n) // G.IsBipartite ∧ IsHypotraceable G}

/-- Graph isomorphism as a `Setoid` on `BipartiteHypotraceableGraph n`. -/
def bipartiteHypotraceableSetoid (n : ℕ) : Setoid (BipartiteHypotraceableGraph n) where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Equivalence characterization for `bipartiteHypotraceableSetoid`. -/
theorem bipartiteHypotraceableSetoid_def (n : ℕ) (G H : BipartiteHypotraceableGraph n) :
    (bipartiteHypotraceableSetoid n).r G H ↔ Nonempty (G.1 ≃g H.1) :=
  Iff.rfl

/-- The number `h(n)` of isomorphism classes of bipartite hypotraceable graphs on `Fin n`. -/
noncomputable def bipartiteHypotraceableIsoCount (n : ℕ) : ℕ :=
  Nat.card (Quotient (bipartiteHypotraceableSetoid n))

/-- Definitional equation for `bipartiteHypotraceableIsoCount`. -/
theorem bipartiteHypotraceableIsoCount_def (n : ℕ) :
    bipartiteHypotraceableIsoCount n = Nat.card (Quotient (bipartiteHypotraceableSetoid n)) :=
  rfl

private def petersenLadderVertexEquiv (r : ℕ) (S₁ S₂ : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) :
    (Σ e : Fin 5, XVertex (petersenLadderConfig r S₁ hr e).Vertex) ≃
      (Σ e : Fin 5, XVertex (petersenLadderConfig r S₂ hr e).Vertex) where
  toFun p := match p with
    | ⟨⟨0, hk⟩, x⟩ => ⟨⟨0, hk⟩, x⟩
    | ⟨⟨k + 1, hk⟩, x⟩ => ⟨⟨k + 1, hk⟩, x⟩
  invFun p := match p with
    | ⟨⟨0, hk⟩, x⟩ => ⟨⟨0, hk⟩, x⟩
    | ⟨⟨k + 1, hk⟩, x⟩ => ⟨⟨k + 1, hk⟩, x⟩
  left_inv := by rintro ⟨⟨_ | k, hk⟩, x⟩ <;> rfl
  right_inv := by rintro ⟨⟨_ | k, hk⟩, x⟩ <;> rfl

private lemma petersenLadderGraph_adj_zero_center {r : ℕ} (S : SimpleGraph (Fin r × Bool))
    (hr : 1 ≤ r) (u v : Fin r × Bool) :
    (petersenLadderGraph r S hr).Adj ⟨0, .center u⟩ ⟨0, .center v⟩ ↔ S.Adj u v := by
  rw [petersenLadderGraph_def, petersenUnionGraph_adj_same]
  change (xGraph (.nonempty S ↑(ladderPartX r) ↑(ladderPartY r)
    (ladderXL hr) (ladderXR hr) (ladderYL hr) (ladderYR hr))).Adj (.center u) (.center v) ↔
    S.Adj u v
  rw [xGraph_nonempty_adj_center_center]

/-- Theorem 2(ii), counting bound: for `1 ≤ r`, at least `2 ^ (r^2 - (3*r - 2))` labelled
bipartite hypotraceable graphs exist on `200 + 2 * r` vertices, so
`2 ^ (r^2 - (3*r - 2)) ≤ bipartiteHypotraceableIsoCount (200 + 2 * r) * (200 + 2 * r)!`. -/
theorem bipartiteHypotraceableIsoCount_ge_pow_factorial {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (r ^ 2 - (3 * r - 2)) ≤
      bipartiteHypotraceableIsoCount (200 + 2 * r) * Nat.factorial (200 + 2 * r) := by
  classical
  let V₀ := Σ e : Fin 5, XVertex (petersenLadderConfig r (ladderGraph r) hr e).Vertex
  have hcardV₀ : Fintype.card V₀ = 200 + 2 * r :=
    card_petersenLadder_vertex r (ladderGraph r) hr
  let e₀ : V₀ ≃ Fin (200 + 2 * r) := Fintype.equivFinOfCardEq hcardV₀
  let gFun : {E' : Finset (Sym2 (Fin r × Bool)) // E' ⊆ nonLadderBipartiteEdges r} →
      BipartiteHypotraceableGraph (200 + 2 * r) :=
    fun E' ↦
      let S := ladderAddEdges r E'.1
      have hLS : ladderGraph r ≤ S := ladderGraph_le_ladderAddEdges r E'.1
      have hSK : S ≤ completeBipartiteFinBool r := ladderAddEdges_le_completeBipartiteFinBool E'.2
      let eS :
          (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) ≃
            Fin (200 + 2 * r) :=
        (petersenLadderVertexEquiv r S (ladderGraph r) hr).trans e₀
      let G : SimpleGraph (Fin (200 + 2 * r)) := (petersenLadderGraph r S hr).comap eS.symm
      let iso : petersenLadderGraph r S hr ≃g G :=
        { toEquiv := eS
          map_rel_iff' := fun {u v} ↦ by simp [G] }
      ⟨G, isBipartite_of_iso iso (isBipartite_petersenLadderGraph hr hLS hSK),
        (Equiv.isHypotraceable_iff iso).mp (isHypotraceable_petersenLadderGraph hr hLS hSK)⟩
  have hgFun_inj : Function.Injective gFun := by
    intro E₁ E₂ hEq
    have hGeq : (gFun E₁).1 = (gFun E₂).1 := congrArg Subtype.val hEq
    have hSeq : ladderAddEdges r E₁.1 = ladderAddEdges r E₂.1 := by
      ext u v
      have hadj : (gFun E₁).1.Adj (e₀ ⟨0, .center u⟩) (e₀ ⟨0, .center v⟩) ↔
          (gFun E₂).1.Adj (e₀ ⟨0, .center u⟩) (e₀ ⟨0, .center v⟩) := by
        rw [hGeq]
      have h1 : (gFun E₁).1.Adj (e₀ ⟨0, .center u⟩) (e₀ ⟨0, .center v⟩) ↔
          (ladderAddEdges r E₁.1).Adj u v := by
        change (petersenLadderGraph r (ladderAddEdges r E₁.1) hr).Adj
          (((petersenLadderVertexEquiv r (ladderAddEdges r E₁.1) (ladderGraph r) hr).trans
            e₀).symm (e₀ ⟨0, .center u⟩))
          (((petersenLadderVertexEquiv r (ladderAddEdges r E₁.1) (ladderGraph r) hr).trans
            e₀).symm (e₀ ⟨0, .center v⟩)) ↔ (ladderAddEdges r E₁.1).Adj u v
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        exact petersenLadderGraph_adj_zero_center (ladderAddEdges r E₁.1) hr u v
      have h2 : (gFun E₂).1.Adj (e₀ ⟨0, .center u⟩) (e₀ ⟨0, .center v⟩) ↔
          (ladderAddEdges r E₂.1).Adj u v := by
        change (petersenLadderGraph r (ladderAddEdges r E₂.1) hr).Adj
          (((petersenLadderVertexEquiv r (ladderAddEdges r E₂.1) (ladderGraph r) hr).trans
            e₀).symm (e₀ ⟨0, .center u⟩))
          (((petersenLadderVertexEquiv r (ladderAddEdges r E₂.1) (ladderGraph r) hr).trans
            e₀).symm (e₀ ⟨0, .center v⟩)) ↔ (ladderAddEdges r E₂.1).Adj u v
        simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
        exact petersenLadderGraph_adj_zero_center (ladderAddEdges r E₂.1) hr u v
      exact (h1.symm.trans hadj).trans h2
    exact Subtype.ext (ladderAddEdges_injOn r E₁.2 E₂.2 hSeq)
  let Q := Quotient (bipartiteHypotraceableSetoid (200 + 2 * r))
  have hBFin : Finite (BipartiteHypotraceableGraph (200 + 2 * r)) :=
    Finite.of_injective (Subtype.val : BipartiteHypotraceableGraph (200 + 2 * r) →
      SimpleGraph (Fin (200 + 2 * r))) Subtype.coe_injective
  have hQ_fin : Finite Q := @Quotient.finite _ hBFin (bipartiteHypotraceableSetoid (200 + 2 * r))
  let φ : ∀ H : BipartiteHypotraceableGraph (200 + 2 * r),
      H.1 ≃g (Quotient.out (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H)).1 :=
    fun H ↦ Classical.choice ((bipartiteHypotraceableSetoid_def (200 + 2 * r) H _).mp
      (Quotient.exact (Quotient.out_eq
        (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H)).symm))
  let F : BipartiteHypotraceableGraph (200 + 2 * r) → Q × Equiv.Perm (Fin (200 + 2 * r)) :=
    fun H ↦ (Quotient.mk _ H, (φ H).toEquiv)
  have hF_inj : Function.Injective F := by
    intro H₁ H₂ hEq
    have hq : Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₁ =
        Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₂ :=
      congrArg Prod.fst hEq
    have hperm : (φ H₁).toEquiv = (φ H₂).toEquiv := congrArg Prod.snd hEq
    apply Subtype.ext
    ext u v
    have h1 : H₁.1.Adj u v ↔
        (Quotient.out (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₁)).1.Adj
          ((φ H₁).toEquiv u) ((φ H₁).toEquiv v) :=
      (φ H₁).map_rel_iff.symm
    have h2 : H₂.1.Adj u v ↔
        (Quotient.out (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₂)).1.Adj
          ((φ H₂).toEquiv u) ((φ H₂).toEquiv v) :=
      (φ H₂).map_rel_iff.symm
    have hp1 : (φ H₁).toEquiv u = (φ H₂).toEquiv u := Equiv.congr_fun hperm u
    have hp2 : (φ H₁).toEquiv v = (φ H₂).toEquiv v := Equiv.congr_fun hperm v
    have hR :
        (Quotient.out (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₁)).1 =
          (Quotient.out (Quotient.mk (bipartiteHypotraceableSetoid (200 + 2 * r)) H₂)).1 :=
      congrArg (fun q ↦ (Quotient.out q).1) hq
    rw [h1, h2, hp1, hp2, hR]
  have hcard_dom :
      Nat.card {E' : Finset (Sym2 (Fin r × Bool)) // E' ⊆ nonLadderBipartiteEdges r} =
        2 ^ (r ^ 2 - (3 * r - 2)) := by
    rw [Nat.card_eq_fintype_card]
    have hpow :
        Fintype.card {E' : Finset (Sym2 (Fin r × Bool)) // E' ⊆ nonLadderBipartiteEdges r} =
          (nonLadderBipartiteEdges r).powerset.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun E' ↦ ⟨E'.1, Finset.mem_powerset.mpr E'.2⟩
          invFun := fun E' ↦ ⟨E'.1, Finset.mem_powerset.mp E'.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hpow, Finset.card_powerset, card_nonLadderBipartiteEdges hr]
  have hcard_cod :
      Nat.card (Q × Equiv.Perm (Fin (200 + 2 * r))) =
        bipartiteHypotraceableIsoCount (200 + 2 * r) * Nat.factorial (200 + 2 * r) := by
    rw [Nat.card_prod, bipartiteHypotraceableIsoCount_def,
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (200 + 2 * r))),
      Fintype.card_perm, Fintype.card_fin]
  have hle := Nat.card_le_card_of_injective (F ∘ gFun) (hF_inj.comp hgFun_inj)
  rwa [hcard_dom, hcard_cod] at hle

private lemma factorial_le_pow_self (m : ℕ) : Nat.factorial m ≤ m ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.factorial_succ]
    calc (m + 1) * Nat.factorial m
        ≤ (m + 1) * m ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) * (m + 1) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) m)
      _ = (m + 1) ^ (m + 1) := by rw [pow_succ']

private lemma sq_le_two_pow_of_four_le : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 4, _ => by decide
  | n + 1, hn => by
    by_cases hn4 : n = 3
    · subst hn4
      decide
    · have hn' : 4 ≤ n := by omega
      have ih := sq_le_two_pow_of_four_le n hn'
      have hlin : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2
          = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left hlin _
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
        _ = 2 ^ (n + 1) := by ring

private lemma clog_two_sq_le (m : ℕ) (hm : 16 ≤ m) :
    (Nat.clog 2 m) ^ 2 ≤ 16 * m := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hpos one_pos)
  by_cases h4 : Nat.clog 2 m - 1 < 4
  · have hle : Nat.clog 2 m ≤ 4 := by omega
    calc (Nat.clog 2 m) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left hle 2
      _ ≤ 16 * m := by omega
  · have hge4 : 4 ≤ Nat.clog 2 m - 1 := by omega
    have hsq := sq_le_two_pow_of_four_le (Nat.clog 2 m - 1) hge4
    have h2 : (Nat.clog 2 m - 1) ^ 2 < m := lt_of_le_of_lt hsq hlt
    have hc : Nat.clog 2 m ≤ 2 * (Nat.clog 2 m - 1) := by omega
    calc (Nat.clog 2 m) ^ 2 ≤ (2 * (Nat.clog 2 m - 1)) ^ 2 := Nat.pow_le_pow_left hc 2
      _ = 4 * (Nat.clog 2 m - 1) ^ 2 := by ring
      _ ≤ 16 * m := by omega

/-- Theorem 2(ii), counting-asymptotic lower bound: there exists `f : ℕ → ℝ` with `f k → 0`
such that `2 ^ ((1 / 4 + f k) * (2 * k)^2) ≤ h(2 * k)` for all sufficiently large `k`. -/
theorem bipartiteHypotraceableIsoCount_asymptotic_lower :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ᶠ k in Filter.atTop,
        (2 : ℝ) ^ (((1 / 4 : ℝ) + f k) * (2 * k : ℝ) ^ 2) ≤
          (bipartiteHypotraceableIsoCount (2 * k) : ℝ) := by
  let f : ℕ → ℝ := fun k ↦
    if k < 101 then 0
    else
      (((k : ℝ) - 100) ^ 2 - (3 * ((k : ℝ) - 100) - 2) -
        (2 * (k : ℝ)) * (Nat.clog 2 (2 * k) : ℝ)) / ((2 * (k : ℝ)) ^ 2) - 1 / 4
  refine ⟨f, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((200 / ε) + (32 / ε ^ 2))
    refine ⟨max 101 K, fun k hk ↦ ?_⟩
    have hk101 : 101 ≤ k := le_trans (le_max_left _ _) hk
    have hkK : K ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnot : ¬ k < 101 := by omega
    simp only [f, hnot, ↓reduceIte, Real.dist_eq, sub_zero]
    have hval :
        (((k : ℝ) - 100) ^ 2 - (3 * ((k : ℝ) - 100) - 2) -
          (2 * (k : ℝ)) * (Nat.clog 2 (2 * k) : ℝ)) / ((2 * (k : ℝ)) ^ 2) - 1 / 4 =
        ((-203 * (k : ℝ) + 10302 - 2 * (k : ℝ) * (Nat.clog 2 (2 * k) : ℝ)) /
          (4 * (k : ℝ) ^ 2)) := by
      field_simp
      ring
    rw [hval]
    have hnum_neg :
        -203 * (k : ℝ) + 10302 - 2 * (k : ℝ) * (Nat.clog 2 (2 * k) : ℝ) ≤ 0 := by
      have hclog_nonneg : (0 : ℝ) ≤ (Nat.clog 2 (2 * k) : ℝ) := Nat.cast_nonneg _
      have hk101_r : (101 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk101
      nlinarith
    have hdiv_nonpos :
        (-203 * (k : ℝ) + 10302 - 2 * (k : ℝ) * (Nat.clog 2 (2 * k) : ℝ)) /
          (4 * (k : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_neg (by positivity)
    rw [abs_of_nonpos hdiv_nonpos]
    have hclog_sq := clog_two_sq_le (2 * k) (by omega)
    have hclog_sq_r : (Nat.clog 2 (2 * k) : ℝ) ^ 2 ≤ 32 * (k : ℝ) := by
      have : (Nat.clog 2 (2 * k)) ^ 2 ≤ 16 * (2 * k) := hclog_sq
      have hcast : ((Nat.clog 2 (2 * k) : ℕ) : ℝ) ^ 2 ≤ ((16 * (2 * k) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast
      linarith
    have hK_r : (200 / ε) + (32 / ε ^ 2) < (k : ℝ) :=
      lt_of_lt_of_le hK (Nat.cast_le.mpr hkK)
    have hk_gt_1 : 200 / ε < (k : ℝ) := by
      have : 0 < 32 / ε ^ 2 := by positivity
      linarith
    have hk_gt_2 : 32 / ε ^ 2 < (k : ℝ) := by
      have : 0 < 200 / ε := by positivity
      linarith
    have hterm1 : 203 / (4 * (k : ℝ)) < ε / 2 := by
      have hk_mul : 200 < ε * (k : ℝ) := by
        have := mul_lt_mul_of_pos_left hk_gt_1 hε
        rw [mul_div_cancel₀ _ hε.ne'] at this
        exact this
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hterm2 : (Nat.clog 2 (2 * k) : ℝ) / (2 * (k : ℝ)) < ε / 2 := by
      have hsq : ((Nat.clog 2 (2 * k) : ℝ) / (2 * (k : ℝ))) ^ 2 < (ε / 2) ^ 2 := by
        have h1 : ((Nat.clog 2 (2 * k) : ℝ) / (2 * (k : ℝ))) ^ 2 =
            (Nat.clog 2 (2 * k) : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) := by ring
        have h2 : (Nat.clog 2 (2 * k) : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) ≤ 8 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h3 : 8 / (k : ℝ) < ε ^ 2 / 4 := by
          have hk_mul : 32 < ε ^ 2 * (k : ℝ) := by
            have := mul_lt_mul_of_pos_left hk_gt_2 (sq_pos_of_pos hε)
            rw [mul_div_cancel₀ _ (sq_pos_of_pos hε).ne'] at this
            exact this
          rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith
        linarith
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have hle_sum :
        -((-203 * (k : ℝ) + 10302 - 2 * (k : ℝ) * (Nat.clog 2 (2 * k) : ℝ)) /
          (4 * (k : ℝ) ^ 2)) ≤
          203 / (4 * (k : ℝ)) + (Nat.clog 2 (2 * k) : ℝ) / (2 * (k : ℝ)) := by
      have hrewrite :
          -((-203 * (k : ℝ) + 10302 - 2 * (k : ℝ) * (Nat.clog 2 (2 * k) : ℝ)) /
            (4 * (k : ℝ) ^ 2)) =
          203 / (4 * (k : ℝ)) - 10302 / (4 * (k : ℝ) ^ 2) +
            (Nat.clog 2 (2 * k) : ℝ) / (2 * (k : ℝ)) := by
        field_simp
        ring
      rw [hrewrite]
      have hpos_c : 0 ≤ 10302 / (4 * (k : ℝ) ^ 2) := by positivity
      linarith
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨8192, fun k hk ↦ ?_⟩
    have hnot : ¬ k < 101 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let r : ℕ := k - 100
    have hr : 1 ≤ r := by omega
    have h2k : 2 * k = 200 + 2 * r := by omega
    have hcount := bipartiteHypotraceableIsoCount_ge_pow_factorial hr
    rw [← h2k] at hcount
    have hfact_le : Nat.factorial (2 * k) ≤ 2 ^ (2 * k * Nat.clog 2 (2 * k)) := by
      calc Nat.factorial (2 * k)
          ≤ (2 * k) ^ (2 * k) := factorial_le_pow_self (2 * k)
        _ ≤ (2 ^ Nat.clog 2 (2 * k)) ^ (2 * k) :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2 * k)) (2 * k)
        _ = 2 ^ (2 * k * Nat.clog 2 (2 * k)) := by
            rw [← pow_mul, mul_comm]
    have hclog_le_k : 16 * Nat.clog 2 (2 * k) ≤ k := by
      have hsq := clog_two_sq_le (2 * k) (by omega)
      have hmul_sq : (16 * Nat.clog 2 (2 * k)) ^ 2 ≤ k ^ 2 := by
        calc (16 * Nat.clog 2 (2 * k)) ^ 2
            = 256 * (Nat.clog 2 (2 * k)) ^ 2 := by ring
          _ ≤ 256 * (16 * (2 * k)) := Nat.mul_le_mul_left 256 hsq
          _ = 8192 * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k hk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hmul_sq
    have hbound : 2 * k * Nat.clog 2 (2 * k) ≤ r ^ 2 - (3 * r - 2) := by
      have h16 : 16 * (2 * k * Nat.clog 2 (2 * k) + 3 * r) ≤ 16 * r ^ 2 := by
        calc 16 * (2 * k * Nat.clog 2 (2 * k) + 3 * r)
            = 2 * k * (16 * Nat.clog 2 (2 * k)) + 48 * r := by ring
          _ ≤ 2 * k * k + 48 * k := by
              have hrk : r ≤ k := by omega
              nlinarith
          _ ≤ 16 * (k - 100) ^ 2 := by
              have h100 : 100 ≤ k := by omega
              zify [h100]
              nlinarith
          _ = 16 * r ^ 2 := rfl
      omega
    let E : ℕ := r ^ 2 - (3 * r - 2) - 2 * k * Nat.clog 2 (2 * k)
    have hpow_le : 2 ^ E * Nat.factorial (2 * k) ≤ 2 ^ (r ^ 2 - (3 * r - 2)) := by
      calc 2 ^ E * Nat.factorial (2 * k)
          ≤ 2 ^ E * 2 ^ (2 * k * Nat.clog 2 (2 * k)) := Nat.mul_le_mul_left _ hfact_le
        _ = 2 ^ (E + 2 * k * Nat.clog 2 (2 * k)) := (pow_add 2 _ _).symm
        _ = 2 ^ (r ^ 2 - (3 * r - 2)) := by
            congr 1
            omega
    have hnat : 2 ^ E ≤ bipartiteHypotraceableIsoCount (2 * k) :=
      Nat.le_of_mul_le_mul_right (hpow_le.trans hcount) (Nat.factorial_pos (2 * k))
    have hreal : ((2 ^ E : ℕ) : ℝ) ≤ (bipartiteHypotraceableIsoCount (2 * k) : ℝ) := by
      exact_mod_cast hnat
    have hexp_eq :
        ((1 / 4 : ℝ) + f k) * (2 * k : ℝ) ^ 2 =
          ((k : ℝ) - 100) ^ 2 - (3 * ((k : ℝ) - 100) - 2) -
            (2 * (k : ℝ)) * (Nat.clog 2 (2 * k) : ℝ) := by
      simp only [f, hnot, ↓reduceIte]
      have hne : (2 * (k : ℝ)) ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hexp_le :
        ((1 / 4 : ℝ) + f k) * (2 * k : ℝ) ^ 2 ≤ (E : ℝ) := by
      rw [hexp_eq]
      have hr_cast : (r : ℝ) = (k : ℝ) - 100 := by
        rw [Nat.cast_sub (by omega : 100 ≤ k)]
        norm_num
      rw [← hr_cast]
      have hsub1 : ((r ^ 2 - (3 * r - 2) : ℕ) : ℝ) ≥ (r : ℝ) ^ 2 - (3 * (r : ℝ) - 2) := by
        by_cases hle : 3 * r - 2 ≤ r ^ 2
        · rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 2 ≤ 3 * r)]
          push_cast
          linarith
        · have hzero : r ^ 2 - (3 * r - 2) = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [hzero]
          have hreal_neg : (r : ℝ) ^ 2 < 3 * (r : ℝ) - 2 := by
            have : r ^ 2 + 2 < 3 * r := by omega
            have : ((r ^ 2 + 2 : ℕ) : ℝ) < ((3 * r : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at this
            linarith
          norm_num
          linarith
      have hE_ge :
          (E : ℝ) ≥
            ((r ^ 2 - (3 * r - 2) : ℕ) : ℝ) - (2 * k : ℝ) * (Nat.clog 2 (2 * k) : ℝ) := by
        by_cases hle : 2 * k * Nat.clog 2 (2 * k) ≤ r ^ 2 - (3 * r - 2)
        · dsimp only [E]
          rw [Nat.cast_sub hle]
          push_cast
          linarith
        · have hzero : E = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [hzero]
          have :
              ((r ^ 2 - (3 * r - 2) : ℕ) : ℝ) <
                (2 * k : ℝ) * (Nat.clog 2 (2 * k) : ℝ) := by
            have hlt : r ^ 2 - (3 * r - 2) < 2 * k * Nat.clog 2 (2 * k) := lt_of_not_ge hle
            have hlt_r :
                ((r ^ 2 - (3 * r - 2) : ℕ) : ℝ) <
                  ((2 * k * Nat.clog 2 (2 * k) : ℕ) : ℝ) := by
              exact_mod_cast hlt
            push_cast at hlt_r
            exact hlt_r
          norm_num
          linarith
      linarith
    calc (2 : ℝ) ^ (((1 / 4 : ℝ) + f k) * (2 * k : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (E : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ E : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (bipartiteHypotraceableIsoCount (2 * k) : ℝ) := hreal

/-- Theorem 2(ii), `ε`-formulation of the counting lower bound: for every `ε > 0`, eventually
`2 ^ ((1 / 4 - ε) * (2 * k)^2) ≤ h(2 * k)`. -/
theorem bipartiteHypotraceableIsoCount_eventually_ge_eps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (k : ℕ) in Filter.atTop,
      (2 : ℝ) ^ (((1 / 4 : ℝ) - ε) * (2 * k : ℝ) ^ 2) ≤
        (bipartiteHypotraceableIsoCount (2 * k) : ℝ) := by
  obtain ⟨f, hf_tend, hf_ev⟩ := bipartiteHypotraceableIsoCount_asymptotic_lower
  have hf_neg : ∀ᶠ k in Filter.atTop, -ε ≤ f k :=
    hf_tend.eventually (Ici_mem_nhds (by linarith : -ε < 0))
  filter_upwards [hf_ev, hf_neg] with k hk_bound hk_eps
  have hexp :
      ((1 / 4 : ℝ) - ε) * (2 * k : ℝ) ^ 2 ≤ ((1 / 4 : ℝ) + f k) * (2 * k : ℝ) ^ 2 := by
    have hsq : (0 : ℝ) ≤ (2 * k : ℝ) ^ 2 := by positivity
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hk_bound

end TheoremTwoPartII

section TheoremTwoPartIII

/-- Theorem 2(iii) (`thm:induced`): every finite bipartite graph `H` on `s ≥ 1` vertices is
isomorphic to an induced subgraph of a bipartite hypotraceable graph on `2 * s + 202` vertices. -/
theorem exists_bipartite_hypotraceable_induced_iso {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hH : H.IsBipartite) (hs : 1 ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (Fin (2 * Fintype.card V + 202)))
      (T : Set (Fin (2 * Fintype.card V + 202))),
      G.IsBipartite ∧ IsHypotraceable G ∧ Nonempty (H ≃g G.induce T) := by
  classical
  obtain ⟨c⟩ := hH
  let A : Finset V := Finset.univ.filter (fun v ↦ c v = 0)
  let B : Finset V := Finset.univ.filter (fun v ↦ c v = 1)
  have hAB : H.IsBipartiteWith ↑A ↑B := by
    refine ⟨?_, fun u v hadj ↦ ?_⟩
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro u huA huB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
      omega
    · have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid hadj)
      have hu : (c u).val < 2 := (c u).isLt
      have hv : (c v).val < 2 := (c v).isLt
      simp only [Finset.mem_coe, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
  have huniv : A ∪ B = Finset.univ := by
    ext v
    have hv := (c v).isLt
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B,
      Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hAB.disjoint), huniv,
      Finset.card_univ]
  obtain ⟨S, hLS, hSK, ⟨isoH⟩⟩ :=
    exists_bipartite_supergraph_induce_iso hAB huniv A.card B.card rfl rfl
  let r : ℕ := A.card + B.card + 1
  have hr : 1 ≤ r := by
    dsimp only [r]
    rw [hsum]
    exact Nat.le_trans hs (Nat.le_succ _)
  have hcard :
      Fintype.card (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) =
        2 * Fintype.card V + 202 := by
    rw [card_petersenLadder_vertex]
    dsimp only [r]
    omega
  let e : (Σ e : Fin 5, XVertex (petersenLadderConfig r S hr e).Vertex) ≃
      Fin (2 * Fintype.card V + 202) :=
    Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin (2 * Fintype.card V + 202)) :=
    (petersenLadderGraph r S hr).comap e.symm
  let isoG : petersenLadderGraph r S hr ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by simp [G] }
  let U₀ : Set (Fin r × Bool) := ↑(indepLeft A.card B.card ∪ indepRight A.card B.card)
  let emb : U₀ → Fin (2 * Fintype.card V + 202) := fun u ↦ e ⟨0, .center u.1⟩
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ hu
    have h1 := e.injective hu
    have h2 : XVertex.center u₁.1 = XVertex.center u₂.1 := eq_of_heq (Sigma.ext_iff.mp h1).2
    injection h2 with h3
    exact Subtype.ext h3
  let T : Set (Fin (2 * Fintype.card V + 202)) := Set.range emb
  have hisoST : S.induce U₀ ≃g G.induce T :=
    { toFun := fun u ↦ ⟨emb u, ⟨u, rfl⟩⟩
      invFun := fun w ↦ Classical.choose w.2
      left_inv := fun u ↦ hemb_inj (Classical.choose_spec (⟨u, rfl⟩ : emb u ∈ T))
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec w.2)
      map_rel_iff' := by
        intro u v
        have hadj : G.Adj (emb u) (emb v) ↔ S.Adj u.1 v.1 := by
          change (petersenLadderGraph r S hr).Adj (e.symm (e ⟨0, .center u.1⟩))
            (e.symm (e ⟨0, .center v.1⟩)) ↔ S.Adj u.1 v.1
          simp only [Equiv.symm_apply_apply]
          exact petersenLadderGraph_adj_zero_center S hr u.1 v.1
        exact hadj }
  exact ⟨G, T, isBipartite_of_iso isoG (isBipartite_petersenLadderGraph hr hLS hSK),
    (Equiv.isHypotraceable_iff isoG).mp (isHypotraceable_petersenLadderGraph hr hLS hSK),
    ⟨isoH.trans hisoST⟩⟩

end TheoremTwoPartIII

end Papers.arxiv_2611_23018
