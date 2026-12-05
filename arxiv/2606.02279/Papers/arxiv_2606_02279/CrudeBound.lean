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

public import Papers.arxiv_2606_02279.Defs
public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.AbbasiJamshed

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inductive Exponential Lower Bound and Sequence Growth for $P_3 + sP_1$-Free Graphs (Section 3)

This module formalizes Section 3 of Jooken and Zamfirescu (*Counting Hamiltonian paths between
prescribed vertices in traceable graphs with a forbidden induced subgraph*). It establishes the
hereditary block-splicing counting lemma, the low-degree vertex bound for graphs with a unique
Hamiltonian path between prescribed endpoints via the Abbasi–Jamshed theorem, the recursive
order bound $M_s$ for induced-$(P_3 + s P_1)$-free graphs admitting a unique Hamiltonian path
between two vertices, the resulting exponential lower bound on Hamiltonian path counts, and the
asymptotic growth rate $M_s = 2^{\Theta(s \log s)}$.

## Main declarations

* `Papers.arxiv_2606_02279.lem_pathToCycles`,
  `Papers.arxiv_2606_02279.lem_pathToCycles_nPrime_one_counterexample`: hereditary
  block-splicing lower bound `c ^ (Fintype.card V / n') ≤ G.hamPathCount v₁ vₙ` for `2 ≤ n'`
  and counterexample showing necessity of `2 ≤ n'`.
* `Papers.arxiv_2606_02279.lem_lowDegreeVertexForUniqueHamPath`: any finite graph with a unique
  Hamiltonian `a`-`b` path (`a ≠ b`) contains a vertex of degree at most
  `SimpleGraph.abbasiJamshedLambda * Real.logb 2 (Fintype.card V + 1) + 4`.
* `Papers.arxiv_2606_02279.seqM`, `Papers.arxiv_2606_02279.crudeBoundM`: the recursive
  sequence $M_s$ starting at $M_0 = 3$.
* `Papers.arxiv_2606_02279.th_crudeBoundM`: every induced-`(P_3 + s P_1)`-free graph with a
  unique Hamiltonian `v₁`-`vₙ` path satisfies `Fintype.card V ≤ crudeBoundM s`.
* `Papers.arxiv_2606_02279.cor_countingsP3PlussP1_crude`: exponential lower bound
  `2 ^ (Fintype.card V / (crudeBoundM s + 1)) ≤ G.hamPathCount a b` for traceable
  induced-`(P_3 + s P_1)`-free graphs.
* `Papers.arxiv_2606_02279.seqA`, `Papers.arxiv_2606_02279.prop_growthOfMs`,
  `Papers.arxiv_2606_02279.seqM_add_one_growth`, `Papers.arxiv_2606_02279.seqM_growth`,
  `Papers.arxiv_2606_02279.crudeBoundM_growth`: $\Theta(s \log s)$ growth of `seqA` and
  $2^{\Theta(s \log s)}$ growth of `seqM` and `crudeBoundM`.

## Source correspondence

Corresponds to `main__3_.tex`, Section 3:
* `\label{lem:pathToCycles}`: `lem_pathToCycles`,
  `lem_pathToCycles_nPrime_one_counterexample`.
* `\label{lem:lowDegreeVertexForUniqueHamPath}`: `lem_lowDegreeVertexForUniqueHamPath`.
* Section 3 main theorem (lines 270–323): `seqM`, `crudeBoundM`, `th_crudeBoundM`.
* `\label{cor:countingsP4PlussP1}`: `cor_countingsP3PlussP1_crude`.
* `\label{prop:growthOfMs}`: `seqA`, `prop_growthOfMs`, `seqM_add_one_growth`, `seqM_growth`,
  `crudeBoundM_growth`.

## Formalization Notes

* `\label{lem:pathToCycles}` (`main__3_.tex:243-246`): the statement asks for integers $n'$ and
  $c$ without writing $n' \ge 2$, although its proof selects $n'$ vertices with distinct endpoints.
  For $n' = 1$ (and similarly $n' \le 0$), no $n'$-vertex graph has two distinct vertices, so the
  premise holds vacuously for $c = 2$ while $G = K_2$ has $1 < 2^{\lfloor 2/1 \rfloor} = 4$
  Hamiltonian paths; `lem_pathToCycles` requires `2 ≤ n'`, and
  `lem_pathToCycles_nPrime_one_counterexample` exhibits the `n' = 1` counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset

/-! ### 1. Hereditary Block-Splicing Counting Lemma -/

section PathToCycles

/-- Hereditary block-splicing lower bound: if `P` is hereditary under induced subgraphs and every
graph in `P` on `n'` (`2 ≤ n'`) vertices with a Hamiltonian path between distinct endpoints has at
least `c` Hamiltonian paths between them, then any `G` in `P` with a Hamiltonian `v₁`-`vₙ` path
has at least `c ^ (Fintype.card V / n')` Hamiltonian `v₁`-`vₙ` paths. -/
theorem lem_pathToCycles.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hhered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hG : P G) {v₁ vₙ : V} (hp : 1 ≤ G.hamPathCount v₁ vₙ)
    {n' c : ℕ} (hn' : 2 ≤ n')
    (hc : ∀ {W : Type u} [Fintype W] {G' : SimpleGraph W} {a b : W},
      Fintype.card W = n' → P G' → a ≠ b → 1 ≤ G'.hamPathCount a b →
        c ≤ G'.hamPathCount a b) :
    c ^ (Fintype.card V / n') ≤ G.hamPathCount v₁ vₙ := by
  classical
  rw [hamPathCount_def, Finset.one_le_card] at hp
  obtain ⟨S, hS⟩ := hp
  obtain ⟨p, hp_ham, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
  let m : ℕ := Fintype.card V / n'
  have hblk_emb : ∀ k : Fin m,
      Nonempty (Fin c ↪ { w : (G.induce (blockSet p n' k : Set V)).Walk
        (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian }) := by
    intro k
    let Bk := (blockSet p n' k : Set V)
    let Gk := G.induce Bk
    let ak := blockStart p n' hn' k
    let bk := blockEnd p n' hn' k
    have h1 : 1 ≤ Gk.hamPathCount ak bk := by
      rw [hamPathCount_def, Finset.one_le_card]
      exact ⟨(blockWalk p hp_ham hn' k).edges.toFinset,
        mem_hamPathEdgeSets_iff_isHamiltonian.mpr
          ⟨blockWalk p hp_ham hn' k, blockWalk_isHamiltonian p hp_ham hn' k,
            fun _ ↦ List.mem_toFinset⟩⟩
    have hc_le : c ≤ Gk.hamPathCount ak bk :=
      hc (card_coe_blockSet hp_ham hn' k) (hhered Bk hG) (blockStart_ne_blockEnd hp_ham hn' k) h1
    have hfin : Finite { w : Gk.Walk ak bk // w.IsHamiltonian } := by
      refine Finite.of_injective (fun w ↦ w.1.edges.toFinset) fun w₁ w₂ heq ↦ ?_
      refine Subtype.ext (w₁.2.isPath.eq_of_mem_edges_iff w₂.2.isPath fun e ↦ ?_)
      simpa [List.mem_toFinset] using Finset.ext_iff.mp heq e
    let _ := Fintype.ofFinite { w : Gk.Walk ak bk // w.IsHamiltonian }
    have hcard_eq : Fintype.card { w : Gk.Walk ak bk // w.IsHamiltonian } = Gk.hamPathCount ak bk :=
      by rw [hamPathCount_eq_natCard, Nat.card_eq_fintype_card]
    exact Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard_eq]; exact hc_le)
  let pick : ∀ k : Fin m,
      Fin c ↪ { w : (G.induce (blockSet p n' k : Set V)).Walk
        (blockStart p n' hn' k) (blockEnd p n' hn' k) // w.IsHamiltonian } :=
    fun k ↦ Classical.choice (hblk_emb k)
  let φ : (Fin m → Fin c) → G.hamPathEdgeSets v₁ vₙ := fun f ↦
    ⟨(spliceBlocks p hp_ham hn' (fun k ↦ pick k (f k))).edges.toFinset,
      mem_hamPathEdgeSets_iff_isHamiltonian.mpr
        ⟨spliceBlocks p hp_ham hn' (fun k ↦ pick k (f k)),
          spliceBlocks_isHamiltonian p hp_ham hn' (fun k ↦ pick k (f k)),
          fun _ ↦ List.mem_toFinset⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have hinj := edges_toFinset_spliceBlocks_injective p hp_ham hn' (congrArg Subtype.val hfg)
    funext k
    exact (pick k).injective (congrFun hinj k)
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
    ← hamPathCount_def] at hcard_le
  exact hcard_le

/-- Counterexample to `\label{lem:pathToCycles}` when `2 ≤ n'` is omitted (`n' = 1`, `c = 2`):
for the hereditary class `P := fun _ ↦ True` of all finite graphs and `G = K₂`, every `1`-vertex
graph vacuously satisfies the `n' = 1` premise (since `a ≠ b` is impossible on `1` vertex), while
`G` has `1 < 2 ^ (Fintype.card (Fin 2) / 1) = 4` Hamiltonian `0`-`1` paths. -/
theorem lem_pathToCycles_nPrime_one_counterexample :
    ∃ (P : ∀ {W : Type}, SimpleGraph W → Prop)
      (_ : ∀ {W : Type} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
      (G : SimpleGraph (Fin 2)) (v₁ vₙ : Fin 2),
      P G ∧ 1 ≤ G.hamPathCount v₁ vₙ ∧
      (∀ {W : Type} [Fintype W] {G' : SimpleGraph W} {a b : W},
        Fintype.card W = 1 → P G' → a ≠ b → 1 ≤ G'.hamPathCount a b →
          2 ≤ G'.hamPathCount a b) ∧
      ¬ (2 ^ (Fintype.card (Fin 2) / 1) ≤ G.hamPathCount v₁ vₙ) := by
  let P : ∀ {W : Type}, SimpleGraph W → Prop := fun _ ↦ True
  let G : SimpleGraph (Fin 2) := ⊤
  let p₀ : G.Walk (0 : Fin 2) 1 := Walk.cons (by decide) Walk.nil
  have hp₀ : p₀.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    exact ⟨(Walk.isPath_def p₀).mpr (by decide), by decide⟩
  have hcnt : G.hamPathCount (0 : Fin 2) 1 = 1 := by
    rw [hamPathCount_def, Finset.card_eq_one]
    refine ⟨p₀.edges.toFinset, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p₀, hp₀, fun _ ↦ List.mem_toFinset⟩,
        fun S hS ↦ ?_⟩⟩
    obtain ⟨q, hq, hSq⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    have hq_eq : q = p₀ := by
      have hlen : q.length = 1 := by rw [hq.length_eq, Fintype.card_fin]
      cases q with
      | @cons _ w _ hadj q' =>
        rw [Walk.length_cons] at hlen
        have hq' : q'.Nil := Walk.length_eq_zero_iff.mp (by omega)
        cases hq'
        rfl
    ext e
    simpa [List.mem_toFinset, hq_eq] using hSq e
  refine ⟨P, fun _ _ ↦ trivial, G, 0, 1, trivial, by omega, ?_, by simp [hcnt]⟩
  intro W _ G' a b hcard _ hab _
  exact absurd (Fintype.card_le_one_iff.mp (by omega) a b) hab

end PathToCycles

/-! ### 2. Low-Degree Vertex for Unique Hamiltonian Paths -/

section LowDegreeUniqueHamPath

private def apexGraph {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | some x, some y => G.Adj x y
    | none, some y => y = a ∨ y = b
    | some x, none => x = a ∨ x = b
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

@[simp]
private lemma apexGraph_adj_some_some {V : Type*} (G : SimpleGraph V) (a b x y : V) :
    (apexGraph G a b).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

@[simp]
private lemma apexGraph_adj_none_some {V : Type*} (G : SimpleGraph V) (a b y : V) :
    (apexGraph G a b).Adj none (some y) ↔ y = a ∨ y = b := Iff.rfl

@[simp]
private lemma apexGraph_adj_some_none {V : Type*} (G : SimpleGraph V) (a b x : V) :
    (apexGraph G a b).Adj (some x) none ↔ x = a ∨ x = b := Iff.rfl

private lemma not_apexGraph_adj_none_none {V : Type*} (G : SimpleGraph V) (a b : V) :
    ¬ (apexGraph G a b).Adj none none := id

private def apexEmb {V : Type*} (G : SimpleGraph V) (a b : V) : G ↪g apexGraph G a b where
  toFun := some
  inj' := Option.some_injective V
  map_rel_iff' := Iff.rfl

private lemma apex_lift_walk {V : Type*} {G : SimpleGraph V} {a b : V} :
    ∀ {u v : Option V} (w : (apexGraph G a b).Walk u v), (none : Option V) ∉ w.support →
      ∃ (x y : V) (p : G.Walk x y), u = some x ∧ v = some y ∧
        p.support.map Option.some = w.support ∧
        p.edges.map (Sym2.map Option.some) = w.edges
  | none, _, .nil, hnone => False.elim (hnone (by simp))
  | some x, _, .nil, _ => ⟨x, x, .nil, rfl, rfl, rfl, rfl⟩
  | none, _, .cons _ _, hnone => False.elim (hnone (by simp))
  | some x, _, .cons (v := v') hadj w', hnone => by
    have hnone' : (none : Option V) ∉ w'.support := fun h ↦ hnone (by simp [h])
    obtain ⟨z, y, p', hv', hy, hsupp, hedg⟩ := apex_lift_walk w' hnone'
    subst hv'
    refine ⟨x, y, Walk.cons ((apexGraph_adj_some_some G a b x z).mp hadj) p', rfl, hy, ?_, ?_⟩
    · rw [Walk.support_cons, Walk.support_cons, List.map_cons, hsupp]
    · rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hedg]
      rfl

private lemma apexGraph_isUniquelyHamiltonian {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (huniq : G.hamPathCount a b = 1) :
    (apexGraph G a b).IsUniquelyHamiltonian := by
  classical
  rw [hamPathCount_def, Finset.card_eq_one] at huniq
  obtain ⟨S₀, hS₀⟩ := huniq
  have hS₀_mem : S₀ ∈ G.hamPathEdgeSets a b := hS₀ ▸ Finset.mem_singleton_self S₀
  obtain ⟨p₀, hp₀, hS₀p₀⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS₀_mem
  let p₀' := p₀.map (apexEmb G a b).toHom
  have hp₀'_path : p₀'.IsPath := hp₀.isPath.map (Option.some_injective V)
  have hnone_notMem_p₀' : (none : Option V) ∉ p₀'.support := by
    rw [Walk.support_map, List.mem_map]
    rintro ⟨v, _, hv⟩
    exact Option.some_ne_none v hv
  have ha_adj : (apexGraph G a b).Adj none ((apexEmb G a b).toHom a) :=
    (apexGraph_adj_none_some G a b a).mpr (Or.inl rfl)
  have hb_adj : (apexGraph G a b).Adj ((apexEmb G a b).toHom b) none :=
    (apexGraph_adj_some_none G a b b).mpr (Or.inr rfl)
  let q₀ := p₀'.concat hb_adj
  have hq₀_path : q₀.IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨hp₀'_path.support_nodup, List.nodup_singleton _, fun z hz1 w hz2 heq ↦ ?_⟩
    rw [List.mem_singleton] at hz2
    exact hnone_notMem_p₀' (by subst hz2 heq; exact hz1)
  have hq₀_notMem_edge : s((none : Option V), (apexEmb G a b).toHom a) ∉ q₀.edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (he | he)
    · exact hnone_notMem_p₀' (p₀'.fst_mem_support_of_mem_edges he)
    · change s(none, some a) = s(some b, none) at he
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, hba⟩
      · exact Option.some_ne_none b h1.symm
      · exact hab (Option.some.inj hba)
  let c₀ : (apexGraph G a b).Walk none none := Walk.cons ha_adj q₀
  have hc₀_cyc : c₀.IsCycle := (Walk.cons_isCycle_iff q₀ ha_adj).mpr ⟨hq₀_path, hq₀_notMem_edge⟩
  have hc₀ : c₀.IsHamiltonianCycle := by
    refine Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc₀_cyc, fun z ↦ ?_⟩
    rcases z with _ | v
    · exact c₀.start_mem_support
    · rw [Walk.support_cons, List.mem_cons]
      right
      rw [Walk.support_concat, List.mem_append]
      left
      rw [Walk.support_map, List.mem_map]
      exact ⟨v, hp₀.mem_support v, rfl⟩
  refine isUniquelyHamiltonian_iff.mpr ⟨none, c₀, hc₀, fun r c hc e ↦ ?_⟩
  let c' : (apexGraph G a b).Walk none none := c.rotate none (hc.mem_support none)
  have hc' : c'.IsHamiltonianCycle := hc.rotate (hc.mem_support none)
  have hc_edges : ∀ e', e' ∈ c.edges ↔ e' ∈ c'.edges := fun e' ↦
    ((c.rotate_edges none (hc.mem_support none)).mem_iff).symm
  rw [hc_edges e]
  have hc'_len : 3 ≤ c'.length := hc'.isCycle.three_le_length
  have hc'_not_nil : ¬ c'.Nil := hc'.not_nil
  let q : (apexGraph G a b).Walk c'.snd none := c'.tail
  have hq_len : q.length + 1 = c'.length := by
    have := congrArg Walk.length (c'.cons_tail_eq hc'_not_nil)
    rw [Walk.length_cons] at this
    exact this
  have hq_not_nil : ¬ q.Nil := fun h ↦ by
    have hsnd := h.eq
    have hadj := c'.adj_snd hc'_not_nil
    rw [hsnd] at hadj
    exact not_apexGraph_adj_none_none G a b hadj
  have hq_path : q.IsPath := hc'.isCycle.isPath_tail
  let w : (apexGraph G a b).Walk c'.snd q.penultimate := q.dropLast
  have hq_eq : q = w.concat (q.adj_penultimate hq_not_nil) :=
    (q.concat_dropLast (q.adj_penultimate hq_not_nil)).symm
  have hw_supp : q.support = w.support ++ [none] := by
    conv_lhs => rw [hq_eq, Walk.support_concat]
  have hw_edges : q.edges = w.edges ++ [s(q.penultimate, none)] := by
    conv_lhs => rw [hq_eq, Walk.edges_concat, List.concat_eq_append]
  have hw_path : w.IsPath := by
    have hnd := hq_path.support_nodup
    rw [hw_supp, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.1
  have hnone_notMem_w : (none : Option V) ∉ w.support := by
    have hnd := hq_path.support_nodup
    rw [hw_supp, List.nodup_append] at hnd
    intro hmem
    exact hnd.2.2 none hmem none (List.mem_singleton.mpr rfl) rfl
  have hw_len : 1 ≤ w.length := by
    have hlen := congrArg Walk.length hq_eq
    rw [Walk.length_concat] at hlen
    omega
  have hw_ends_ne : c'.snd ≠ q.penultimate := fun heq ↦ by
    have h0 : (0 : ℕ) = w.length := hw_path.getVert_injOn (x₁ := 0) (x₂ := w.length)
      (by change 0 ≤ w.length; omega) (by change w.length ≤ w.length; omega) (by simp [heq])
    omega
  have hsnd_mem : c'.snd = some a ∨ c'.snd = some b := by
    have hadj := c'.adj_snd hc'_not_nil
    rcases hsnd : c'.snd with _ | x
    · rw [hsnd] at hadj
      exact False.elim (not_apexGraph_adj_none_none G a b hadj)
    · rw [hsnd] at hadj
      rcases (apexGraph_adj_none_some G a b x).mp hadj with rfl | rfl <;> simp
  have hpen_mem : q.penultimate = some a ∨ q.penultimate = some b := by
    have hadj := q.adj_penultimate hq_not_nil
    rcases hpen : q.penultimate with _ | x
    · rw [hpen] at hadj
      exact False.elim (not_apexGraph_adj_none_none G a b hadj)
    · rw [hpen] at hadj
      rcases (apexGraph_adj_some_none G a b x).mp hadj with rfl | rfl <;> simp
  obtain ⟨x, y, p_raw, hx_snd, hy_pen, hsupp_raw, hedg_raw⟩ :=
    apex_lift_walk w hnone_notMem_w
  have hp_raw_path : p_raw.IsPath := by
    rw [Walk.isPath_def]
    have hnd : (p_raw.support.map Option.some).Nodup := by
      rw [hsupp_raw]
      exact hw_path.support_nodup
    exact hnd.of_map Option.some
  have hp_raw_supp : ∀ v : V, v ∈ p_raw.support := by
    intro v
    have hv_c' : some v ∈ c'.support := hc'.mem_support (some v)
    rw [← c'.cons_tail_eq hc'_not_nil, Walk.support_cons, List.mem_cons] at hv_c'
    have hv_q : some v ∈ q.support := hv_c'.resolve_left (Option.some_ne_none v)
    rw [hw_supp, List.mem_append, List.mem_singleton] at hv_q
    have hv_w : some v ∈ w.support := hv_q.resolve_right (Option.some_ne_none v)
    rw [← hsupp_raw, List.mem_map] at hv_w
    obtain ⟨v', hv', heqv⟩ := hv_w
    exact Option.some.inj heqv ▸ hv'
  have hxy_ab : (a = x ∧ b = y) ∨ (b = x ∧ a = y) := by
    have hsnd_xy : a = x ∨ b = x := by
      rcases hsnd_mem with ha1 | hb1
      · exact Or.inl (Option.some.inj (ha1.symm.trans hx_snd))
      · exact Or.inr (Option.some.inj (hb1.symm.trans hx_snd))
    have hpen_xy : a = y ∨ b = y := by
      rcases hpen_mem with ha2 | hb2
      · exact Or.inl (Option.some.inj (ha2.symm.trans hy_pen))
      · exact Or.inr (Option.some.inj (hb2.symm.trans hy_pen))
    have hne_xy : x ≠ y := fun heq ↦ hw_ends_ne (hx_snd.trans (heq ▸ hy_pen.symm))
    rcases hsnd_xy with rfl | rfl <;> rcases hpen_xy with rfl | rfl
    · exact absurd rfl hne_xy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne_xy
  have hp_raw_edges : ∀ e₀ : Sym2 V, e₀ ∈ p_raw.edges ↔ e₀ ∈ p₀.edges := by
    rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp₁ : p_raw.IsHamiltonian := hp_raw_path.isHamiltonian_of_mem hp_raw_supp
      have hmem1 : p_raw.edges.toFinset ∈ G.hamPathEdgeSets a b :=
        mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p_raw, hp₁, fun _ ↦ List.mem_toFinset⟩
      rw [hS₀, Finset.mem_singleton] at hmem1
      intro e₀
      have h1' : e₀ ∈ p_raw.edges ↔ e₀ ∈ S₀ := by rw [← List.mem_toFinset, hmem1]
      exact h1'.trans (hS₀p₀ e₀)
    · have hp₁ : p_raw.reverse.IsHamiltonian :=
        (hp_raw_path.isHamiltonian_of_mem hp_raw_supp).reverse
      have hmem1 : p_raw.reverse.edges.toFinset ∈ G.hamPathEdgeSets a b :=
        mem_hamPathEdgeSets_iff_isHamiltonian.mpr
          ⟨p_raw.reverse, hp₁, fun _ ↦ List.mem_toFinset⟩
      rw [hS₀, Finset.mem_singleton] at hmem1
      intro e₀
      have h1' : e₀ ∈ p_raw.reverse.edges ↔ e₀ ∈ S₀ := by rw [← List.mem_toFinset, hmem1]
      simpa using h1'.trans (hS₀p₀ e₀)
  have hw_edges_iff : ∀ e' : Sym2 (Option V), e' ∈ w.edges ↔ e' ∈ p₀'.edges := by
    intro e'
    rw [← hedg_raw]
    change e' ∈ p_raw.edges.map (Sym2.map Option.some) ↔
      e' ∈ (p₀.map (apexEmb G a b).toHom).edges
    rw [Walk.edges_map, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, (hp_raw_edges e₀).mp he₀, rfl⟩
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, (hp_raw_edges e₀).mpr he₀, rfl⟩
  have hc'_mem : e ∈ c'.edges ↔ e = s(none, c'.snd) ∨ e ∈ w.edges ∨ e = s(q.penultimate, none) := by
    have hce : c'.edges = s(none, c'.snd) :: (w.edges ++ [s(q.penultimate, none)]) := by
      conv_lhs => rw [← c'.cons_tail_eq hc'_not_nil, Walk.edges_cons]
      change s(none, c'.snd) :: q.edges = _
      rw [hw_edges]
    rw [hce, List.mem_cons, List.mem_append, List.mem_singleton]
  have hc₀_mem :
      e ∈ c₀.edges ↔ e = s(none, some a) ∨ e ∈ p₀'.edges ∨ e = s(some b, none) := by
    have hce0 : c₀.edges = s(none, some a) :: (p₀'.edges ++ [s(some b, none)]) := by
      dsimp only [c₀, q₀]
      rw [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
      rfl
    rw [hce0, List.mem_cons, List.mem_append, List.mem_singleton]
  rw [hc'_mem, hc₀_mem, hw_edges_iff]
  rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs1 : s(none, c'.snd) = s(none, some a) := congrArg (s(none, ·)) hx_snd
    have hs2 : s(q.penultimate, none) = s(some b, none) := congrArg (s(·, none)) hy_pen
    rw [hs1, hs2]
  · have hs1 : s(none, c'.snd) = s(none, some b) := congrArg (s(none, ·)) hx_snd
    have hs2 : s(q.penultimate, none) = s(some a, none) := congrArg (s(·, none)) hy_pen
    rw [hs1, hs2, Sym2.eq_swap (a := some a) (b := none),
      Sym2.eq_swap (a := some b) (b := none)]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr h1))
      (fun h2 ↦ h2.elim (fun h21 ↦ Or.inr (Or.inl h21)) Or.inl),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr h1))
      (fun h2 ↦ h2.elim (fun h21 ↦ Or.inr (Or.inl h21)) Or.inl)⟩

/-- Any finite graph having a unique Hamiltonian path between two distinct vertices `a ≠ b`
contains a vertex of degree at most
`SimpleGraph.abbasiJamshedLambda * Real.logb 2 (Fintype.card V + 1) + 4`. -/
theorem lem_lowDegreeVertexForUniqueHamPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    (hab : a ≠ b) (huniq : G.hamPathCount a b = 1) :
    ∃ x : V, (G.degree x : ℝ) ≤
      SimpleGraph.abbasiJamshedLambda * Real.logb 2 (Fintype.card V + 1) + 4 := by
  classical
  let G' := apexGraph G a b
  have hUH : G'.IsUniquelyHamiltonian := apexGraph_isUniquelyHamiltonian hab huniq
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  obtain ⟨u, v, huv, hu, hv⟩ :=
    SimpleGraph.exists_two_degree_le_of_isUniquelyHamiltonian (G := G') hUH
  have hdeg_le : ∀ x : V, G.degree x ≤ G'.degree (some x) := fun x ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Option.some ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢
      exact (apexGraph_adj_some_some G a b x y).mpr hy
    · intro y₁ _ y₂ _ heq
      exact Option.some.inj heq
  have hcard : (Fintype.card (Option V) : ℝ) = (Fintype.card V : ℝ) + 1 := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  rcases u with _ | x
  · rcases v with _ | y
    · exact absurd rfl huv
    · refine ⟨y, ?_⟩
      have hdegR : (G.degree y : ℝ) ≤ (G'.degree (some y) : ℝ) := by exact_mod_cast hdeg_le y
      rw [hcard] at hv
      exact hdegR.trans hv
  · refine ⟨x, ?_⟩
    have hdegR : (G.degree x : ℝ) ≤ (G'.degree (some x) : ℝ) := by exact_mod_cast hdeg_le x
    rw [hcard] at hu
    exact hdegR.trans hu

end LowDegreeUniqueHamPath

/-! ### 3. The Recursive Sequence `seqM` and `crudeBoundM` -/

section SequenceM

/-- Recursive sequence `M_s(c)` defined by `M_0 = 3` and
`M_{s+1} = ⌊c (M_s + 1) log₂(c (M_s + 1))⌋`. -/
noncomputable def seqM (c : ℝ) : ℕ → ℕ
  | 0 => 3
  | s + 1 =>
    Nat.floor (c * ((seqM c s : ℝ) + 1) * Real.logb 2 (c * ((seqM c s : ℝ) + 1)))

lemma seqM_zero (c : ℝ) : seqM c 0 = 3 := rfl

lemma seqM_succ (c : ℝ) (s : ℕ) :
    seqM c (s + 1) =
      Nat.floor (c * ((seqM c s : ℝ) + 1) * Real.logb 2 (c * ((seqM c s : ℝ) + 1))) := rfl

/-- The explicit order bound `M_s` for induced-`(P_3 + s P_1)`-free graphs admitting a unique
Hamiltonian path between prescribed endpoints. -/
noncomputable def crudeBoundM (s : ℕ) : ℕ :=
  seqM (7 * SimpleGraph.abbasiJamshedLambda) s

lemma crudeBoundM_def (s : ℕ) :
    crudeBoundM s = seqM (7 * SimpleGraph.abbasiJamshedLambda) s := rfl

lemma crudeBoundM_zero : crudeBoundM 0 = 3 := rfl

lemma crudeBoundM_succ (s : ℕ) :
    crudeBoundM (s + 1) =
      Nat.floor (7 * SimpleGraph.abbasiJamshedLambda * ((crudeBoundM s : ℝ) + 1) *
        Real.logb 2 (7 * SimpleGraph.abbasiJamshedLambda * ((crudeBoundM s : ℝ) + 1))) := rfl

/-- For every `c > 1` and `s : ℕ`, `3 ≤ seqM c s`. -/
theorem three_le_seqM {c : ℝ} (hc : 1 < c) : ∀ s : ℕ, 3 ≤ seqM c s
  | 0 => le_rfl
  | s + 1 => by
    have ih := three_le_seqM hc s
    have h4 : (4 : ℝ) ≤ (seqM c s : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ seqM c s + 1)
    have hr : (4 : ℝ) < c * ((seqM c s : ℝ) + 1) := by nlinarith
    have hlog2 : (2 : ℝ) < Real.logb 2 (c * ((seqM c s : ℝ) + 1)) := by
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h2_eq : Real.logb 2 4 = 2 := by
        rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
      conv_lhs => rw [← h2_eq]
      exact Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) hr
    have hprod : (3 : ℝ) ≤
        c * ((seqM c s : ℝ) + 1) * Real.logb 2 (c * ((seqM c s : ℝ) + 1)) := by nlinarith
    rw [seqM_succ]
    exact Nat.le_floor hprod

/-- For every `s : ℕ`, `3 ≤ crudeBoundM s`. -/
theorem three_le_crudeBoundM (s : ℕ) : 3 ≤ crudeBoundM s :=
  three_le_seqM (by linarith [SimpleGraph.one_lt_abbasiJamshedLambda]) s

end SequenceM

/-! ### 4. Inductive Order Bound and Crude Exponential Counting Bound -/

section CrudeBoundTheorem

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_two_lt_d9]

private lemma logb_two_lt_self {u : ℝ} (hu : 0 < u) : Real.logb 2 u < u := by
  have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log u = Real.log 2 + Real.log (u / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : u / 2 < u * Real.log 2 := by
    have := mul_lt_mul_of_pos_left half_lt_log_two hu
    linarith
  have hlt : Real.log u < u * Real.log 2 := by linarith [log_two_lt_one]
  rw [Real.logb, div_lt_iff₀ hlog2_pos]
  exact hlt

private lemma isInducedSubgraphFree_p3PlusSP1_of_avoid_closedNbr {V : Type*}
    {G : SimpleGraph V} {s : ℕ} (hfree : G.IsInducedSubgraphFree (p3PlusSP1 (s + 1))) (x : V)
    {S : Set V} (hS : ∀ y ∈ S, y ≠ x ∧ ¬ G.Adj x y) :
    (G.induce S).IsInducedSubgraphFree (p3PlusSP1 s) := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  let x₀ := (f (.inl 0)).1
  let y₀ := (f (.inl 1)).1
  let z₀ := (f (.inl 2)).1
  have hxy : G.Adj x₀ y₀ := f.map_rel_iff.mpr (by rw [p3PlusSP1_def]; simp [pathGraph_adj])
  have hyz : G.Adj y₀ z₀ := f.map_rel_iff.mpr (by rw [p3PlusSP1_def]; simp [pathGraph_adj])
  have hxz : ¬ G.Adj x₀ z₀ := by
    intro h
    have bad : (p3PlusSP1 s).Adj (.inl 0) (.inl 2) := f.map_rel_iff.mp h
    rw [p3PlusSP1_def] at bad
    simp [pathGraph_adj] at bad
  have hxne : x₀ ≠ z₀ := fun h ↦ by
    have heq : (f (.inl 0) : S) = f (.inl 2) := Subtype.ext h
    have : (Sum.inl 0 : Fin 3 ⊕ Fin s) = Sum.inl 2 := f.injective heq
    simp at this
  let g : Fin (s + 1) → V := fun i ↦ if hi : i.1 < s then (f (.inr ⟨i.1, hi⟩)).1 else x
  have hg_inj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · have heq : (f (.inr ⟨i.1, hi⟩) : S) = f (.inr ⟨j.1, hj⟩) := Subtype.ext hij
      have := f.injective heq
      exact Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj this))
    · exact absurd hij (hS _ (f (.inr ⟨i.1, hi⟩)).2).1
    · exact absurd hij.symm (hS _ (f (.inr ⟨j.1, hj⟩)).2).1
    · exact Fin.ext (by omega)
  have hg_ind : ∀ i j, ¬ G.Adj (g i) (g j) := by
    intro i j hadj
    dsimp only [g] at hadj
    split_ifs at hadj with hi hj hj
    · have bad : (p3PlusSP1 s).Adj (.inr ⟨i.1, hi⟩) (.inr ⟨j.1, hj⟩) := f.map_rel_iff.mp hadj
      rw [p3PlusSP1_def] at bad
      simp at bad
    · exact (hS _ (f (.inr ⟨i.1, hi⟩)).2).2 hadj.symm
    · exact (hS _ (f (.inr ⟨j.1, hj⟩)).2).2 hadj
    · exact G.loopless.irrefl x hadj
  have hg_disj : ∀ i, g i ≠ x₀ ∧ g i ≠ y₀ ∧ g i ≠ z₀ := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact absurd (f.injective (Subtype.ext h)) (by simp)
      · exact absurd (f.injective (Subtype.ext h)) (by simp)
      · exact absurd (f.injective (Subtype.ext h)) (by simp)
    · exact ⟨(hS _ (f (.inl 0)).2).1.symm, (hS _ (f (.inl 1)).2).1.symm,
        (hS _ (f (.inl 2)).2).1.symm⟩
  have hg_noedge : ∀ i, ¬ G.Adj x₀ (g i) ∧ ¬ G.Adj y₀ (g i) ∧ ¬ G.Adj z₀ (g i) := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · have bad : (p3PlusSP1 s).Adj (.inl 0) (.inr ⟨i.1, hi⟩) := f.map_rel_iff.mp h
        rw [p3PlusSP1_def] at bad
        simp at bad
      · have bad : (p3PlusSP1 s).Adj (.inl 1) (.inr ⟨i.1, hi⟩) := f.map_rel_iff.mp h
        rw [p3PlusSP1_def] at bad
        simp at bad
      · have bad : (p3PlusSP1 s).Adj (.inl 2) (.inr ⟨i.1, hi⟩) := f.map_rel_iff.mp h
        rw [p3PlusSP1_def] at bad
        simp at bad
    · exact ⟨fun h ↦ (hS _ (f (.inl 0)).2).2 h.symm,
        fun h ↦ (hS _ (f (.inl 1)).2).2 h.symm,
        fun h ↦ (hS _ (f (.inl 2)).2).2 h.symm⟩
  exact hfree |> not_isInducedSubgraphFree_p3PlusSP1_of hxy hyz hxz hxne g hg_inj hg_ind
    hg_disj hg_noedge

private lemma crudeBoundM_analytic_step {M n : ℕ} (hM : 3 ≤ M)
    (hn : (n : ℝ) ≤ (SimpleGraph.abbasiJamshedLambda * Real.logb 2 ((n : ℝ) + 1) + 6) *
      ((M : ℝ) + 1)) :
    n ≤ Nat.floor (7 * SimpleGraph.abbasiJamshedLambda * ((M : ℝ) + 1) *
      Real.logb 2 (7 * SimpleGraph.abbasiJamshedLambda * ((M : ℝ) + 1))) := by
  let lam := SimpleGraph.abbasiJamshedLambda
  have hlam1 : 1 < lam := SimpleGraph.one_lt_abbasiJamshedLambda
  have hlam6 : (6 : ℝ) < 4 * lam := SimpleGraph.six_lt_four_mul_abbasiJamshedLambda
  have hM4 : (4 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ M + 1)
  let r : ℝ := 7 * lam * ((M : ℝ) + 1)
  let R₀ : ℝ := r * Real.logb 2 r
  have hr_gt2 : (2 : ℝ) < r := by
    dsimp only [r]
    nlinarith
  have hr_pos : 0 < r := by linarith
  have hlog_r_gt1 : 1 < Real.logb 2 r := by
    have h2_eq : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h2_eq]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) hr_gt2
  have hR₀_gt_r : r < R₀ := lt_mul_of_one_lt_right hr_pos hlog_r_gt1
  have hR₀_ge1 : 1 ≤ R₀ := by linarith
  let h : ℝ → ℝ := fun t ↦ t - (lam * Real.logb 2 (t + 1) + 6) * ((M : ℝ) + 1)
  have hhR₀_pos : 0 < h R₀ := by
    have h1 : R₀ + 1 ≤ 2 * R₀ := by linarith
    have hlog1 : Real.logb 2 (R₀ + 1) ≤ Real.logb 2 (2 * R₀) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
    have hlog2 : Real.logb 2 (2 * R₀) = 1 + Real.logb 2 R₀ := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    have hlog3 : Real.logb 2 R₀ = Real.logb 2 r + Real.logb 2 (Real.logb 2 r) := by
      dsimp only [R₀]
      exact Real.logb_mul hr_pos.ne' (by linarith)
    have hlog4 : Real.logb 2 (Real.logb 2 r) < Real.logb 2 r :=
      logb_two_lt_self (by linarith)
    have hlog_ub : Real.logb 2 (R₀ + 1) ≤ 1 + 2 * Real.logb 2 r := by linarith
    have hmul_ub : (lam * Real.logb 2 (R₀ + 1) + 6) * ((M : ℝ) + 1) ≤
        (lam * (1 + 2 * Real.logb 2 r) + 6) * ((M : ℝ) + 1) := by
      have hlam_pos : 0 < lam := by linarith
      nlinarith
    have hdiff : ((M : ℝ) + 1) * (4 * lam - 6) ≤
        R₀ - (lam * (1 + 2 * Real.logb 2 r) + 6) * ((M : ℝ) + 1) := by
      have h5 : 4 * lam - 6 ≤ 5 * lam * Real.logb 2 r - lam - 6 := by nlinarith
      have heq : R₀ - (lam * (1 + 2 * Real.logb 2 r) + 6) * ((M : ℝ) + 1) =
          ((M : ℝ) + 1) * (5 * lam * Real.logb 2 r - lam - 6) := by
        dsimp only [R₀, r]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h5 (by linarith)
    have hpos4 : 0 < ((M : ℝ) + 1) * (4 * lam - 6) := by nlinarith
    dsimp only [h]
    linarith
  have hderiv : ∀ t ∈ Set.Ici R₀,
      HasDerivAt h (1 - lam * ((M : ℝ) + 1) / Real.log 2 * (t + 1)⁻¹) t := by
    intro t ht
    have ht1 : t + 1 ≠ 0 := by
      have : R₀ ≤ t := ht
      linarith
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
    have hadd : HasDerivAt (fun y : ℝ ↦ y + 1) 1 t := hid.add_const 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1)) (1 / (t + 1)) t := hadd.log ht1
    have hlin : HasDerivAt (fun y : ℝ ↦
        (lam * ((M : ℝ) + 1) / Real.log 2) * Real.log (y + 1) + 6 * ((M : ℝ) + 1))
        ((lam * ((M : ℝ) + 1) / Real.log 2) * (1 / (t + 1))) t :=
      (hlog.const_mul _).add_const _
    have hsub := hid.sub hlin
    have heq_fn : ((fun y : ℝ ↦ y) - fun y : ℝ ↦
        (lam * ((M : ℝ) + 1) / Real.log 2) * Real.log (y + 1) + 6 * ((M : ℝ) + 1)) = h := by
      ext y
      change y - ((lam * ((M : ℝ) + 1) / Real.log 2) * Real.log (y + 1) + 6 * ((M : ℝ) + 1)) =
        y - (lam * Real.logb 2 (y + 1) + 6) * ((M : ℝ) + 1)
      rw [Real.logb]
      ring
    rw [heq_fn] at hsub
    simpa [one_div] using hsub
  have hmono : StrictMonoOn h (Set.Ici R₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici R₀)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_gt : R₀ < t := by simpa [interior_Ici] using ht
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht1_pos : 0 < t + 1 := by linarith
    have hden : lam * ((M : ℝ) + 1) < (t + 1) * Real.log 2 := by
      have ht_r : r < t + 1 := by linarith
      have h1 : (t + 1) * (1 / 2 : ℝ) < (t + 1) * Real.log 2 :=
        mul_lt_mul_of_pos_left half_lt_log_two ht1_pos
      have h2 : lam * ((M : ℝ) + 1) < r * (1 / 2 : ℝ) := by
        dsimp only [r]
        nlinarith
      linarith
    have hfrac : lam * ((M : ℝ) + 1) / Real.log 2 * (t + 1)⁻¹ < 1 := by
      have heq : lam * ((M : ℝ) + 1) / Real.log 2 * (t + 1)⁻¹ =
          lam * ((M : ℝ) + 1) / ((t + 1) * Real.log 2) := by
        field_simp
      rw [heq, div_lt_one (mul_pos ht1_pos hlog2_pos)]
      exact hden
    linarith
  have hn_lt : (n : ℝ) < R₀ := by
    by_contra! hge
    have hhn_le : h (n : ℝ) ≤ 0 := by
      dsimp only [h]
      linarith
    have hle : h R₀ ≤ h (n : ℝ) := hmono.monotoneOn Set.self_mem_Ici hge hge
    linarith
  exact Nat.le_floor (le_of_lt hn_lt)

private lemma th_crudeBoundM_aux : ∀ (s : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (_hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {v₁ vₙ : V} (_huniq : G.hamPathCount v₁ vₙ = 1),
    Fintype.card V ≤ crudeBoundM s
  | 0, V, _, G, hfree, v₁, vₙ, huniq => by
    classical
    by_contra! hgt
    have h4 : 4 ≤ Fintype.card V := by rw [crudeBoundM_zero] at hgt; omega
    rw [hamPathCount_def, Finset.card_eq_one] at huniq
    obtain ⟨S₀, hS₀⟩ := huniq
    have hS₀_mem : S₀ ∈ G.hamPathEdgeSets v₁ vₙ := hS₀ ▸ Finset.mem_singleton_self S₀
    obtain ⟨p, hp, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS₀_mem
    have hlen : 3 ≤ p.length := by rw [hp.length_eq]; omega
    cases p with
    | nil => simp at hlen
    | @cons _ u₁ _ h01 p1 =>
      cases p1 with
      | nil => simp at hlen
      | @cons _ u₂ _ h12 p2 =>
        cases p2 with
        | nil => simp at hlen
        | @cons _ u₃ _ h23 p3 =>
          have hsupp_eq : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3))).support =
              v₁ :: u₁ :: u₂ :: p3.support := rfl
          have hnd : (v₁ :: u₁ :: u₂ :: p3.support).Nodup :=
            hsupp_eq ▸ hp.isPath.support_nodup
          have h02_ne : v₁ ≠ u₂ := by
            intro heq
            have hmem : v₁ ∈ u₁ :: u₂ :: p3.support := by
              rw [heq]; simp
            exact (List.nodup_cons.mp hnd).1 hmem
          have h13_ne : u₁ ≠ u₃ := by
            intro heq
            have hnd1 := (List.nodup_cons.mp hnd).2
            have hmem : u₁ ∈ u₂ :: p3.support := by
              rw [heq]; simp [p3.start_mem_support]
            exact (List.nodup_cons.mp hnd1).1 hmem
          have h02 : G.Adj v₁ u₂ := by
            by_contra hnot
            exact absurd hfree (not_isInducedSubgraphFree_p3PlusSP1_of h01 h12 hnot h02_ne
              Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
              (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
          have h13 : G.Adj u₁ u₃ := by
            by_contra hnot
            exact absurd hfree (not_isInducedSubgraphFree_p3PlusSP1_of h12 h23 hnot h13_ne
              Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
              (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
          let l' : List V := v₁ :: u₂ :: u₁ :: p3.support
          have hl'_perm : l'.Perm (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3))).support := by
            rw [hsupp_eq]
            exact List.Perm.cons v₁ (List.Perm.swap u₁ u₂ _)
          have hl'_nd : l'.Nodup := hl'_perm.nodup_iff.mpr hp.isPath.support_nodup
          have hl'_len : l'.length = Fintype.card V := by
            rw [hl'_perm.length_eq, hp.length_support]
          have hl'_chain : l'.IsChain G.Adj := by
            dsimp only [l']
            rw [← p3.cons_tail_support]
            simp only [List.isChain_cons_cons]
            refine ⟨h02, h12.symm, h13, ?_⟩
            rw [p3.cons_tail_support]
            exact p3.isChain_adj_support
          have hl'_head : l'.head? = some v₁ := rfl
          have hl'_last : l'.getLast? = some vₙ := by
            dsimp only [l']
            rw [List.getLast?_eq_some_getLast (by simp),
              List.getLast_cons (by simp),
              List.getLast_cons (by simp),
              List.getLast_cons (Walk.support_ne_nil p3),
              Walk.getLast_support]
          let p' := walkOfHamList l' hl'_chain hl'_head hl'_last
          have hp'_ham : p'.IsHamiltonian :=
            walkOfHamList_isHamiltonian l' hl'_nd hl'_len hl'_chain hl'_head hl'_last
          have hp'_mem : p'.edges.toFinset ∈ G.hamPathEdgeSets v₁ vₙ :=
            mem_hamPathEdgeSets_iff_isHamiltonian.mpr
              ⟨p', hp'_ham, fun _ ↦ List.mem_toFinset⟩
          have hp_mem :
              (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3))).edges.toFinset ∈
                G.hamPathEdgeSets v₁ vₙ :=
            mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨_, hp, fun _ ↦ List.mem_toFinset⟩
          rw [hS₀, Finset.mem_singleton] at hp'_mem hp_mem
          have hp'_eq : p' = Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3)) := by
            refine hp'_ham.isPath.eq_of_mem_edges_iff hp.isPath fun e ↦ ?_
            rw [← List.mem_toFinset, ← List.mem_toFinset, hp'_mem, hp_mem]
          have hsupp := congrArg Walk.support hp'_eq
          rw [walkOfHamList_support] at hsupp
          dsimp only [l'] at hsupp
          rw [hsupp_eq] at hsupp
          have hu : u₂ = u₁ := (List.cons.inj (List.cons.inj hsupp).2).1
          exact h12.ne hu.symm
  | s + 1, V, _, G, hfree, v₁, vₙ, huniq => by
    classical
    by_cases hle3 : Fintype.card V ≤ 3
    · exact hle3.trans (three_le_crudeBoundM (s + 1))
    · have h4 : 4 ≤ Fintype.card V := by omega
      have huniq' := huniq
      rw [hamPathCount_def, Finset.card_eq_one] at huniq'
      obtain ⟨S₀, hS₀⟩ := huniq'
      have hS₀_mem : S₀ ∈ G.hamPathEdgeSets v₁ vₙ := hS₀ ▸ Finset.mem_singleton_self S₀
      obtain ⟨p, hp, -⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS₀_mem
      have hvne : v₁ ≠ vₙ := by
        intro heq
        subst heq
        have hnil : p.Nil := Walk.isPath_iff_nil.mp hp.isPath
        have hlen0 : p.length = 0 := by cases hnil; rfl
        rw [hp.length_eq] at hlen0
        omega
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      obtain ⟨x, hx_deg⟩ := lem_lowDegreeVertexForUniqueHamPath hvne huniq
      let n : ℕ := Fintype.card V
      let D : Finset ℕ := (Finset.range n).filter fun i ↦ p.getVert i = x ∨ G.Adj x (p.getVert i)
      have hD_sub : D ⊆ Finset.range n := Finset.filter_subset _ _
      have hD_inter : D ∩ Finset.range n = D := Finset.inter_eq_left.mpr hD_sub
      have hD_card : D.card ≤ G.degree x + 1 := by
        have hinj : Set.InjOn p.getVert (D : Set ℕ) := by
          intro i hi j hj hij
          have hi_lt : i < n := Finset.mem_range.mp (hD_sub hi)
          have hj_lt : j < n := Finset.mem_range.mp (hD_sub hj)
          have hi_le : i ≤ p.length := by rw [hp.length_eq]; omega
          have hj_le : j ≤ p.length := by rw [hp.length_eq]; omega
          exact hp.isPath.getVert_injOn hi_le hj_le hij
        have himg : D.image p.getVert ⊆ insert x (G.neighborFinset x) := by
          intro w hw
          rw [Finset.mem_image] at hw
          obtain ⟨i, hi, rfl⟩ := hw
          rw [Finset.mem_insert, mem_neighborFinset]
          exact (Finset.mem_filter.mp hi).2
        calc D.card = (D.image p.getVert).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (insert x (G.neighborFinset x)).card := Finset.card_le_card himg
          _ ≤ (G.neighborFinset x).card + 1 := Finset.card_insert_le _ _
          _ = G.degree x + 1 := by rw [G.card_neighborFinset_eq_degree]
      obtain ⟨L, hL_bound, -, hL_cov, hL_len⟩ := exists_interval_partition_sdiff n D
      have hL_len' : L.length ≤ G.degree x + 2 := by
        rw [hD_inter] at hL_len
        omega
      have hIcc_bound : ∀ ab ∈ L, (Finset.Icc ab.1 ab.2).card ≤ crudeBoundM s := by
        intro ab hab_mem
        have hab : ab.1 ≤ ab.2 := (hL_bound ab hab_mem).1
        have hb_lt : ab.2 < n := (hL_bound ab hab_mem).2
        have hb : ab.2 ≤ p.length := by rw [hp.length_eq]; omega
        let S_ab : Finset V := (Finset.Icc ab.1 ab.2).image p.getVert
        have hS_avoid : ∀ y ∈ (S_ab : Set V), y ≠ x ∧ ¬ G.Adj x y := by
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨k, hk, rfl⟩ := hy
          rw [Finset.mem_Icc] at hk
          have hk_sdiff : k ∈ Finset.range n \ D := (hL_cov k).mpr ⟨ab, hab_mem, hk.1, hk.2⟩
          rw [Finset.mem_sdiff] at hk_sdiff
          have hk_not : ¬ (p.getVert k = x ∨ G.Adj x (p.getVert k)) := by
            intro h
            exact hk_sdiff.2 (Finset.mem_filter.mpr ⟨hk_sdiff.1, h⟩)
          exact not_or.mp hk_not
        have hfree_ab : (G.induce (S_ab : Set V)).IsInducedSubgraphFree (p3PlusSP1 s) :=
          isInducedSubgraphFree_p3PlusSP1_of_avoid_closedNbr hfree x hS_avoid
        let a_ab : (S_ab : Set V) := ⟨p.getVert ab.1, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))⟩
        let b_ab : (S_ab : Set V) := ⟨p.getVert ab.2, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))⟩
        let q₀ := inducedSubwalk p ab.1 ab.2 hab hb
        have hq₀ : q₀.IsHamiltonian := inducedSubwalk_isHamiltonian hp.isPath ab.1 ab.2 hab hb
        have huniq_ab : (G.induce (S_ab : Set V)).hamPathCount a_ab b_ab = 1 := by
          rw [hamPathCount_def, Finset.card_eq_one]
          refine ⟨q₀.edges.toFinset, Finset.eq_singleton_iff_unique_mem.mpr
            ⟨mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨q₀, hq₀, fun _ ↦ List.mem_toFinset⟩,
              fun T hT ↦ ?_⟩⟩
          obtain ⟨q, hq, hTq⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hT
          have hq_eq : q = q₀ := by
            by_contra hne
            have h2 := two_le_hamPathCount_of_ne_inducedSubwalk hp hab hb hq hne
            omega
          subst hq_eq
          ext e
          rw [List.mem_toFinset, hTq e]
        have hcard_ab : Fintype.card (S_ab : Set V) ≤ crudeBoundM s :=
          th_crudeBoundM_aux s hfree_ab huniq_ab
        have hinj_ab : Set.InjOn p.getVert (Finset.Icc ab.1 ab.2 : Set ℕ) := by
          intro i hi j hj hij
          rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
          exact hp.isPath.getVert_injOn (le_trans hi.2 hb) (le_trans hj.2 hb) hij
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
          Finset.card_image_of_injOn hinj_ab] at hcard_ab
        exact hcard_ab
      have hsdiff_sub :
          Finset.range n \ D ⊆ L.toFinset.biUnion (fun ab ↦ Finset.Icc ab.1 ab.2) := by
        intro k hk
        obtain ⟨ab, hab_mem, h1, h2⟩ := (hL_cov k).mp hk
        exact Finset.mem_biUnion.mpr
          ⟨ab, List.mem_toFinset.mpr hab_mem, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
      have hsdiff_card : (Finset.range n \ D).card ≤ (G.degree x + 2) * crudeBoundM s := by
        calc (Finset.range n \ D).card
            ≤ (L.toFinset.biUnion (fun ab ↦ Finset.Icc ab.1 ab.2)).card :=
                Finset.card_le_card hsdiff_sub
          _ ≤ ∑ ab ∈ L.toFinset, (Finset.Icc ab.1 ab.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _ab ∈ L.toFinset, crudeBoundM s := Finset.sum_le_sum fun ab hab ↦
                hIcc_bound ab (List.mem_toFinset.mp hab)
          _ = L.toFinset.card * crudeBoundM s := by simp
          _ ≤ L.length * crudeBoundM s := Nat.mul_le_mul_right _ (List.toFinset_card_le L)
          _ ≤ (G.degree x + 2) * crudeBoundM s := Nat.mul_le_mul_right _ hL_len'
      have hn_le_nat : n ≤ (G.degree x + 2) * (crudeBoundM s + 1) := by
        have hpart : (Finset.range n ∩ D).card + (Finset.range n \ D).card = n := by
          rw [Finset.card_inter_add_card_sdiff, Finset.card_range]
        have hinter_eq : Finset.range n ∩ D = D := by rw [Finset.inter_comm, hD_inter]
        rw [hinter_eq] at hpart
        have hmul : (G.degree x + 2) * (crudeBoundM s + 1) =
            (G.degree x + 2) * crudeBoundM s + (G.degree x + 2) := by ring
        omega
      have hn_le_real : (n : ℝ) ≤
          (SimpleGraph.abbasiJamshedLambda * Real.logb 2 ((n : ℝ) + 1) + 6) *
            ((crudeBoundM s : ℝ) + 1) := by
        have h1 : (n : ℝ) ≤ ((G.degree x : ℝ) + 2) * ((crudeBoundM s : ℝ) + 1) := by
          exact_mod_cast hn_le_nat
        have h2 : (G.degree x : ℝ) + 2 ≤
            SimpleGraph.abbasiJamshedLambda * Real.logb 2 ((n : ℝ) + 1) + 6 := by
          have hcardV : (Fintype.card V : ℝ) = (n : ℝ) := rfl
          linarith [hx_deg]
        have hpos : (0 : ℝ) ≤ (crudeBoundM s : ℝ) + 1 := by positivity
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos)
      rw [crudeBoundM_succ]
      exact crudeBoundM_analytic_step (three_le_crudeBoundM s) hn_le_real

/-- Every induced-`(P_3 + s P_1)`-free finite graph with a unique Hamiltonian `v₁`-`vₙ` path has
at most `crudeBoundM s` vertices. -/
theorem th_crudeBoundM {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s))
    {v₁ vₙ : V} (huniq : G.hamPathCount v₁ vₙ = 1) :
    Fintype.card V ≤ crudeBoundM s :=
  th_crudeBoundM_aux s hfree huniq

/-- Every traceable induced-`(P_3 + s P_1)`-free graph on `V` has at least
`2 ^ (Fintype.card V / (crudeBoundM s + 1))` Hamiltonian `a`-`b` paths. -/
theorem cor_countingsP3PlussP1_crude {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s)) {a b : V}
    (hp : 1 ≤ G.hamPathCount a b) :
    2 ^ (Fintype.card V / (crudeBoundM s + 1)) ≤ G.hamPathCount a b := by
  refine lem_pathToCycles (fun H ↦ H.IsInducedSubgraphFree (p3PlusSP1 s))
    (fun S hH ↦ hH.induce S) hfree hp
    (by have := three_le_crudeBoundM s; omega : 2 ≤ crudeBoundM s + 1) ?_
  intro W _ G' a' b' hcard hfree' _ hp'
  by_contra! hlt
  have huniq : G'.hamPathCount a' b' = 1 := by omega
  have hle := th_crudeBoundM hfree' huniq
  omega

end CrudeBoundTheorem

/-! ### 5. Asymptotic Growth Rate of `seqM` and `crudeBoundM` -/

section GrowthOfMs

/-- Base-2 logarithm of `seqM c s + 1`. -/
noncomputable def seqA (c : ℝ) (s : ℕ) : ℝ :=
  Real.logb 2 ((seqM c s : ℝ) + 1)

lemma seqA_def (c : ℝ) (s : ℕ) :
    seqA c s = Real.logb 2 ((seqM c s : ℝ) + 1) := rfl

lemma seqA_zero (c : ℝ) : seqA c 0 = 2 := by
  rw [seqA_def, seqM_zero]
  norm_num
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma two_le_seqA {c : ℝ} (hc : 1 < c) (s : ℕ) : 2 ≤ seqA c s := by
  have h3 := three_le_seqM hc s
  have h4 : (4 : ℝ) ≤ (seqM c s : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ seqM c s + 1)
  have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have h2_eq : Real.logb 2 4 = 2 := by
    rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [seqA_def]
  conv_lhs => rw [← h2_eq]
  exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h4

private lemma seqA_recurrence_bounds {c : ℝ} (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ,
      seqA c s + Real.logb 2 (seqA c s) ≤ seqA c (s + 1) ∧
        seqA c (s + 1) ≤ seqA c s + Real.logb 2 (seqA c s) + K := by
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc
  let K : ℝ := Real.logb 2 c + Real.logb 2 (1 + Real.logb 2 c) + 1
  have hK_pos : 0 < K := by
    have hlog1c_pos : 0 < Real.logb 2 (1 + Real.logb 2 c) :=
      Real.logb_pos (by norm_num) (by linarith)
    dsimp only [K]
    linarith
  refine ⟨K, hK_pos, fun s ↦ ?_⟩
  have h3 := three_le_seqM hc s
  have h4 : (4 : ℝ) ≤ (seqM c s : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ seqM c s + 1)
  let u : ℝ := c * ((seqM c s : ℝ) + 1)
  have hu_gt4 : 4 < u := by
    dsimp only [u]
    nlinarith
  have hlog_u_gt2 : 2 < Real.logb 2 u := by
    have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h2_eq : Real.logb 2 4 = 2 := by
      rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
    conv_lhs => rw [← h2_eq]
    exact Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) hu_gt4
  let X : ℝ := u * Real.logb 2 u
  have hX_gt8 : 8 < X := by
    dsimp only [X]
    nlinarith
  have hX_pos : 0 < X := by linarith
  have hX_le : X ≤ (seqM c (s + 1) : ℝ) + 1 := by
    rw [seqM_succ]
    exact le_of_lt (Nat.lt_floor_add_one X)
  have h_le_2X : (seqM c (s + 1) : ℝ) + 1 ≤ 2 * X := by
    rw [seqM_succ]
    have hf : (Nat.floor X : ℝ) ≤ X := Nat.floor_le hX_pos.le
    linarith
  have hlog_X : Real.logb 2 X =
      seqA c s + Real.logb 2 c + Real.logb 2 (seqA c s + Real.logb 2 c) := by
    have hlu : Real.logb 2 u = seqA c s + Real.logb 2 c := by
      dsimp only [u, seqA]
      rw [Real.logb_mul (by linarith) (by linarith)]
      ring
    dsimp only [X]
    rw [Real.logb_mul (by linarith) (by linarith), hlu]
  have ha_pos : 0 < seqA c s := by linarith [two_le_seqA hc s]
  have hlb_X : Real.logb 2 X ≤ seqA c (s + 1) := by
    rw [seqA_def]
    exact Real.logb_le_logb_of_le (by norm_num) hX_pos hX_le
  have hub_X : seqA c (s + 1) ≤ Real.logb 2 X + 1 := by
    have h2X : Real.logb 2 (2 * X) = Real.logb 2 X + 1 := by
      rw [Real.logb_mul (by norm_num) hX_pos.ne', Real.logb_self_eq_one (by norm_num)]
      ring
    rw [seqA_def, ← h2X]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h_le_2X
  constructor
  · have hlog_inc : Real.logb 2 (seqA c s) ≤ Real.logb 2 (seqA c s + Real.logb 2 c) :=
      Real.logb_le_logb_of_le (by norm_num) ha_pos (by linarith)
    linarith
  · have ha_ge1 : 1 ≤ seqA c s := by linarith [two_le_seqA hc s]
    have hadd_le : seqA c s + Real.logb 2 c ≤ (1 + Real.logb 2 c) * seqA c s := by
      nlinarith
    have hlog_ub : Real.logb 2 (seqA c s + Real.logb 2 c) ≤
        Real.logb 2 (seqA c s) + Real.logb 2 (1 + Real.logb 2 c) := by
      have hmul := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hadd_le
      rw [Real.logb_mul (by linarith) ha_pos.ne'] at hmul
      linarith
    dsimp only [K]
    linarith

private lemma add_two_le_seqA {c : ℝ} (hc : 1 < c)
    (hstep : ∀ s : ℕ, seqA c s + Real.logb 2 (seqA c s) ≤ seqA c (s + 1)) :
    ∀ s : ℕ, (s : ℝ) + 2 ≤ seqA c s
  | 0 => by rw [seqA_zero]; norm_num
  | s + 1 => by
    have ih := add_two_le_seqA hc hstep s
    have ha2 : (2 : ℝ) ≤ seqA c s := two_le_seqA hc s
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (seqA c s) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) ha2
    have hs1 := hstep s
    push_cast
    linarith

private lemma seqA_telescope_lb {c : ℝ}
    (hstep : ∀ s : ℕ, seqA c s + Real.logb 2 (seqA c s) ≤ seqA c (s + 1))
    (hlin : ∀ s : ℕ, (s : ℝ) + 2 ≤ seqA c s) (m k : ℕ) :
    seqA c m + (k : ℝ) * Real.logb 2 ((m : ℝ) + 2) ≤ seqA c (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : ((m + k : ℕ) : ℝ) + 2 ≤ seqA c (m + k) := hlin (m + k)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm_le : (m : ℝ) + 2 ≤ seqA c (m + k) := by
      have : (m : ℝ) + 2 ≤ ((m + k : ℕ) : ℝ) + 2 := by push_cast; linarith
      exact this.trans hmk
    have hlog_le : Real.logb 2 ((m : ℝ) + 2) ≤ Real.logb 2 (seqA c (m + k)) :=
      Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le
    have hsucc := hstep (m + k)
    rw [show m + (k + 1) = (m + k) + 1 by ring]
    push_cast
    linarith

private lemma logb_two_le_two_add_div_four {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x < 2 + x / 4 := by
  have h4 : Real.logb 2 x = 2 + Real.logb 2 (x / 4) := by
    have hx4 : x = 4 * (x / 4) := by ring
    conv_lhs => rw [hx4, Real.logb_mul (by norm_num) (by positivity)]
    have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
  linarith [logb_two_lt_self (by positivity : 0 < x / 4)]

/-- For every `c > 1`, `seqA c s = Real.logb 2 (seqM c s + 1)` grows as `Θ(s log₂ s)`. -/
theorem prop_growthOfMs {c : ℝ} (hc : 1 < c) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ s : ℕ, 2 ≤ s →
        K₁ * (s : ℝ) * Real.logb 2 s ≤ seqA c s ∧
          seqA c s ≤ K₂ * (s : ℝ) * Real.logb 2 s := by
  obtain ⟨K, hK_pos, hrec⟩ := seqA_recurrence_bounds hc
  have hstep_lb : ∀ s, seqA c s + Real.logb 2 (seqA c s) ≤ seqA c (s + 1) := fun s ↦ (hrec s).1
  have hstep_ub : ∀ s, seqA c (s + 1) ≤ seqA c s + Real.logb 2 (seqA c s) + K :=
    fun s ↦ (hrec s).2
  have hlin := add_two_le_seqA hc hstep_lb
  let K₂' : ℝ := 2 * (K + 4)
  have hK₂'_gt8 : 8 < K₂' := by dsimp only [K₂']; linarith
  have hK₂'_pos : 0 < K₂' := by linarith
  have hub_aux : ∀ s : ℕ, seqA c s ≤ K₂' * ((s : ℝ) + 1) * Real.logb 2 ((s : ℝ) + 2) := by
    intro s
    induction s with
    | zero =>
      rw [seqA_zero]
      simp only [CharP.cast_eq_zero, zero_add, mul_one,
        Real.logb_self_eq_one (b := 2) (by norm_num)]
      linarith
    | succ s ih =>
      let U : ℝ := K₂' * ((s : ℝ) + 1) * Real.logb 2 ((s : ℝ) + 2)
      have hs2_ge2 : (2 : ℝ) ≤ (s : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
      have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((s : ℝ) + 2) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hs2_ge2
      have hU_pos : 0 < U := by
        dsimp only [U]
        positivity
      have ha_pos : 0 < seqA c s := by linarith [two_le_seqA hc s]
      have hlog_a_le_U : Real.logb 2 (seqA c s) ≤ Real.logb 2 U :=
        Real.logb_le_logb_of_le (by norm_num) ha_pos ih
      have hlogU_split : Real.logb 2 U =
          Real.logb 2 K₂' + Real.logb 2 ((s : ℝ) + 1) +
            Real.logb 2 (Real.logb 2 ((s : ℝ) + 2)) := by
        dsimp only [U]
        have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul hK₂'_pos.ne' hs1_pos.ne']
      have hlog_K₂' : Real.logb 2 K₂' < 2 + K₂' / 4 := logb_two_le_two_add_div_four hK₂'_pos
      have hlog_s1 : Real.logb 2 ((s : ℝ) + 1) ≤ Real.logb 2 ((s : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hlog_log_s2 : Real.logb 2 (Real.logb 2 ((s : ℝ) + 2)) < Real.logb 2 ((s : ℝ) + 2) :=
        logb_two_lt_self (by positivity)
      have hlogU_K : Real.logb 2 U + K ≤ K₂' * Real.logb 2 ((s : ℝ) + 2) := by
        have hsum1 : Real.logb 2 U + K ≤
            (2 + K₂' / 4 + K) + 2 * Real.logb 2 ((s : ℝ) + 2) := by
          linarith
        have hsum2 : (2 + K₂' / 4 + K) ≤ (2 + K₂' / 4 + K) * Real.logb 2 ((s : ℝ) + 2) := by
          have hpos_coeff : 0 ≤ 2 + K₂' / 4 + K := by positivity
          exact le_mul_of_one_le_right hpos_coeff hlog_ge1
        have hcoeff : (2 + K₂' / 4 + K) + 2 ≤ K₂' := by
          dsimp only [K₂']
          linarith
        have hmul_le : ((2 + K₂' / 4 + K) + 2) * Real.logb 2 ((s : ℝ) + 2) ≤
            K₂' * Real.logb 2 ((s : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by linarith)
        linarith
      have hsucc := hstep_ub s
      have hU_next : U + K₂' * Real.logb 2 ((s : ℝ) + 2) ≤
          K₂' * (((s + 1 : ℕ) : ℝ) + 1) * Real.logb 2 (((s + 1 : ℕ) : ℝ) + 2) := by
        have hlog_s23 : Real.logb 2 ((s : ℝ) + 2) ≤ Real.logb 2 (((s + 1 : ℕ) : ℝ) + 2) := by
          refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
          push_cast
          linarith
        have heq1 : U + K₂' * Real.logb 2 ((s : ℝ) + 2) =
            K₂' * (((s + 1 : ℕ) : ℝ) + 1) * Real.logb 2 ((s : ℝ) + 2) := by
          dsimp only [U]
          push_cast
          ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left hlog_s23 (by positivity)
      linarith
  refine ⟨1 / 4, 4 * K₂', by norm_num, by positivity, fun s hs ↦ ?_⟩
  constructor
  · rcases (show s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | hs4
    · have h2 : (4 : ℝ) ≤ seqA c 2 := by
        have hlin2 := hlin 2
        norm_num at hlin2
        exact hlin2
      norm_num
      linarith
    · have h3 : (5 : ℝ) ≤ seqA c 3 := by
        have hlin3 := hlin 3
        norm_num at hlin3
        exact hlin3
      have hlog3 : Real.logb 2 3 ≤ 2 := by
        have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        have h2_eq : Real.logb 2 4 = 2 := by
          rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
        conv_rhs => rw [← h2_eq]
        exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by norm_num)
      norm_num
      linarith
    · let m : ℕ := s / 2
      let k : ℕ := s - m
      have hmk : m + k = s := Nat.add_sub_of_le (Nat.div_le_self s 2)
      have htel := seqA_telescope_lb hstep_lb hlin m k
      rw [hmk] at htel
      have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hk_ge : (s : ℝ) / 2 ≤ (k : ℝ) := by
        have hnat : s ≤ 2 * k := by dsimp only [m, k]; omega
        have hreal : (s : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat
        linarith
      have hm2_ge : (s : ℝ) / 2 ≤ (m : ℝ) + 2 := by
        have hnat : s ≤ 2 * (m + 2) := by dsimp only [m]; omega
        have hreal : (s : ℝ) ≤ 2 * ((m : ℝ) + 2) := by exact_mod_cast hnat
        linarith
      have hlog_s4 : 2 ≤ Real.logb 2 (s : ℝ) := by
        have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        have h2_eq : Real.logb 2 4 = 2 := by
          rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
        have hs4_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
        conv_lhs => rw [← h2_eq]
        exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hs4_real
      have hlog_half : (1 / 2 : ℝ) * Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((s : ℝ) / 2) := by
        rw [Real.logb_div hs_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
        linarith
      have hlog_m2 : Real.logb 2 ((s : ℝ) / 2) ≤ Real.logb 2 ((m : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm2_ge
      have hlog_prod : (1 / 4 : ℝ) * (s : ℝ) * Real.logb 2 (s : ℝ) ≤
          (k : ℝ) * Real.logb 2 ((m : ℝ) + 2) := by
        have h1 : (1 / 2 : ℝ) * Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
          hlog_half.trans hlog_m2
        have h2 : (s : ℝ) / 2 * ((1 / 2 : ℝ) * Real.logb 2 (s : ℝ)) ≤
            (k : ℝ) * Real.logb 2 ((m : ℝ) + 2) :=
          mul_le_mul hk_ge h1 (by positivity) (by positivity)
        linarith
      have ham_nonneg : 0 ≤ seqA c m := by linarith [two_le_seqA hc m]
      linarith
  · have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs1_le : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by linarith
    have hs2_sq : (s : ℝ) + 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    have hlog_sq : Real.logb 2 ((s : ℝ) + 2) ≤ 2 * Real.logb 2 (s : ℝ) := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hs2_sq
      rwa [Real.logb_pow, Nat.cast_ofNat] at hle
    have hlog_s2_nn : 0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hmul : K₂' * ((s : ℝ) + 1) * Real.logb 2 ((s : ℝ) + 2) ≤
        (4 * K₂') * (s : ℝ) * Real.logb 2 (s : ℝ) := by
      have h1 : K₂' * ((s : ℝ) + 1) * Real.logb 2 ((s : ℝ) + 2) ≤
          K₂' * (2 * (s : ℝ)) * (2 * Real.logb 2 (s : ℝ)) := by
        refine mul_le_mul ?_ hlog_sq hlog_s2_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hs1_le hK₂'_pos.le
      linarith
    exact (hub_aux s).trans hmul

/-- Exponential `2^` growth form of `prop_growthOfMs` for `(seqM c s : ℝ) + 1`. -/
theorem seqM_add_one_growth {c : ℝ} (hc : 1 < c) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ s : ℕ, 2 ≤ s →
        (2 : ℝ) ^ (K₁ * (s : ℝ) * Real.logb 2 s) ≤ (seqM c s : ℝ) + 1 ∧
          (seqM c s : ℝ) + 1 ≤ (2 : ℝ) ^ (K₂ * (s : ℝ) * Real.logb 2 s) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hbound⟩ := prop_growthOfMs hc
  refine ⟨K₁, K₂, hK₁, hK₂, fun s hs ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := hbound s hs
  have hpos : (0 : ℝ) < (seqM c s : ℝ) + 1 := by positivity
  have hrpow : (2 : ℝ) ^ seqA c s = (seqM c s : ℝ) + 1 :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  rw [← hrpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) hlb,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hub⟩

/-- Exponential `2^` growth `seqM c s = 2 ^ Θ(s log₂ s)` for `c > 1`. -/
theorem seqM_growth {c : ℝ} (hc : 1 < c) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ s : ℕ, 2 ≤ s →
        (2 : ℝ) ^ (K₁ * (s : ℝ) * Real.logb 2 s) ≤ (seqM c s : ℝ) ∧
          (seqM c s : ℝ) ≤ (2 : ℝ) ^ (K₂ * (s : ℝ) * Real.logb 2 s) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hbound⟩ := prop_growthOfMs hc
  refine ⟨K₁ / 2, K₂, by positivity, hK₂, fun s hs ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := hbound s hs
  have h3 := three_le_seqM hc s
  have hpos : (0 : ℝ) < (seqM c s : ℝ) + 1 := by positivity
  have hrpow : (2 : ℝ) ^ seqA c s = (seqM c s : ℝ) + 1 :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  have ha2 : 2 ≤ seqA c s := two_le_seqA hc s
  constructor
  · have hhalf : ((seqM c s : ℝ) + 1) / 2 ≤ (seqM c s : ℝ) := by
      have : (1 : ℝ) ≤ (seqM c s : ℝ) := by exact_mod_cast (by omega : 1 ≤ seqM c s)
      linarith
    have hpow_sub : (2 : ℝ) ^ (seqA c s - 1) = ((seqM c s : ℝ) + 1) / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, hrpow]
    have hexp : (K₁ / 2) * (s : ℝ) * Real.logb 2 s ≤ seqA c s - 1 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hpow_sub ▸ hhalf)
  · have hle : (seqM c s : ℝ) ≤ (seqM c s : ℝ) + 1 := by linarith
    exact hle.trans (hrpow ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hub)

/-- Exponential `2^` growth `crudeBoundM s = 2 ^ Θ(s log₂ s)`. -/
theorem crudeBoundM_growth :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ s : ℕ, 2 ≤ s →
        (2 : ℝ) ^ (K₁ * (s : ℝ) * Real.logb 2 s) ≤ (crudeBoundM s : ℝ) ∧
          (crudeBoundM s : ℝ) ≤ (2 : ℝ) ^ (K₂ * (s : ℝ) * Real.logb 2 s) :=
  seqM_growth (by linarith [SimpleGraph.one_lt_abbasiJamshedLambda])

end GrowthOfMs

end Papers.arxiv_2606_02279

