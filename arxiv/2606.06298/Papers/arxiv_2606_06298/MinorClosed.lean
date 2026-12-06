module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Huang, Licheng Zhang, "On the
   maximum number of edges of k-cacti", arXiv:2606.06298, https://arxiv.org/abs/2606.06298.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06298.Defs
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet

/-!
# Minor-Closedness of $k$-Cacti via Cycle Lifting Through Minor Models

This module formalizes Section 3.1 and Figure 1 of Yuanqiu Huang and Licheng Zhang, *On the
maximum number of edges of $k$-cacti* (`arXiv:2606.06298v2`).

## Main declarations

- `Papers.arxiv_2606_06298.repEdge`, `Papers.arxiv_2606_06298.exists_adj_repEdge`,
  `Papers.arxiv_2606_06298.repEdge_mem_edgeSet`, and
  `Papers.arxiv_2606_06298.repEdge_eq_iff`: choosing one representative edge in $G$ between the
  branch sets of every edge of $H$ in an $H$-minor model $B$, and proving injectivity on $E(H)$
  from pairwise disjointness of the branch sets.
- `Papers.arxiv_2606_06298.liftCycle`,
  `Papers.arxiv_2606_06298.repEdge_mem_edges_liftCycle_iff`,
  `Papers.arxiv_2606_06298.liftCycle_injective`,
  `Papers.arxiv_2606_06298.liftCycleThroughEdge`, and
  `Papers.arxiv_2606_06298.liftCycleThroughEdge_injective`: the cycle-lifting construction
  splicing representative cross-branch edges with internal simple paths inside connected branch sets
  to lift every simple cycle of $H$ to a simple cycle of $G$ whose representative-edge trace
  recovers the original cycle's edges.
- `Papers.arxiv_2606_06298.exists_edge_edgeCycleCount_le_of_isMinorModel` and
  `Papers.arxiv_2606_06298.exists_edge_edgeCycleCount_le_of_isMinor`: for every minor
  $H \preceq G$ and every edge $h \in E(H)$ there exists an edge $\widehat h \in E(G)$ satisfying
  $c_H(h) \le c_G(\widehat h)$.
- `Papers.arxiv_2606_06298.IsKCactus.of_isMinor`,
  `Papers.arxiv_2606_06298.isMinorClosedPred_isKCactus`, and
  `Papers.arxiv_2606_06298.isMinorClosed_isKCactus`: the class of finite $k$-cacti is
  minor-closed for every $k \in \mathbb{N}$ (expressed via `SimpleGraph.IsMinorClosedPred` and
  `SimpleGraph.IsMinorClosed`).

## Source correspondence

Corresponds to Section 3.1 of `The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`):
- Proposition 3.1 (`The_density_of_k-cacti_hz.tex:757-763`) and Figure 1
  (`The_density_of_k-cacti_hz.tex:789-841`): `repEdge`, `exists_adj_repEdge`,
  `repEdge_mem_edgeSet`, `repEdge_eq_iff`, `liftCycle`, `repEdge_mem_edges_liftCycle_iff`,
  `liftCycle_injective`, `liftCycleThroughEdge`, `liftCycleThroughEdge_injective`,
  `exists_edge_edgeCycleCount_le_of_isMinorModel`, `exists_edge_edgeCycleCount_le_of_isMinor`.
- Theorem 3.2 (`The_density_of_k-cacti_hz.tex:856-859`): `IsKCactus.of_isMinor`,
  `isMinorClosedPred_isKCactus`, `isMinorClosed_isKCactus`.

## Formalization Notes

None.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2606_06298

open SimpleGraph

/-! ### 1. Representative Edges of a Minor Model -/

private lemma exists_repEdge_endpoints {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {e : Sym2 W} (he : e ∈ H.edgeSet) :
    ∃ p : V × V, G.Adj p.1 p.2 ∧ ∃ x y : W, e = s(x, y) ∧ p.1 ∈ B x ∧ p.2 ∈ B y := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : H.Adj x y := H.mem_edgeSet.mp he
    obtain ⟨u, hu, v, hv, huv⟩ := hB.exists_adj hadj
    exact ⟨(u, v), huv, x, y, rfl, hu, hv⟩

/-- Representative-edge map for a minor model `hB : IsMinorModel H G B`, choosing a fixed edge in
`G` joining the branch sets of the endpoints of `e` whenever `e ∈ H.edgeSet` (and defaulting to
`e.map (fun x ↦ (hB.nonempty x).some)` outside `H.edgeSet`). -/
noncomputable def repEdge {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) (e : Sym2 W) : Sym2 V := by
  classical
  exact if he : e ∈ H.edgeSet then
    let p := (exists_repEdge_endpoints hB he).choose
    s(p.1, p.2)
  else
    e.map fun x ↦ (hB.nonempty x).some

/-- For every edge `H.Adj x y`, `repEdge hB s(x, y)` is an edge `s(u, v)` of `G` with `u ∈ B x`
and `v ∈ B y`. -/
theorem exists_adj_repEdge {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) {x y : W} (hxy : H.Adj x y) :
    ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v ∧ repEdge hB s(x, y) = s(u, v) := by
  classical
  have he : s(x, y) ∈ H.edgeSet := H.mem_edgeSet.mpr hxy
  have hdef : repEdge hB s(x, y) =
      s((exists_repEdge_endpoints hB he).choose.1, (exists_repEdge_endpoints hB he).choose.2) := by
    dsimp only [repEdge]
    split_ifs
    rfl
  obtain ⟨huv, x', y', heq, hu', hv'⟩ := (exists_repEdge_endpoints hB he).choose_spec
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hu', _, hv', huv, hdef⟩
  · exact ⟨_, hv', _, hu', huv.symm, hdef.trans Sym2.eq_swap⟩

/-- Every edge of `H` maps under `repEdge hB` to an edge of `G`. -/
theorem repEdge_mem_edgeSet {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) {e : Sym2 W} (he : e ∈ H.edgeSet) :
    repEdge hB e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨u, _, v, _, huv, heq⟩ := exists_adj_repEdge hB (H.mem_edgeSet.mp he)
    rw [heq]
    exact G.mem_edgeSet.mpr huv

private lemma branch_eq_of_mem_of_mem {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {x y : W} {v : V} (hx : v ∈ B x) (hy : v ∈ B y) :
    x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (hB.disjoint hne) hx hy

/-- No representative edge of `H` has both endpoints inside a single branch set `B z`. -/
private lemma repEdge_not_both_mem_branch {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {e : Sym2 W} (he : e ∈ H.edgeSet) (z : W)
    {a b : V} (hab : repEdge hB e = s(a, b)) (ha : a ∈ B z) (hb : b ∈ B z) : False := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : H.Adj x y := H.mem_edgeSet.mp he
    obtain ⟨u, hu, v, hv, -, hrep⟩ := exists_adj_repEdge hB hxy
    rcases Sym2.eq_iff.mp (hrep.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hxz : x = z := branch_eq_of_mem_of_mem hB hu ha
      have hyz : y = z := branch_eq_of_mem_of_mem hB hv hb
      exact hxy.ne (hxz.trans hyz.symm)
    · have hxz : x = z := branch_eq_of_mem_of_mem hB hu hb
      have hyz : y = z := branch_eq_of_mem_of_mem hB hv ha
      exact hxy.ne (hxz.trans hyz.symm)

/-- Because the branch sets of `B` are pairwise disjoint, `repEdge hB` is injective on
`H.edgeSet`: two edges of `H` have the same representative edge in `G` if and only if they are
equal. -/
theorem repEdge_eq_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) {e₁ e₂ : Sym2 W} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet) :
    repEdge hB e₁ = repEdge hB e₂ ↔ e₁ = e₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      obtain ⟨u₁, hu₁, v₁, hv₁, -, hr₁⟩ := exists_adj_repEdge hB (H.mem_edgeSet.mp he₁)
      obtain ⟨u₂, hu₂, v₂, hv₂, -, hr₂⟩ := exists_adj_repEdge hB (H.mem_edgeSet.mp he₂)
      have heq : s(u₁, v₁) = s(u₂, v₂) := hr₁.symm.trans (h.trans hr₂)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [branch_eq_of_mem_of_mem hB hu₁ hu₂, branch_eq_of_mem_of_mem hB hv₁ hv₂]
      · rw [branch_eq_of_mem_of_mem hB hu₁ hv₂, branch_eq_of_mem_of_mem hB hv₁ hu₂]
        exact Sym2.eq_swap

/-! ### 2. Branch-Set Simple Paths and Cycle Lifting -/

/-- Inside any connected branch set `B x`, any two vertices `a, b ∈ B x` are joined in `G` by a
simple path whose support lies entirely in `B x` (possibly of length `0` when `a = b`). -/
private lemma exists_branch_isPath {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) (x : W) {a b : V} (ha : a ∈ B x) (hb : b ∈ B x) :
    ∃ r : G.Walk a b, r.IsPath ∧ (∀ z ∈ r.support, z ∈ B x) ∧
      ∀ f ∈ r.edges, ∃ c ∈ B x, ∃ d ∈ B x, f = s(c, d) := by
  classical
  obtain ⟨w₀⟩ := (hB.connected x).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let p₀ : (G.induce (B x)).Path ⟨a, ha⟩ ⟨b, hb⟩ := w₀.toPath
  let emb : G.induce (B x) ↪g G := Embedding.induce (B x)
  let r := p₀.1.map emb.toHom
  have hr_path : r.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact p₀.2.support_nodup.map emb.injective
  have hr_supp : ∀ z ∈ r.support, z ∈ B x := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact u.2
  have hr_edges : ∀ f ∈ r.edges, ∃ c ∈ B x, ∃ d ∈ B x, f = s(c, d) := by
    intro f hf
    rw [Walk.edges_map, List.mem_map] at hf
    obtain ⟨eB, -, rfl⟩ := hf
    induction eB using Sym2.ind with
    | _ c d => exact ⟨c.1, c.2, d.1, d.2, rfl⟩
  exact ⟨r, hr_path, hr_supp, hr_edges⟩

/-- Appending two simple paths across an edge `G.Adj b c` whose vertex supports are disjoint
produces a simple path. -/
private lemma isPath_append_cons_of_disjoint {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {r₁ : G.Walk a b} {q' : G.Walk c d} (hr₁ : r₁.IsPath) (hq' : q'.IsPath) (hbc : G.Adj b c)
    (hdisj : ∀ z, z ∈ r₁.support → z ∈ q'.support → False) :
    (r₁.append (Walk.cons hbc q')).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
  refine ⟨hr₁.support_nodup, hq'.support_nodup, ?_⟩
  intro z hz₁ z' hz₂ hzeq
  exact hdisj z hz₁ (hzeq ▸ hz₂)

/-- Lifting a simple path `p : H.Walk y x` (`p.IsPath`) in `H` to a simple path `q : G.Walk v u` in
`G` from any prescribed start vertex `v ∈ B y` to any prescribed end vertex `u ∈ B x`, using the
representative edges `repEdge hB` between consecutive branch sets and internal simple paths inside
each branch set. -/
private lemma exists_lift_isPath {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {y x : W} (p : H.Walk y x) (hp : p.IsPath)
    {v u : V} (hv : v ∈ B y) (hu : u ∈ B x) :
    ∃ q : G.Walk v u,
      q.IsPath ∧
      (∀ z ∈ q.support, ∃ w ∈ p.support, z ∈ B w) ∧
      (∀ e ∈ p.edges, repEdge hB e ∈ q.edges) ∧
      (∀ f ∈ q.edges,
        (∃ e ∈ p.edges, f = repEdge hB e) ∨
        (∃ w ∈ p.support, ∃ c ∈ B w, ∃ d ∈ B w, f = s(c, d))) := by
  induction p generalizing v u with
  | @nil y₀ =>
    obtain ⟨r, hr_path, hr_supp, hr_edges⟩ := exists_branch_isPath hB y₀ hv hu
    refine ⟨r, hr_path, ?_, ?_, ?_⟩
    · intro z hz
      exact ⟨y₀, Walk.start_mem_support .nil, hr_supp z hz⟩
    · intro e he
      cases he
    · intro f hf
      obtain ⟨c, hc, d, hd, rfl⟩ := hr_edges f hf
      exact Or.inr ⟨y₀, Walk.start_mem_support .nil, c, hc, d, hd, rfl⟩
  | @cons y₁ y₂ x hadj p' ih =>
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hp', hy₁_not⟩
    obtain ⟨u₁, hu₁, v₂, hv₂, huv₁₂, hrep₁₂⟩ := exists_adj_repEdge hB hadj
    obtain ⟨r₁, hr₁_path, hr₁_supp, hr₁_edges⟩ := exists_branch_isPath hB y₁ hv hu₁
    obtain ⟨q', hq'_path, hq'_supp, hq'_rep, hq'_edges⟩ := ih hp' hv₂ hu
    let q : G.Walk v u := r₁.append (Walk.cons huv₁₂ q')
    have hdisj : ∀ z, z ∈ r₁.support → z ∈ q'.support → False := by
      intro z hzr hzq
      have hzy₁ : z ∈ B y₁ := hr₁_supp z hzr
      obtain ⟨w, hwp', hzw⟩ := hq'_supp z hzq
      have hy₁w : y₁ = w := branch_eq_of_mem_of_mem hB hzy₁ hzw
      exact hy₁_not (hy₁w ▸ hwp')
    have hq_path : q.IsPath := isPath_append_cons_of_disjoint hr₁_path hq'_path huv₁₂ hdisj
    refine ⟨q, hq_path, ?_, ?_, ?_⟩
    · intro z hz
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hz
      rcases hz with hzr | hzq
      · exact ⟨y₁, Walk.start_mem_support _, hr₁_supp z hzr⟩
      · obtain ⟨w, hwp', hzw⟩ := hq'_supp z hzq
        exact ⟨w, List.mem_cons_of_mem y₁ hwp', hzw⟩
    · intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
      rcases he with rfl | hep'
      · exact Or.inr (Or.inl hrep₁₂)
      · exact Or.inr (Or.inr (hq'_rep e hep'))
    · intro f hf
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hf
      rcases hf with hfr₁ | rfl | hfq'
      · obtain ⟨c, hc, d, hd, rfl⟩ := hr₁_edges f hfr₁
        exact Or.inr ⟨y₁, Walk.start_mem_support _, c, hc, d, hd, rfl⟩
      · exact Or.inl ⟨s(y₁, y₂), List.mem_cons_self, hrep₁₂.symm⟩
      · rcases hq'_edges f hfq' with ⟨e, hep', rfl⟩ | ⟨w, hwp', c, hc, d, hd, rfl⟩
        · exact Or.inl ⟨e, List.mem_cons_of_mem _ hep', rfl⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem y₁ hwp', c, hc, d, hd, rfl⟩

/-- Lifting any simple cycle walk `c : H.Walk x₀ x₀` (`hc : c.IsCycle`) through a minor model
`hB : IsMinorModel H G B` produces a simple cycle `γ' : SimpleCycle G` whose representative-edge
trace recovers `c.edges`: for every `e ∈ H.edgeSet`, `repEdge hB e ∈ γ'.edges ↔ e ∈ c.edges`. -/
private lemma exists_lifted_simpleCycle {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) (γ : SimpleCycle H) :
    ∃ γ' : SimpleCycle G, ∀ e ∈ H.edgeSet, repEdge hB e ∈ γ'.edges ↔ e ∈ γ.edges := by
  obtain ⟨x₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ y₀ _ hadj₀ p =>
    rcases (Walk.cons_isCycle_iff p hadj₀).mp hc with ⟨hp, hnot_e₀⟩
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hrep₀⟩ := exists_adj_repEdge hB hadj₀
    obtain ⟨q, hq_path, -, hq_rep, hq_edges⟩ := exists_lift_isPath hB p hp hv₀ hu₀
    have hnot_rep₀ : s(u₀, v₀) ∉ q.edges := by
      intro hmem
      rcases hq_edges s(u₀, v₀) hmem with ⟨e, hep, he_eq⟩ | ⟨w, -, c', hc', d', hd', hcd⟩
      · have heH : e ∈ H.edgeSet := p.edges_subset_edgeSet hep
        have he0H : s(x₀, y₀) ∈ H.edgeSet := H.mem_edgeSet.mpr hadj₀
        have heq_e : s(x₀, y₀) = e :=
          (repEdge_eq_iff hB he0H heH).mp (hrep₀.trans he_eq)
        exact hnot_e₀ (heq_e ▸ hep)
      · exact repEdge_not_both_mem_branch hB (H.mem_edgeSet.mpr hadj₀) w
          (hrep₀.trans hcd) hc' hd'
    let cG : G.Walk u₀ u₀ := Walk.cons huv₀ q
    have hcG : cG.IsCycle := (Walk.cons_isCycle_iff q huv₀).mpr ⟨hq_path, hnot_rep₀⟩
    refine ⟨SimpleCycle.ofWalk cG hcG, fun e heH ↦ ?_⟩
    rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
      Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro (hhead | htail)
      · left
        exact (repEdge_eq_iff hB heH (H.mem_edgeSet.mpr hadj₀)).mp (hhead.trans hrep₀.symm)
      · right
        rcases hq_edges (repEdge hB e) htail with
          ⟨e', he'p, hrep_eq⟩ | ⟨w, -, c', hc', d', hd', hcd⟩
        · have he'H : e' ∈ H.edgeSet := p.edges_subset_edgeSet he'p
          have heq_ee' : e = e' := (repEdge_eq_iff hB heH he'H).mp hrep_eq
          exact heq_ee' ▸ he'p
        · exact (repEdge_not_both_mem_branch hB heH w hcd hc' hd').elim
    · rintro (rfl | hep)
      · exact Or.inl hrep₀
      · exact Or.inr (hq_rep e hep)

/-- Cycle-lifting map through a minor model `hB : IsMinorModel H G B`: lifts each unoriented
simple cycle `γ : SimpleCycle H` to an unoriented simple cycle `liftCycle hB γ : SimpleCycle G` by
replacing edges of `γ` with their representative cross-branch edges `repEdge hB` and connecting
incident endpoints inside each branch set by a simple path. -/
noncomputable def liftCycle {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) (γ : SimpleCycle H) : SimpleCycle G :=
  (exists_lifted_simpleCycle hB γ).choose

/-- For every edge `e ∈ H.edgeSet` and every simple cycle `γ : SimpleCycle H`, the representative
edge `repEdge hB e` belongs to `(liftCycle hB γ).edges` if and only if `e ∈ γ.edges`. -/
theorem repEdge_mem_edges_liftCycle_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) (γ : SimpleCycle H) {e : Sym2 W}
    (he : e ∈ H.edgeSet) :
    repEdge hB e ∈ (liftCycle hB γ).edges ↔ e ∈ γ.edges :=
  (exists_lifted_simpleCycle hB γ).choose_spec e he

/-- Distinct simple cycles of `H` lift to distinct simple cycles of `G` under `liftCycle hB`. -/
theorem liftCycle_injective {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) :
    Function.Injective (liftCycle hB) := by
  intro γ₁ γ₂ h_eq
  apply SimpleCycle.ext
  ext e
  constructor
  · intro he₁
    have heH : e ∈ H.edgeSet := γ₁.edges_subset_edgeSet he₁
    exact (repEdge_mem_edges_liftCycle_iff hB γ₂ heH).mp
      (h_eq ▸ (repEdge_mem_edges_liftCycle_iff hB γ₁ heH).mpr he₁)
  · intro he₂
    have heH : e ∈ H.edgeSet := γ₂.edges_subset_edgeSet he₂
    exact (repEdge_mem_edges_liftCycle_iff hB γ₁ heH).mp
      (h_eq.symm ▸ (repEdge_mem_edges_liftCycle_iff hB γ₂ heH).mpr he₂)

/-- Restriction of `liftCycle hB` to simple cycles containing a fixed edge `h ∈ H.edgeSet`, taking
values in simple cycles of `G` containing `repEdge hB h`. -/
noncomputable def liftCycleThroughEdge {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {h : Sym2 W} (hh : h ∈ H.edgeSet)
    (γ : {γ : SimpleCycle H // h ∈ γ.edges}) :
    {γ' : SimpleCycle G // repEdge hB h ∈ γ'.edges} :=
  ⟨liftCycle hB γ.1, (repEdge_mem_edges_liftCycle_iff hB γ.1 hh).mpr γ.2⟩

/-- The restricted cycle-lifting map `liftCycleThroughEdge hB hh` is injective. -/
theorem liftCycleThroughEdge_injective {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {h : Sym2 W} (hh : h ∈ H.edgeSet) :
    Function.Injective (liftCycleThroughEdge hB hh) := by
  intro γ₁ γ₂ h_eq
  exact Subtype.ext (liftCycle_injective hB (congrArg Subtype.val h_eq))

/-! ### 3. Edge Cycle Multiplicity Under Minors and Minor-Closedness of $k$-Cacti -/

/-- Given a minor model `hB : IsMinorModel H G B` between finite simple graphs `H` and `G`, for
every edge `h ∈ H.edgeSet` its representative edge `gh = repEdge hB h ∈ G.edgeSet` satisfies
`edgeCycleCount H h ≤ edgeCycleCount G gh`. -/
theorem exists_edge_edgeCycleCount_le_of_isMinorModel {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : SimpleGraph.IsMinorModel H G B) {h : Sym2 W} (hh : h ∈ H.edgeSet) :
    ∃ gh ∈ G.edgeSet, edgeCycleCount H h ≤ edgeCycleCount G gh := by
  classical
  refine ⟨repEdge hB h, repEdge_mem_edgeSet hB hh, ?_⟩
  rw [SimpleGraph.edgeCycleCount_def, SimpleGraph.edgeCycleCount_def]
  refine Finset.card_le_card_of_injOn (liftCycle hB) ?_ ?_
  · intro γ hγ
    have hhγ : h ∈ γ.edges := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_filter.mpr
      ⟨G.mem_allSimpleCycles _, (repEdge_mem_edges_liftCycle_iff hB γ hh).mpr hhγ⟩
  · intro γ₁ _ γ₂ _ h_eq
    exact liftCycle_injective hB h_eq

/-- If `H` is a minor of `G` (`SimpleGraph.IsMinor H G`), then for every edge `h ∈ H.edgeSet`
there exists an edge `gh ∈ G.edgeSet` with `edgeCycleCount H h ≤ edgeCycleCount G gh`. -/
theorem exists_edge_edgeCycleCount_le_of_isMinor {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hHG : SimpleGraph.IsMinor H G)
    {h : Sym2 W} (hh : h ∈ H.edgeSet) :
    ∃ gh ∈ G.edgeSet, edgeCycleCount H h ≤ edgeCycleCount G gh := by
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hHG
  exact exists_edge_edgeCycleCount_le_of_isMinorModel hB hh

/-- If `G` is a finite `k`-cactus and `H` is a minor of `G`, then `H` is a `k`-cactus. -/
theorem IsKCactus.of_isMinor {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (hG : IsKCactus G k) (hHG : SimpleGraph.IsMinor H G) :
    IsKCactus H k := by
  rw [isKCactus_iff] at hG ⊢
  intro h hh
  obtain ⟨gh, hgh, hle⟩ := exists_edge_edgeCycleCount_le_of_isMinor hHG hh
  exact hle.trans (hG gh hgh)

/-- For every `k : ℕ`, the universe-`u` predicate of finite `k`-cacti is minor-closed in the
sense of `SimpleGraph.IsMinorClosedPred`. -/
theorem isMinorClosedPred_isKCactus (k : ℕ) :
    SimpleGraph.IsMinorClosedPred
      (fun {V : Type u} (G : SimpleGraph V) ↦ ∀ [Fintype V], IsKCactus G k) := by
  intro Y X _ _ H G hG hHG _
  let _ : Fintype X := Fintype.ofFinite X
  exact hG.of_isMinor hHG

/-- For every `k : ℕ`, the class of `Fin n`-indexed `k`-cacti is minor-closed in the sense of
`SimpleGraph.IsMinorClosed`. -/
theorem isMinorClosed_isKCactus (k : ℕ) :
    SimpleGraph.IsMinorClosed
      {G : Σ n : ℕ, SimpleGraph (Fin n) | IsKCactus G.2 k} := by
  rw [SimpleGraph.isMinorClosed_iff]
  intro G H hH hGH
  exact hH.of_isMinor hGH

end Papers.arxiv_2606_06298
