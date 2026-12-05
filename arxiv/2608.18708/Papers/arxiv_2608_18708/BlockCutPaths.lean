module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18708.GraphPartitioning

import TauCeti.Combinatorics.Network.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Paths


/-!
# Block-Cut Tree Path Localization for Directed and Acyclic Flows

This module develops block-cut tree path localization on top of
`Papers.arxiv_2608_18708.GraphPartitioning`:

1. **Block-cut path intervals**: `blocksBetween`, symmetry/endpoint membership lemmas, and the
   general acyclic forest separation lemma `exists_adj_mem_support_of_isAcyclic_notMem_support`.
2. **Simple dipath arc localization**: `mem_blocksBetween_of_mem_arrows_isPath` and
   `exists_isBlock_mem_blocksBetween_of_mem_arrows_isPath`, showing that every arc of a simple
   dipath from `s ∈ Bs` to `t ∈ Bt` lies in a block on the `Bs`–`Bt` path in the block-cut tree.
3. **Acyclic feasible flow localization**: `exists_commodity_isPath_of_pos_of_isAcyclic` and
   `exists_commodity_path_blocks_of_pos_of_isAcyclic`, decomposing acyclic origin-aggregated
   feasible flows via `TauCeti.PathCycleDecomposition` to localize every positive-flow arc to the
   block-cut path of an active commodity.

## Main declarations

- `Papers.arxiv_2608_18708.blocksBetween`,
  `Papers.arxiv_2608_18708.exists_adj_mem_support_of_isAcyclic_notMem_support`,
  `Papers.arxiv_2608_18708.exists_adj_forall_mem_support_of_isAcyclic_notMem_support`,
  `Papers.arxiv_2608_18708.mem_blocksBetween_of_mem_arrows_isPath`,
  `Papers.arxiv_2608_18708.exists_isBlock_mem_blocksBetween_of_mem_arrows_isPath`,
  `Papers.arxiv_2608_18708.exists_commodity_isPath_of_pos_of_isAcyclic`,
  `Papers.arxiv_2608_18708.exists_commodity_path_blocks_of_pos_of_isAcyclic`.

## Source correspondence

Corresponds to `arXiv:2608.18708`:
- `tightening.tex`: block-cut path localization for `\label{cor:fix-vars-outside-blocks-path}`
  and `\label{prop:tightened-flow-bounds}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18708

open Set TauCeti

section BlockCutLocalization
variable {V : Type*}

/-- The set of blocks of `G` lying on a simple path from `Bs` to `Bt` in `G.blockCutGraph`
(`\mathcal{B}_k` in `tightening.tex:189-191`). -/
def blocksBetween (G : SimpleGraph V) (Bs Bt : G.BlockVertex) : Set G.BlockVertex :=
  {B | ∃ q : G.blockCutGraph.Walk (.inl Bs) (.inl Bt),
    q.IsPath ∧ (.inl B : G.BlockCutVertex) ∈ q.support}

/-- Definitional unfolding of `blocksBetween`. -/
lemma blocksBetween_def (G : SimpleGraph V) (Bs Bt : G.BlockVertex) :
    blocksBetween G Bs Bt =
      {B | ∃ q : G.blockCutGraph.Walk (.inl Bs) (.inl Bt),
        q.IsPath ∧ (.inl B : G.BlockCutVertex) ∈ q.support} := by
  rw [blocksBetween]

/-- Membership characterization of `blocksBetween`. -/
@[simp, grind =] lemma mem_blocksBetween_iff {G : SimpleGraph V} {Bs Bt B : G.BlockVertex} :
    B ∈ blocksBetween G Bs Bt ↔
      ∃ q : G.blockCutGraph.Walk (.inl Bs) (.inl Bt),
        q.IsPath ∧ (.inl B : G.BlockCutVertex) ∈ q.support := by
  rw [blocksBetween_def, Set.mem_ofPred_eq]

/-- When `Bs` and `Bt` are reachable in `G.blockCutGraph`, `Bs ∈ blocksBetween G Bs Bt`. -/
theorem left_mem_blocksBetween_of_reachable {G : SimpleGraph V} {Bs Bt : G.BlockVertex}
    (h : G.blockCutGraph.Reachable (.inl Bs) (.inl Bt)) : Bs ∈ blocksBetween G Bs Bt := by
  obtain ⟨q, hq⟩ := h.exists_isPath
  exact mem_blocksBetween_iff.mpr ⟨q, hq, q.start_mem_support⟩

/-- When `Bs` and `Bt` are reachable in `G.blockCutGraph`, `Bt ∈ blocksBetween G Bs Bt`. -/
theorem right_mem_blocksBetween_of_reachable {G : SimpleGraph V} {Bs Bt : G.BlockVertex}
    (h : G.blockCutGraph.Reachable (.inl Bs) (.inl Bt)) : Bt ∈ blocksBetween G Bs Bt := by
  obtain ⟨q, hq⟩ := h.exists_isPath
  exact mem_blocksBetween_iff.mpr ⟨q, hq, q.end_mem_support⟩

/-- Symmetry of `blocksBetween` in its endpoint blocks. -/
theorem mem_blocksBetween_comm {G : SimpleGraph V} {Bs Bt B : G.BlockVertex} :
    B ∈ blocksBetween G Bs Bt ↔ B ∈ blocksBetween G Bt Bs := by
  simp only [mem_blocksBetween_iff]
  constructor <;> rintro ⟨q, hq, hB⟩ <;> exact ⟨q.reverse, hq.reverse, by simpa using hB⟩

/-- The blocks between `B` and itself form the singleton `{B}`. -/
@[simp] theorem blocksBetween_self {G : SimpleGraph V} (B : G.BlockVertex) :
    blocksBetween G B B = {B} := by
  ext C
  simp only [mem_blocksBetween_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, hC⟩
    obtain rfl : q = SimpleGraph.Walk.nil := (SimpleGraph.Walk.isPath_iff_nil.mp hq).eq_nil
    simpa using hC
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- **General acyclic forest separation lemma**: in an acyclic graph `H`, if `p₁ : H.Walk a x`,
`p₂ : H.Walk x b`, and `q : H.Walk a b` are simple paths such that `x ∉ q.support`, then `x` has
a neighbor `z` lying on both `p₁` and `p₂` (in fact `z = p₁.penultimate = p₂.snd`). -/
theorem exists_adj_mem_support_of_isAcyclic_notMem_support {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) {a b x : W} {p₁ : H.Walk a x} {p₂ : H.Walk x b} {q : H.Walk a b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hq : q.IsPath) (hxq : x ∉ q.support) :
    ∃ z : W, H.Adj x z ∧ z ∈ p₁.support ∧ z ∈ p₂.support := by
  classical
  have hxa : x ≠ a := fun h ↦ hxq (h ▸ q.start_mem_support)
  have hxb : x ≠ b := fun h ↦ hxq (h ▸ q.end_mem_support)
  have hnot_path : ¬(p₁.append p₂).IsPath := by
    intro hp₁₂
    have heq : p₁.append p₂ = q :=
      Subtype.mk.inj (hH.subsingleton_path a b |>.elim ⟨_, hp₁₂⟩ ⟨_, hq⟩)
    apply hxq
    rw [← heq, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ p₁.end_mem_support
  rw [SimpleGraph.Walk.isPath_append, not_and, not_and] at hnot_path
  have hnot_disj := hnot_path hp₁ hp₂.tail
  simp only [List.disjoint_left, not_forall, not_not] at hnot_disj
  obtain ⟨y, hy₁, hy₂⟩ := hnot_disj
  have hy₂_supp : y ∈ p₂.support := List.mem_of_mem_tail hy₂
  have hyx : y ≠ x := fun h ↦ hp₂.start_notMem_tail_support (h ▸ hy₂)
  let r₁ : H.Walk x y := p₁.reverse.takeUntil y (by simpa using hy₁)
  let r₂ : H.Walk x y := p₂.takeUntil y hy₂_supp
  have hr₁ : r₁.IsPath := hp₁.reverse.takeUntil _
  have hr₂ : r₂.IsPath := hp₂.takeUntil _
  have hr_eq : r₁ = r₂ := Subtype.mk.inj (hH.subsingleton_path x y |>.elim ⟨_, hr₁⟩ ⟨_, hr₂⟩)
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hxb
  refine ⟨p₂.snd, p₂.adj_snd hnil₂, ?_, p₂.getVert_mem_support 1⟩
  have hsnd : p₂.snd = p₁.reverse.snd := by
    calc
      p₂.snd = r₂.snd := (SimpleGraph.Walk.snd_takeUntil hyx p₂ hy₂_supp).symm
      _ = r₁.snd := congrArg SimpleGraph.Walk.snd hr_eq.symm
      _ = p₁.reverse.snd := SimpleGraph.Walk.snd_takeUntil hyx p₁.reverse (by simpa using hy₁)
  rw [hsnd, SimpleGraph.Walk.snd_reverse]
  exact p₁.getVert_mem_support (p₁.length - 1)

/-- Reachable `∀`-path formulation of `exists_adj_mem_support_of_isAcyclic_notMem_support`. -/
theorem exists_adj_forall_mem_support_of_isAcyclic_notMem_support {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) {a b x : W} {q : H.Walk a b} (hq : q.IsPath) (hxq : x ∉ q.support)
    (hax : H.Reachable a x) (hxb : H.Reachable x b) :
    ∃ z : W, H.Adj x z ∧
      ∀ (p₁ : H.Walk a x) (p₂ : H.Walk x b), p₁.IsPath → p₂.IsPath →
        z ∈ p₁.support ∧ z ∈ p₂.support := by
  obtain ⟨p₁, hp₁⟩ := hax.exists_isPath
  obtain ⟨p₂, hp₂⟩ := hxb.exists_isPath
  obtain ⟨z, hadj, hz₁, hz₂⟩ :=
    exists_adj_mem_support_of_isAcyclic_notMem_support hH hp₁ hp₂ hq hxq
  refine ⟨z, hadj, fun p₁' p₂' hp₁' hp₂' ↦ ?_⟩
  have h₁ : p₁' = p₁ := Subtype.mk.inj (hH.subsingleton_path a x |>.elim ⟨_, hp₁'⟩ ⟨_, hp₁⟩)
  have h₂ : p₂' = p₂ := Subtype.mk.inj (hH.subsingleton_path x b |>.elim ⟨_, hp₂'⟩ ⟨_, hp₂⟩)
  exact ⟨h₁ ▸ hz₁, h₂ ▸ hz₂⟩

/-- **Block-cut tree arc localization**: if a simple directed path `p : ArrowWalk G.AdjHom s t`
traverses an arc `(u, v)` whose endpoints lie in a block `B`, while `s ∈ Bs` and `t ∈ Bt`, then
`B` lies on the unique path from `Bs` to `Bt` in `G.toSimpleGraphInclusive.blockCutGraph`. -/
theorem mem_blocksBetween_of_mem_arrows_isPath [Finite V] {G : Digraph V} {s t u v : V}
    {p : ArrowWalk G.AdjHom s t} (hp : p.IsPath) {e : G.AdjHom u v}
    (he : ⟨u, v, e⟩ ∈ p.arrows) {Bs Bt B : G.toSimpleGraphInclusive.BlockVertex}
    (hs : s ∈ (Bs : Set V)) (ht : t ∈ (Bt : Set V))
    (huB : u ∈ (B : Set V)) (hvB : v ∈ (B : Set V)) :
    B ∈ blocksBetween G.toSimpleGraphInclusive Bs Bt := by
  classical
  let H := G.toSimpleGraphInclusive
  let pG := arrowWalkToSimpleGraphWalk p hp
  have hpG : pG.IsPath := isPath_arrowWalkToSimpleGraphWalk p hp
  have hu_supp : u ∈ pG.support := by
    rw [support_arrowWalkToSimpleGraphWalk p hp]
    exact ArrowWalk.source_mem_vertices_of_mem_arrows p he
  have hv_supp : v ∈ pG.support := by
    rw [support_arrowWalkToSimpleGraphWalk p hp, ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) he)
  have hsu : H.Reachable s u := pG.reachable_of_mem_support pG.start_mem_support hu_supp
  have hvt : H.Reachable v t := pG.reachable_of_mem_support hv_supp pG.end_mem_support
  have hst : H.Reachable s t := pG.reachable
  obtain ⟨q, hq⟩ := (hst.blockCutGraph_reachable_block_block Bs Bt hs ht).exists_isPath
  by_cases hBq : (.inl B : H.BlockCutVertex) ∈ q.support
  · exact mem_blocksBetween_iff.mpr ⟨q, hq, hBq⟩
  · obtain ⟨p₁, hp₁⟩ := (hsu.blockCutGraph_reachable_block_block Bs B hs huB).exists_isPath
    obtain ⟨p₂, hp₂⟩ := (hvt.blockCutGraph_reachable_block_block B Bt hvB ht).exists_isPath
    obtain ⟨z, hadj, hz₁, hz₂⟩ :=
      exists_adj_mem_support_of_isAcyclic_notMem_support H.blockCutGraph_isAcyclic hp₁ hp₂ hq hBq
    obtain ⟨c, rfl, -⟩ := (H.mem_neighborSet_blockCutGraph_block_iff B z).mp hadj
    obtain ⟨pL, pR, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
    have hp_comp : (pL.comp (((ArrowWalk.nil u).cons e).comp pR)).IsPath := hp_eq ▸ hp
    have hpL : pL.IsPath := hp_comp.of_comp_left
    have hpR : pR.IsPath := hp_comp.of_comp_right.of_comp_right
    have hdisj : pL.vertices.Disjoint pR.vertices := by
      have hnd : (pL.comp (((ArrowWalk.nil u).cons e).comp pR)).vertices.Nodup :=
        (ArrowWalk.isPath_def _).mp hp_comp
      rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, ← List.singleton_append,
        ← List.append_assoc, @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ pL,
        List.nodup_append] at hnd
      exact fun x hx₁ hx₂ ↦ hnd.2.2 x hx₁ x hx₂ rfl
    by_cases hcpL : (c : V) ∈ pL.vertices
    · have hcpR : (c : V) ∉ pR.vertices := fun h ↦ hdisj hcpL h
      have hcv : v ≠ (c : V) := fun h ↦
        hcpR (h ▸ @Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ pR)
      have hct : t ≠ (c : V) := fun h ↦
        hcpR (h ▸ @Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ pR)
      have hcr_undir : (c : V) ∉ (arrowWalkToSimpleGraphWalk pR hpR).support := by
        rwa [support_arrowWalkToSimpleGraphWalk pR hpR]
      obtain ⟨q₂, hq₂, hcq₂⟩ :=
        (H.exists_isPath_notMem_support_blockCutGraph_iff B Bt c hvB ht hcv hct).mpr
          ⟨arrowWalkToSimpleGraphWalk pR hpR, isPath_arrowWalkToSimpleGraphWalk pR hpR, hcr_undir⟩
      have hq₂_eq : q₂ = p₂ :=
        Subtype.mk.inj (H.blockCutGraph_isAcyclic.subsingleton_path (.inl B) (.inl Bt) |>.elim
          ⟨_, hq₂⟩ ⟨_, hp₂⟩)
      exact False.elim (hcq₂ (hq₂_eq ▸ hz₂))
    · have hcs : s ≠ (c : V) := fun h ↦
        hcpL (h ▸ @Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ pL)
      have hcu : u ≠ (c : V) := fun h ↦
        hcpL (h ▸ @Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ pL)
      have hcl_undir : (c : V) ∉ (arrowWalkToSimpleGraphWalk pL hpL).support := by
        rwa [support_arrowWalkToSimpleGraphWalk pL hpL]
      obtain ⟨q₁, hq₁, hcq₁⟩ :=
        (H.exists_isPath_notMem_support_blockCutGraph_iff Bs B c hs huB hcs hcu).mpr
          ⟨arrowWalkToSimpleGraphWalk pL hpL, isPath_arrowWalkToSimpleGraphWalk pL hpL, hcl_undir⟩
      have hq₁_eq : q₁ = p₁ :=
        Subtype.mk.inj (H.blockCutGraph_isAcyclic.subsingleton_path (.inl Bs) (.inl B) |>.elim
          ⟨_, hq₁⟩ ⟨_, hp₁⟩)
      exact False.elim (hcq₁ (hq₁_eq ▸ hz₁))

/-- Variant of `mem_blocksBetween_of_mem_arrows_isPath` obtaining the unique block containing
the endpoints of the traversed arc `(u, v)`. -/
theorem exists_isBlock_mem_blocksBetween_of_mem_arrows_isPath [Finite V] {G : Digraph V}
    {s t u v : V} {p : ArrowWalk G.AdjHom s t} (hp : p.IsPath) {e : G.AdjHom u v}
    (he : ⟨u, v, e⟩ ∈ p.arrows) {Bs Bt : G.toSimpleGraphInclusive.BlockVertex}
    (hs : s ∈ (Bs : Set V)) (ht : t ∈ (Bt : Set V)) :
    ∃ B ∈ blocksBetween G.toSimpleGraphInclusive Bs Bt, u ∈ (B : Set V) ∧ v ∈ (B : Set V) := by
  classical
  have huv : u ≠ v := by
    obtain ⟨pL, pR, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
    intro heq
    have hnd : (pL.comp (((ArrowWalk.nil u).cons e).comp pR)).vertices.Nodup :=
      (ArrowWalk.isPath_def _).mp hp
    rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, ← List.singleton_append,
      ← List.append_assoc, @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ pL,
      List.nodup_append] at hnd
    exact hnd.2.2 _ (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ pL)
      _ (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ pR) heq
  obtain ⟨B, ⟨hB, huvB⟩, -⟩ :=
    (toSimpleGraphInclusive_adj_of_adj e.down huv).existsUnique_isBlock_superset_pair
  have huB : u ∈ B := huvB (by simp)
  have hvB : v ∈ B := huvB (by simp)
  exact ⟨⟨B, hB⟩, mem_blocksBetween_of_mem_arrows_isPath hp he hs ht huB hvB, huB, hvB⟩

/-- In any feasible flow whose origin-`s` component `toAssignment N.graph (x s)` is acyclic, every
arc carrying strictly positive flow `0 < x s a` lies on a simple directed path from `s` to the
destination `k.1.2` of some active commodity `k ∈ N.commodities` with `k.1.1 = s` and `0 < d k`.
-/
theorem exists_commodity_isPath_of_pos_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {N : TrafficNetwork V} {d : ↥N.commodities → ℝ}
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ} (hf : IsFeasibleFlow N d f x)
    (hd : ∀ k, 0 ≤ d k) {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {a : Arc N.graph} (ha : 0 < x s a) :
    ∃ (k : ↥N.commodities) (p : ArrowWalk N.graph.AdjHom s.1 k.1.2),
      k.1.1 = s.1 ∧ 0 < d k ∧ p.IsPath ∧ ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.arrows := by
  classical
  let g := toAssignment N.graph (x s)
  have hg₀ : 0 ≤ g := nonneg_toAssignment_iff.mpr (hf.comFlow_nonneg s)
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition hg₀
  have hpathEq : D.pathAssignment = g := D.pathAssignment_eq_of_isAcyclic hacyc
  have hpos_sum :
      0 < (D.paths.map (fun pw ↦ pw.assignment (⟨a.2⟩ : N.graph.AdjHom a.1.1 a.1.2))).sum := by
    have h1 : g (⟨a.2⟩ : N.graph.AdjHom a.1.1 a.1.2) = x s a := toAssignment_apply N.graph (x s) _
    rw [← hpathEq, D.pathAssignment_def] at h1
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def] at h1
    exact h1 ▸ ha
  obtain ⟨pw, hpw_mem, hpw_arrow⟩ :
      ∃ pw ∈ D.paths, ⟨a.1.1, a.1.2, (⟨a.2⟩ : N.graph.AdjHom a.1.1 a.1.2)⟩ ∈ pw.walk.arrows := by
    by_contra hnone
    push Not at hnone
    have hzero :
        (D.paths.map (fun pw ↦ pw.assignment (⟨a.2⟩ : N.graph.AdjHom a.1.1 a.1.2))).sum = 0 := by
      apply List.sum_eq_zero
      intro r hr
      rw [List.mem_map] at hr
      obtain ⟨pw, hpw, rfl⟩ := hr
      rw [WeightedWalk.assignment_def]
      exact walkAssignment_eq_zero_of_notMem pw.walk pw.weight (hnone pw hpw)
    linarith
  have hsrc : pw.source = s.1 := by
    by_contra hne
    have hneg := D.excessAt_source_neg pw hpw_mem
    rw [hf.excessAt_eq_neg_netDemand s pw.source] at hneg
    have hnonpos := netDemand_nonpos_of_ne N hd hne
    linarith
  have hpos_tgt : 0 < ∑ k : ↥N.commodities, if k.1 = (s.1, pw.target) then d k else 0 := by
    have hpos := D.excessAt_target_pos pw hpw_mem
    rw [hf.excessAt_eq_neg_netDemand s pw.target, netDemand_def] at hpos
    have hnonneg :
        0 ≤ (if pw.target = s.1 then ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0
          else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hd k; exact le_rfl]
      · exact le_rfl
    linarith
  obtain ⟨k, hkpos⟩ : ∃ k : ↥N.commodities, 0 < (if k.1 = (s.1, pw.target) then d k else 0) := by
    by_contra! hle
    exact hpos_tgt.not_ge (Finset.sum_nonpos fun k _ ↦ hle k)
  have hkp : k.1 = (s.1, pw.target) ∧ 0 < d k := by
    by_cases h : k.1 = (s.1, pw.target)
    · exact ⟨h, by simpa [h] using hkpos⟩
    · simp [h] at hkpos
  have hwalk := D.isPath_walk pw hpw_mem
  rcases pw with ⟨src, tgt, walk, wt⟩
  dsimp at hsrc hkp hwalk hpw_arrow
  obtain ⟨hk_eq, hk_pos⟩ := hkp
  have htgt : tgt = k.1.2 := (congrArg Prod.snd hk_eq).symm
  subst hsrc htgt
  exact ⟨k, walk, congrArg Prod.fst hk_eq, hk_pos, hwalk, hpw_arrow⟩

/-- **Flow-path block-cut localization**: in an acyclic origin-`s` component of a feasible flow,
every arc `a` carrying `0 < x s a` belongs to a block `B` lying on the block-cut path between
any block `Bs` containing `s` and any block `Bt` containing the destination `k.1.2` of some
active commodity `k ∈ N.commodities` originating at `s` with `0 < d k`. -/
theorem exists_commodity_path_blocks_of_pos_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {N : TrafficNetwork V} {d : ↥N.commodities → ℝ}
    {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ} (hf : IsFeasibleFlow N d f x)
    (hd : ∀ k, 0 ≤ d k) {s : ↥N.origins} (hacyc : (toAssignment N.graph (x s)).IsAcyclic)
    {a : Arc N.graph} (ha : 0 < x s a)
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex} (hsB : s.1 ∈ (Bs : Set V)) :
    ∃ (k : ↥N.commodities) (B : N.graph.toSimpleGraphInclusive.BlockVertex),
      k.1.1 = s.1 ∧ 0 < d k ∧ a.1.1 ∈ (B : Set V) ∧ a.1.2 ∈ (B : Set V) ∧
        ∀ Bt : N.graph.toSimpleGraphInclusive.BlockVertex, k.1.2 ∈ (Bt : Set V) →
          B ∈ blocksBetween N.graph.toSimpleGraphInclusive Bs Bt := by
  obtain ⟨k, p, hks, hkd, hp, ha_mem⟩ :=
    exists_commodity_isPath_of_pos_of_isAcyclic hf hd hacyc ha
  have hne : a.1.1 ≠ a.1.2 := by
    obtain ⟨pL, pR, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha_mem
    intro heq
    have hnd : (pL.comp (((ArrowWalk.nil a.1.1).cons ⟨a.2⟩).comp pR)).vertices.Nodup :=
      (ArrowWalk.isPath_def _).mp hp
    rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, ← List.singleton_append,
      ← List.append_assoc, @Quiver.Path.dropLast_append_end_eq V ⟨N.graph.AdjHom⟩ _ _ pL,
      List.nodup_append] at hnd
    exact hnd.2.2 _ (@Quiver.Path.end_mem_vertices V ⟨N.graph.AdjHom⟩ _ _ pL)
      _ (@Quiver.Path.start_mem_vertices V ⟨N.graph.AdjHom⟩ _ _ pR) heq
  obtain ⟨B, ⟨hB, hab⟩, -⟩ :=
    (toSimpleGraphInclusive_adj_of_adj a.2 hne).existsUnique_isBlock_superset_pair
  have ha1 : a.1.1 ∈ B := hab (by simp)
  have ha2 : a.1.2 ∈ B := hab (by simp)
  refine ⟨k, ⟨B, hB⟩, hks, hkd, ha1, ha2, fun Bt htB ↦ ?_⟩
  exact mem_blocksBetween_of_mem_arrows_isPath hp ha_mem hsB htB ha1 ha2

end BlockCutLocalization

end Papers.arxiv_2608_18708
