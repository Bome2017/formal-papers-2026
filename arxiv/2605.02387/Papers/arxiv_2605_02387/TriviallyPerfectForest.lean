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

public import PaperLib.Combinatorics.SimpleGraph.DFSTree
public import Papers.arxiv_2605_02387.TriviallyPerfect

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 3 (Part 2a): `maxDFS` Forests, Rooted DFS Trees, and Ordering Characterizations

This module formalizes the DFS-forest and vertex-ordering results of Section 3 (`main.tex:451-517`)
of Bui-Xuan–Habib–de Montgolfier–Torfs:

- **DFS forest and rooted DFS tree** (`dfsParent`, `dfsForestGraph`, `StrictDFSAncestor`,
  `IsDFSAncestor`, `dfsTransitiveClosure`, `isDFSTreeAt_dfsForestGraph_of_connected` linking to
  `PaperLib.Combinatorics.SimpleGraph.DFSTree`).
- **Lemma 3** (`\label{dfsordercondition}`, `main.tex:475-493`):
  `exists_c4_or_p4_of_maxDFS_private`.
- **Proposition 5** (`\label{onepattern}`, `main.tex:511-517`):
  `avoidsTPGRight_of_isDFSOrdering_avoidsTPGLeft`.
- **Proposition 4** (`\label{vertex ordering}`, `main.tex:496-507`):
  `isTriviallyPerfect_iff_maxDFS_avoids`.
- **Lemma 2** (`\label{dfscondition}`, `main.tex:451-470`): `dfsCondition_maxDFS_forest` and
  connected tree version `dfsCondition_maxDFS_tree`.
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section DFSForestAndOrderingProps

variable {V : Type*}

/-- The DFS parent of `v` in a vertex ordering `σ`: the last neighbor of `v` preceding `v` in `σ`,
or `none` if `v` has no earlier neighbor (`main.tex:452, 486`). -/
@[expose] def dfsParent [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : Option V :=
  ((List.finRange (Fintype.card V)).filter
    (fun d ↦ decide (d < σ.symm v ∧ G.Adj (σ d) v))).getLast?.map σ

/-- `dfsParent G σ v = some p` iff `p` is the last earlier neighbor of `v` in `σ`. -/
theorem dfsParent_eq_some_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) {v p : V} :
    dfsParent G σ v = some p ↔
      σ.symm p < σ.symm v ∧ G.Adj p v ∧
        ∀ d : Fin (Fintype.card V), σ.symm p < d → d < σ.symm v → ¬ G.Adj (σ d) v := by
  let l := (List.finRange (Fintype.card V)).filter (fun d ↦ decide (d < σ.symm v ∧ G.Adj (σ d) v))
  have hsorted : l.Pairwise (· < ·) := (List.pairwise_lt_finRange (Fintype.card V)).filter _
  have hmem_l : ∀ d : Fin (Fintype.card V), d ∈ l ↔ d < σ.symm v ∧ G.Adj (σ d) v := fun d ↦ by
    simp [l]
  have hlast_max : ∀ b : Fin (Fintype.card V), l.getLast? = some b ↔
      b ∈ l ∧ ∀ d ∈ l, d ≤ b := by
    intro b
    constructor
    · intro h
      have hne : l ≠ [] := fun hemp ↦ by simp [hemp] at h
      have hbeq : l.getLast hne = b := by
        rw [List.getLast?_eq_some_getLast hne] at h
        exact Option.some.inj h
      refine ⟨hbeq ▸ List.getLast_mem hne, fun d hd ↦ ?_⟩
      rcases List.getElem_of_mem hd with ⟨i, hi, rfl⟩
      have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hlast_eq : l[l.length - 1]'(by omega) = b := by
        rw [← hbeq, List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
      · simp [heq, hlast_eq]
      · rw [← hlast_eq]
        exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) i (l.length - 1) hi (by omega) hlt)
    · rintro ⟨hb, hmax⟩
      have hne : l ≠ [] := List.ne_nil_of_mem hb
      rw [List.getLast?_eq_some_getLast hne]
      congr 1
      have h1 : l.getLast hne ≤ b := hmax _ (List.getLast_mem hne)
      have h2 : b ≤ l.getLast hne := by
        rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
        rw [List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
        · simp [heq]
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) i (l.length - 1) hi (by omega) hlt)
      exact le_antisymm h1 h2
  simp only [dfsParent, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hb_mem, hb_max⟩ := (hlast_max b).mp hb
    obtain ⟨hbv, hbadj⟩ := (hmem_l b).mp hb_mem
    refine ⟨by simpa using hbv, hbadj, fun d hbd hdv hdadj ↦ ?_⟩
    have hle := hb_max d ((hmem_l d).mpr ⟨hdv, hdadj⟩)
    simp only [Equiv.symm_apply_apply] at hbd
    exact not_lt_of_ge hle hbd
  · rintro ⟨hpv, hpv_adj, hlast⟩
    refine ⟨σ.symm p, (hlast_max (σ.symm p)).mpr ⟨(hmem_l _).mpr ⟨hpv, by simpa using hpv_adj⟩,
      fun d hd ↦ ?_⟩, by simp⟩
    obtain ⟨hdv, hdadj⟩ := (hmem_l d).mp hd
    by_contra hgt
    push Not at hgt
    exact hlast d hgt hdv hdadj

/-- `dfsParent G σ v = none` iff `v` has no neighbor preceding it in `σ`. -/
theorem dfsParent_eq_none_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) {v : V} :
    dfsParent G σ v = none ↔ ∀ d < σ.symm v, ¬ G.Adj (σ d) v := by
  simp only [dfsParent, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff,
    List.mem_finRange, true_implies, decide_eq_true_eq, not_and]

/-- Parent index strictly precedes child index in `σ`. -/
theorem dfsParent_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {v p : V} (h : dfsParent G σ v = some p) :
    σ.symm p < σ.symm v :=
  ((dfsParent_eq_some_iff G σ).mp h).1

/-- Parent and child are adjacent in `G`. -/
theorem dfsParent_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {v p : V} (h : dfsParent G σ v = some p) :
    G.Adj p v :=
  ((dfsParent_eq_some_iff G σ).mp h).2.1

/-- Strict ancestor relation of the DFS forest of `(G, σ)`. -/
def StrictDFSAncestor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (u v : V) : Prop :=
  Relation.TransGen (fun a b ↦ dfsParent G σ b = some a) u v

theorem strictDFSAncestor_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {u v : V} :
    StrictDFSAncestor G σ u v ↔ Relation.TransGen (fun a b ↦ dfsParent G σ b = some a) u v :=
  Iff.rfl

/-- Reflexive-transitive ancestor relation of the DFS forest of `(G, σ)`. -/
def IsDFSAncestor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ dfsParent G σ b = some a) u v

theorem strictDFSAncestor_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {u v : V} (h : StrictDFSAncestor G σ u v) :
    σ.symm u < σ.symm v := by
  induction h with
  | single hp => exact dfsParent_lt hp
  | tail _ hp ih => exact lt_trans ih (dfsParent_lt hp)

theorem isDFSAncestor_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {u v : V} (h : IsDFSAncestor G σ u v) :
    σ.symm u ≤ σ.symm v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih => exact le_trans ih (le_of_lt (dfsParent_lt hp))

theorem strictDFSAncestor_iff_isDFSAncestor_ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {u v : V} :
    StrictDFSAncestor G σ u v ↔ IsDFSAncestor G σ u v ∧ u ≠ v := by
  constructor
  · intro h
    refine ⟨h.to_reflTransGen, fun heq ↦ ?_⟩
    have := strictDFSAncestor_lt h
    rw [heq] at this
    exact lt_irrefl _ this
  · rintro ⟨h, hne⟩
    exact Relation.reflTransGen_iff_eq_or_transGen.mp h |>.resolve_left hne.symm

/-- Undirected DFS forest graph whose edges are `(parent v, v)` for all non-root vertices `v`. -/
@[expose] def dfsForestGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) : SimpleGraph V where
  Adj u v := dfsParent G σ u = some v ∨ dfsParent G σ v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> exact lt_irrefl _ (dfsParent_lt h)⟩

theorem dfsForestGraph_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) : dfsForestGraph G σ ≤ G := fun _ _ h ↦ by
  rcases h with h | h
  · exact (dfsParent_adj h).symm
  · exact dfsParent_adj h

/-- Undirected transitive closure (comparability graph) of the DFS forest of `(G, σ)`
(`main.tex:454`). -/
@[expose] def dfsTransitiveClosure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) : SimpleGraph V where
  Adj u v := StrictDFSAncestor G σ u v ∨ StrictDFSAncestor G σ v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> exact lt_irrefl _ (strictDFSAncestor_lt h)⟩

/-- Core DFS stack-nesting theorem: in any DFS ordering `σ` of `G`, if `i < k` and `σ i ~ σ k`,
then every intermediate vertex `σ j` (`i ≤ j ≤ k`) is a DFS descendant of `σ i`. In particular,
every edge of `G` joins a strict ancestor and descendant in the DFS forest. -/
theorem isDFSAncestor_of_dfs_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V} (hDFS : IsDFSOrdering G σ)
    {i j k : Fin (Fintype.card V)} (hij : i ≤ j) (hjk : j ≤ k) (hik : G.Adj (σ i) (σ k)) :
    IsDFSAncestor G σ (σ i) (σ j) := by
  have h4 := (isDFSOrdering_iff_fourPoint G σ).mp hDFS
  have hstrong : ∀ (m : ℕ) (j : Fin (Fintype.card V)), j.val = m →
      i ≤ j → j ≤ k → IsDFSAncestor G σ (σ i) (σ j) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro j hjm hij' hjk'
      rcases eq_or_lt_of_le hij' with rfl | hij_lt
      · exact Relation.ReflTransGen.refl
      · have hex_nbr : ∃ d : Fin (Fintype.card V), i ≤ d ∧ d < j ∧ G.Adj (σ d) (σ j) := by
          by_cases hadj : G.Adj (σ i) (σ j)
          · exact ⟨i, le_rfl, hij_lt, hadj⟩
          · have hjk_lt : j < k := lt_of_le_of_ne hjk' fun heq ↦ hadj (heq ▸ hik)
            obtain ⟨d, hid, hdj, hdj_adj⟩ := h4 hij_lt hjk_lt hik hadj
            exact ⟨d, le_of_lt hid, hdj, hdj_adj⟩
        obtain ⟨d, hid, hdj, hdj_adj⟩ := hex_nbr
        cases hp : dfsParent G σ (σ j) with
        | none =>
          have hno := (dfsParent_eq_none_iff G σ).mp hp
          exact (hno d (by simpa using hdj) hdj_adj).elim
        | some p =>
          obtain ⟨hpj, _, hlast⟩ := (dfsParent_eq_some_iff G σ).mp hp
          simp only [Equiv.symm_apply_apply] at hpj hlast
          have hid_le : d ≤ σ.symm p := by
            by_contra hgt
            push Not at hgt
            exact hlast d hgt hdj hdj_adj
          have hip : i ≤ σ.symm p := le_trans hid hid_le
          have hpk : σ.symm p ≤ k := le_trans (le_of_lt hpj) hjk'
          have hanc : IsDFSAncestor G σ (σ i) p := by
            simpa using ih (σ.symm p).val (hjm ▸ hpj) (σ.symm p) rfl hip hpk
          exact Relation.ReflTransGen.tail hanc hp
  exact hstrong j.val j rfl hij hjk

/-- For a connected finite graph `G` and any DFS ordering `σ`, `dfsForestGraph G σ` is a rooted
DFS spanning tree of `G` at `σ 0` in the sense of `PaperLib.Combinatorics.SimpleGraph.DFSTree`. -/
theorem isDFSTreeAt_dfsForestGraph_of_connected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {σ : Fin (Fintype.card V) ≃ V}
    (hDFS : IsDFSOrdering G σ) :
    G.IsDFSTreeAt (dfsForestGraph G σ) (σ ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩) := by
  have : Nonempty V := hconn.nonempty
  let r0 : V := σ ⟨0, Fintype.card_pos⟩
  have hle : dfsForestGraph G σ ≤ G := dfsForestGraph_le G σ
  have hacyc : (dfsForestGraph G σ).IsAcyclic := by
    intro u c hc
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (fun x ↦ σ.symm x)
      hsupp_ne
    have hdeg2 : ∃ a b : V, a ≠ b ∧ (dfsForestGraph G σ).Adj m a ∧ (dfsForestGraph G σ).Adj m b ∧
        a ∈ c.support ∧ b ∈ c.support := by
      have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
      let c' := c.rotate m hm_supp
      have hc' : c'.IsCycle := hc.rotate hm_supp
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      have hne1 : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := by
        intro heq
        have := hc'.getVert_injOn' (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) heq
        omega
      have hadj1 : (dfsForestGraph G σ).Adj m (c'.getVert 1) := by
        simpa [c'] using c'.adj_getVert_succ (i := 0) (by omega)
      have hadj2 : (dfsForestGraph G σ).Adj m (c'.getVert (c'.length - 1)) := by
        have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
        have hlen_eq : c'.length - 1 + 1 = c'.length := by omega
        rw [hlen_eq, Walk.getVert_length] at h
        exact h.symm
      have hmem1 : c'.getVert 1 ∈ c.support :=
        (Walk.mem_support_rotate_iff c m hm_supp).mp (c'.getVert_mem_support 1)
      have hmem2 : c'.getVert (c'.length - 1) ∈ c.support :=
        (Walk.mem_support_rotate_iff c m hm_supp).mp (c'.getVert_mem_support (c'.length - 1))
      exact ⟨c'.getVert 1, c'.getVert (c'.length - 1), hne1, hadj1, hadj2, hmem1, hmem2⟩
    obtain ⟨a, b, hab, hma, hmb, ha_s, hb_s⟩ := hdeg2
    have hpa : dfsParent G σ m = some a := by
      rcases hma with h | h
      · exact h
      · have hlt := dfsParent_lt h
        have hle' := hm_max a (List.mem_toFinset.mpr ha_s)
        exact (not_lt_of_ge hle' hlt).elim
    have hpb : dfsParent G σ m = some b := by
      rcases hmb with h | h
      · exact h
      · have hlt := dfsParent_lt h
        have hle' := hm_max b (List.mem_toFinset.mpr hb_s)
        exact (not_lt_of_ge hle' hlt).elim
    exact hab (Option.some.inj (hpa.symm.trans hpb))
  have hanc_all : ∀ v : V, IsDFSAncestor G σ r0 v := by
    have hstrong : ∀ (m : ℕ) (v : V), (σ.symm v).val = m → IsDFSAncestor G σ r0 v := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro v hvm
        by_cases hm0 : m = 0
        · have heq : σ.symm v = ⟨0, Fintype.card_pos⟩ := Fin.ext (by rw [hvm, hm0])
          have hvr : v = r0 := by simpa [r0] using congrArg σ heq
          rw [hvr]
          exact Relation.ReflTransGen.refl
        · have hex_early : ∃ d < σ.symm v, G.Adj (σ d) v := by
            obtain ⟨w⟩ := hconn r0 v
            have hstep : ∀ {a b : V} (p : G.Walk a b),
                σ.symm a < σ.symm v → σ.symm v ≤ σ.symm b →
                ∃ d < σ.symm v, G.Adj (σ d) v := by
              intro a b p
              induction p with
              | nil => intro h1 h2; exact (not_lt_of_ge h2 h1).elim
              | @cons x y z hxy q ihq =>
                intro hx hz
                by_cases hy : σ.symm y < σ.symm v
                · exact ihq hy hz
                · push Not at hy
                  rcases eq_or_lt_of_le hy with heq | hgt
                  · have hyv : y = v := σ.symm.injective heq.symm
                    exact ⟨σ.symm x, hx, by simpa [hyv] using hxy⟩
                  · have h4 := (isDFSOrdering_iff_fourPoint G σ).mp hDFS
                    by_cases hxv : G.Adj x v
                    · exact ⟨σ.symm x, hx, by simpa using hxv⟩
                    · obtain ⟨d, _, hdv, hdv_adj⟩ := h4 hx hgt (by simpa using hxy)
                        (by simpa using hxv)
                      exact ⟨d, hdv, by simpa using hdv_adj⟩
            have hr0_lt : σ.symm r0 < σ.symm v := by
              change (σ.symm r0).val < (σ.symm v).val
              simp only [r0, Equiv.symm_apply_apply]
              omega
            exact hstep w hr0_lt le_rfl
          cases hp : dfsParent G σ v with
          | none =>
            obtain ⟨d, hd, hadj⟩ := hex_early
            exact ((dfsParent_eq_none_iff G σ).mp hp d hd hadj).elim
          | some p =>
            have hlt := dfsParent_lt hp
            have hanc_p := ih (σ.symm p).val (hvm ▸ hlt) p rfl
            exact Relation.ReflTransGen.tail hanc_p hp
    exact fun v ↦ hstrong (σ.symm v).val v rfl
  have hreach_anc : ∀ {a b : V}, IsDFSAncestor G σ a b → (dfsForestGraph G σ).Reachable a b := by
    intro a b h
    induction h with
    | refl => exact Reachable.rfl
    | tail _ hp ih =>
      have hadj : (dfsForestGraph G σ).Adj _ _ := Or.inr hp
      exact ih.trans hadj.reachable
  have htree : (dfsForestGraph G σ).IsTree :=
    ⟨⟨fun a b ↦ (hreach_anc (hanc_all a)).symm.trans (hreach_anc (hanc_all b))⟩, hacyc⟩
  have htree_anc : ∀ {a b : V}, IsDFSAncestor G σ a b → htree.IsAncestor r0 a b := by
    intro a b h
    induction h with
    | refl => exact htree.isAncestor_refl r0 a
    | @tail x y _ hp ih =>
      have hadj : (dfsForestGraph G σ).Adj x y := Or.inr hp
      have hpath_anc : ∀ {u w : V}, IsDFSAncestor G σ u w →
          ∃ p : (dfsForestGraph G σ).Walk u w, p.IsPath ∧
            ∀ z ∈ p.support, σ.symm z ≤ σ.symm w := by
        intro u w h1
        induction h1 with
        | refl => exact ⟨Walk.nil, Walk.IsPath.nil, by simp⟩
        | @tail c d _ hcd ihcd =>
          obtain ⟨q, hq_path, hq_le⟩ := ihcd
          have hd_not : d ∉ q.support := fun hm ↦
            not_lt_of_ge (hq_le d hm) (dfsParent_lt hcd)
          have hcd_adj : (dfsForestGraph G σ).Adj c d := Or.inr hcd
          refine ⟨q.concat hcd_adj, hq_path.concat hd_not hcd_adj, fun z hz ↦ ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact le_trans (hq_le z hz') (le_of_lt (dfsParent_lt hcd))
          · exact le_rfl
      obtain ⟨q, hq_path, hq_le⟩ := hpath_anc (hanc_all x)
      have hy_not : y ∉ q.support := fun hm ↦ not_lt_of_ge (hq_le y hm) (dfsParent_lt hp)
      have hqy_eq : q.concat hadj = htree.uniquePath r0 y :=
        htree.uniquePath_eq_of_isPath (hq_path.concat hy_not hadj)
      have hx_anc_y : htree.IsAncestor r0 x y := by
        change x ∈ (htree.uniquePath r0 y).support
        rw [← hqy_eq, Walk.support_concat, List.mem_append]
        exact Or.inl q.end_mem_support
      exact htree.isAncestor_trans ih hx_anc_y
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨htree, hle, fun u v huv ↦ ?_⟩
  rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
  · left
    have hanc : IsDFSAncestor G σ u v := by
      have h := isDFSAncestor_of_dfs_adj G hDFS (le_of_lt hlt) le_rfl (by simpa using huv)
      simpa using h
    exact htree_anc hanc
  · exact (huv.ne (σ.symm.injective heq)).elim
  · right
    have hanc : IsDFSAncestor G σ v u := by
      have h := isDFSAncestor_of_dfs_adj G hDFS (le_of_lt hgt) le_rfl (by simpa using huv.symm)
      simpa using h
    exact htree_anc hanc

/-- **Lemma 3** (`\label{dfsordercondition}`, `main.tex:475-493`): in a `maxDFS` ordering `σ` of
`G`, if `σ i ~ σ j` with `i < j`, and `z` is adjacent to `σ j` but non-adjacent to `σ i`
(`z ≠ σ i`), then `G` contains an induced `C₄` or `P₄`. -/
theorem exists_c4_or_p4_of_maxDFS_private [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMaxDFSOrdering G σ)
    {i j : Fin (Fintype.card V)} (hij : i < j) (hxy : G.Adj (σ i) (σ j))
    {z : V} (hyz : G.Adj (σ j) z) (hnxz : ¬ G.Adj (σ i) z) (hne : z ≠ σ i) :
    Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (pathGraph 4 ↪g G) := by
  obtain ⟨π, hπ, rfl⟩ := isMaxDFSOrdering_iff.mp hσ
  set x := dfsEquiv G π i
  set y := dfsEquiv G π j
  let P : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun d ↦ d < i ∧ G.Adj (dfsEquiv G π d) x)
  by_cases hP : P.Nonempty
  · let b := P.max' hP
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem P hP)
    have hbi : b < i := hb_mem.2.1
    have hbx : G.Adj (dfsEquiv G π b) x := hb_mem.2.2
    have hlast : ∀ d, b < d → d < i → ¬ G.Adj (dfsEquiv G π d) x := by
      intro d hbd hdi hdx
      have := Finset.le_max' P d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi, hdx⟩)
      exact not_le_of_gt hbd this
    by_cases hby : G.Adj (dfsEquiv G π b) y
    · have hpri := dfsEquiv_parent_priority G π hbi hbx hlast hij hby
      have hdeg : G.degree y ≤ G.degree x := by
        have h := hπ.antitone hpri
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact exists_c4_or_p4_of_degree_le G hyz.symm hxy.symm (fun h ↦ hnxz h.symm) hne hdeg
    · have hnezb : z ≠ dfsEquiv G π b := fun heq ↦ hnxz (heq ▸ hbx.symm)
      have hneyb : y ≠ dfsEquiv G π b := (dfsEquiv G π).injective.ne (ne_of_gt (lt_trans hbi hij))
      rcases c4OrP4OfFour hyz.symm hxy.symm hbx.symm (fun h ↦ hnxz h.symm)
          (fun h ↦ hby h.symm) hne hnezb hneyb with e | e
      · exact Or.inl ⟨e⟩
      · exact Or.inr ⟨e⟩
  · have hno : ∀ d < i, ¬ G.Adj (dfsEquiv G π d) x := fun d hdi hdx ↦
      hP ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi, hdx⟩⟩
    have hpri := dfsEquiv_root_priority G π hno (le_of_lt hij)
    have hdeg : G.degree y ≤ G.degree x := by
      have h := hπ.antitone hpri
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact exists_c4_or_p4_of_degree_le G hyz.symm hxy.symm (fun h ↦ hnxz h.symm) hne hdeg

/-- **Proposition 5** (`\label{onepattern}`, `main.tex:511-517`): every DFS ordering avoiding the
first pattern of Figure 5 (`AvoidsTPGLeft`) also avoids the second pattern (`AvoidsTPGRight`). -/
theorem avoidsTPGRight_of_isDFSOrdering_avoidsTPGLeft [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V}
    (hDFS : IsDFSOrdering G σ) (hL : AvoidsTPGLeft G σ) :
    AvoidsTPGRight G σ := by
  have h4 := (isDFSOrdering_iff_fourPoint G σ).mp hDFS
  rw [avoidsTPGLeft_iff] at hL
  have hstrong : ∀ (m : ℕ) (i j k : Fin (Fintype.card V)), j.val = m →
      i < j → j < k → G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j k hjm hij hjk hik
      by_contra hnij
      obtain ⟨d, hid, hdj, hdj_adj⟩ := h4 hij hjk hik hnij
      have hid_adj : G.Adj (σ i) (σ d) :=
        ih d.val (hjm ▸ hdj) i d k rfl hid (lt_trans hdj hjk) hik
      exact hnij (hL hid hdj hid_adj hdj_adj)
  exact avoidsTPGRight_iff.mpr fun i j k hij hjk hik _ ↦ hstrong j.val i j k rfl hij hjk hik

/-- **Proposition 4** (`\label{vertex ordering}`, `main.tex:496-507`): let `σ` be any `maxDFS`
ordering of `G`. Then `G` is trivially perfect iff `σ` avoids both patterns of Figure 5. -/
theorem isTriviallyPerfect_iff_maxDFS_avoids [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMaxDFSOrdering G σ) :
    IsTriviallyPerfect G ↔ AvoidsTPGLeft G σ ∧ AvoidsTPGRight G σ := by
  constructor
  · intro hTP
    have hL : AvoidsTPGLeft G σ := by
      rw [avoidsTPGLeft_iff]
      intro i j k hij hjk hab hbc
      by_contra hnac
      rcases exists_c4_or_p4_of_maxDFS_private G hσ hij hab hbc hnac
          (σ.injective.ne (ne_of_gt (lt_trans hij hjk))) with h1 | h2
      · exact h1.elim (isTriviallyPerfect_iff.mp hTP).1.false
      · exact h2.elim (isTriviallyPerfect_iff.mp hTP).2.false
    have hDFS : IsDFSOrdering G σ := by
      obtain ⟨π, _, rfl⟩ := isMaxDFSOrdering_iff.mp hσ
      exact isDFSOrdering_iff.mpr ⟨π, rfl⟩
    exact ⟨hL, avoidsTPGRight_of_isDFSOrdering_avoidsTPGLeft G hDFS hL⟩
  · rintro ⟨hL, hR⟩
    exact universalElimination_to_isTriviallyPerfect (patterns_to_universalElimination hL hR)

/-- **Lemma 2 (Forest form)** (`\label{dfscondition}`, `main.tex:451-470`): let `σ` be any
`maxDFS` ordering of `G` and `dfsForestGraph G σ` its search forest.
1. If some node `x` with parent `y` has a strict ancestor `z` of `y` with `x ≁ z`, then `G`
   contains an induced `C₄` or `P₄` (and is not trivially perfect).
2. Otherwise, `G` is trivially perfect and equals the undirected transitive closure
   `dfsTransitiveClosure G σ` of its search forest. -/
theorem dfsCondition_maxDFS_forest [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMaxDFSOrdering G σ) :
    ((∃ x y z : V, dfsParent G σ x = some y ∧ StrictDFSAncestor G σ z y ∧ ¬ G.Adj x z) →
      (Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (pathGraph 4 ↪g G)) ∧ ¬ IsTriviallyPerfect G) ∧
    ((∀ x y z : V, dfsParent G σ x = some y → StrictDFSAncestor G σ z y → G.Adj x z) →
      IsTriviallyPerfect G ∧ G = dfsTransitiveClosure G σ) := by
  have hDFS : IsDFSOrdering G σ := by
    obtain ⟨π, _, rfl⟩ := isMaxDFSOrdering_iff.mp hσ
    exact isDFSOrdering_iff.mpr ⟨π, rfl⟩
  constructor
  · intro hex
    classical
    let S : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun ix ↦
        ∃ y z : V, dfsParent G σ (σ ix) = some y ∧ StrictDFSAncestor G σ z y ∧ ¬ G.Adj (σ ix) z
    have hS : S.Nonempty := by
      obtain ⟨x, y, z, hxy, hzy, hnxz⟩ := hex
      exact ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, z, by simpa using hxy, hzy,
        by simpa using hnxz⟩⟩
    let ix := S.min' hS
    obtain ⟨y, z, hxy, hzy, hnxz⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hyx_lt : σ.symm y < ix := by
      have h := dfsParent_lt hxy
      rwa [Equiv.symm_apply_apply] at h
    have hyz : G.Adj z y := by
      cases hzy with
      | single hp => exact dfsParent_adj hp
      | @tail w _ hzw hwy =>
        by_contra hnyz
        have hmem : σ.symm y ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, w, z, by simpa using hwy, hzw, fun h ↦ hnyz (by simpa using h.symm)⟩
        exact not_lt_of_ge (Finset.min'_le S _ hmem) hyx_lt
    have hzy_lt : σ.symm z < σ.symm y := strictDFSAncestor_lt hzy
    have hne_xz : σ ix ≠ z := fun h ↦ by
      have := lt_trans hzy_lt hyx_lt
      rw [← h, Equiv.symm_apply_apply] at this
      exact lt_irrefl _ this
    have hc4p4 := exists_c4_or_p4_of_maxDFS_private G hσ hzy_lt
      (by simpa using hyz) (by simpa using (dfsParent_adj hxy))
      (fun h ↦ hnxz (by simpa using h.symm)) (by simpa using hne_xz)
    refine ⟨hc4p4, fun hTP ↦ ?_⟩
    rcases hc4p4 with h1 | h2
    · exact h1.elim (isTriviallyPerfect_iff.mp hTP).1.false
    · exact h2.elim (isTriviallyPerfect_iff.mp hTP).2.false
  · intro hall
    have hanc_adj : ∀ u v : V, StrictDFSAncestor G σ u v → G.Adj u v := by
      intro u v h
      cases h with
      | single hp => exact dfsParent_adj hp
      | tail hzu hp => exact (hall _ _ _ hp hzu).symm
    have heq : G = dfsTransitiveClosure G σ := by
      ext u v
      change G.Adj u v ↔ StrictDFSAncestor G σ u v ∨ StrictDFSAncestor G σ v u
      constructor
      · intro huv
        rcases lt_trichotomy (σ.symm u) (σ.symm v) with hlt | heq | hgt
        · left
          have hanc : IsDFSAncestor G σ u v := by
            have h := isDFSAncestor_of_dfs_adj G hDFS (le_of_lt hlt) le_rfl (by simpa using huv)
            simpa using h
          exact strictDFSAncestor_iff_isDFSAncestor_ne.mpr ⟨hanc, huv.ne⟩
        · exact (huv.ne (σ.symm.injective heq)).elim
        · right
          have hanc : IsDFSAncestor G σ v u := by
            have h := isDFSAncestor_of_dfs_adj G hDFS (le_of_lt hgt) le_rfl
              (by simpa using huv.symm)
            simpa using h
          exact strictDFSAncestor_iff_isDFSAncestor_ne.mpr ⟨hanc, huv.ne.symm⟩
      · rintro (h | h)
        · exact hanc_adj u v h
        · exact (hanc_adj v u h).symm
    have hL : AvoidsTPGLeft G σ := by
      rw [avoidsTPGLeft_iff]
      intro i j k hij hjk hab hbc
      rw [heq] at hab hbc ⊢
      have h1 : StrictDFSAncestor G σ (σ i) (σ j) :=
        hab.resolve_right fun h ↦ not_lt_of_gt hij (by simpa using strictDFSAncestor_lt h)
      have h2 : StrictDFSAncestor G σ (σ j) (σ k) :=
        hbc.resolve_right fun h ↦ not_lt_of_gt hjk (by simpa using strictDFSAncestor_lt h)
      exact Or.inl (Relation.TransGen.trans h1 h2)
    have hR := avoidsTPGRight_of_isDFSOrdering_avoidsTPGLeft G hDFS hL
    exact ⟨(isTriviallyPerfect_iff_maxDFS_avoids G hσ).mpr ⟨hL, hR⟩, heq⟩

/-- **Lemma 2 (Connected tree form)** (`\label{dfscondition}`, `main.tex:451-470`): on a connected
finite graph `G`, `dfsForestGraph G σ` is a rooted DFS spanning tree (`IsDFSTreeAt`), and the
characterization of Lemma 2 holds on it. -/
theorem dfsCondition_maxDFS_tree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : IsMaxDFSOrdering G σ) :
    G.IsDFSTreeAt (dfsForestGraph G σ) (σ ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩) ∧
    ((∃ x y z : V, dfsParent G σ x = some y ∧ StrictDFSAncestor G σ z y ∧ ¬ G.Adj x z) →
      (Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (pathGraph 4 ↪g G)) ∧ ¬ IsTriviallyPerfect G) ∧
    ((∀ x y z : V, dfsParent G σ x = some y → StrictDFSAncestor G σ z y → G.Adj x z) →
      IsTriviallyPerfect G ∧ G = dfsTransitiveClosure G σ) := by
  have hDFS : IsDFSOrdering G σ := by
    obtain ⟨π, _, rfl⟩ := isMaxDFSOrdering_iff.mp hσ
    exact isDFSOrdering_iff.mpr ⟨π, rfl⟩
  exact ⟨isDFSTreeAt_dfsForestGraph_of_connected G hconn hDFS, dfsCondition_maxDFS_forest G hσ⟩

end DFSForestAndOrderingProps

end Papers.arxiv_2605_02387
