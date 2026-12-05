module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.ExtensionLemmaOne

/-!
# Extension Lemma II and Local Degree Extension Corollary

This module formalizes Lemma `\label{le:2}` (with Claim `\label{cl:le2-first-edge-direction}`) and
Corollary `\label{co:extension}` (Eq. `\label{eq:localdegree}`) from Section 3 of You Lu,
Jingru Zhao, and Li Zhang, *Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`):

- `le2_first_edge_direction` (Claim `\label{cl:le2-first-edge-direction}`): along the Kempe chain
  `T`, the first fan edge `e_j` is traversed from `u` to `v_j` and carries color `-b` at `u`.
- `extension_lemma_two` (Lemma `\label{le:2}`): under `AssignmentCondition` and
  `\overline{C}_{γ₀}(u) ≠ ∅`, there exist `e' = u v'` and a zero-free `k`-edge-coloring `ψ` of
  `Σ - e'` under which `u` and `v'` have missing colors of equal magnitude.
- `extension_corollary` (Corollary `\label{co:extension}`): under the local degree bounds
  `d_G(u) ≤ k` and `d_G(v) + μ_G(u, v) ≤ k` for `v ∈ N_G(u)` (Eq. `(5)`), any zero-free
  `k`-edge-coloring of `Σ - e₀` implies the existence of a zero-free `k`-edge-coloring of `Σ`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

section LemmaTwo

variable {α : Type u} {β : Type v}

private lemma contradict_equal_abs {Sg : SignedGraph α β}
    {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ (e' : β) (v' : α) (ψ : β → α → ℤ) (a' d' : ℤ),
      Sg.graph.IsLink e' u v' ∧
      IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e'}) k ψ ∧
      a' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ u ∧
      d' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ v' ∧
      |a'| = |d'|)
    {t : ℕ} {ψ : β → α → ℤ}
    (hψ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge t}) k ψ)
    {a' d' : ℤ} (ha' : a' ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k ψ u)
    (hd' : d' ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k ψ (F.otherVertex t))
    (habs : |a'| = |d'|) : False :=
  hno ⟨F.edge t, F.otherVertex t, ψ, a', d', F.isLink_edge t, hψ, ha', hd', habs⟩

/-- Claim `\label{cl:le2-first-edge-direction}`: in the proof of Lemma `\label{le:2}`, the first
fan edge `e_j` traversed by `T` is traversed from `u` to `v_j` (`x₁ = u`, `y₁ = v_j`) and has
half-edge color `γ_s e_j u = -b`. -/
theorem le2_first_edge_direction {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {c : β → ℤ} (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ (e' : β) (v' : α) (ψ : β → α → ℤ) (a' d' : ℤ),
      Sg.graph.IsLink e' u v' ∧
      IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e'}) k ψ ∧
      a' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ u ∧
      d' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ v' ∧
      |a'| = |d'|)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    (habs : |a| ≠ |fanReturnColor Sg c (F.edge F.lastIndex)|)
    {ℓ j : ℕ} (hℓ_s : ℓ < F.lastIndex) (hj_s : j < F.lastIndex)
    {x₁ y₁ : α}
    (h_ej : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink (F.edge j) x₁ y₁)
    (P : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) x₁)
    (R_tail : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk y₁ u)
    {T : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) u}
    (hT : IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
      (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
      (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a) (F.otherVertex F.lastIndex) u T)
    (hT_split : T = P.append (.cons (F.edge j) h_ej R_tail))
    (hP_not_fan : ∀ e ∈ P.edges, e ∉ F.edges)
    (hcol_bb : fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u =
        fanReturnColor Sg c (F.edge F.lastIndex) ∨
      fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u =
        -fanReturnColor Sg c (F.edge F.lastIndex))
    (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
      (F.edge ℓ) (F.otherVertex ℓ) u)
    (q_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk
      (F.otherVertex F.lastIndex) (F.otherVertex ℓ))
    (hT_eq : T = q_last.append h_last.toWalk)
    (hr_ℓ : fanReturnColor Sg c (F.edge ℓ) = fanReturnColor Sg c (F.edge F.lastIndex)) :
    x₁ = u ∧ y₁ = F.otherVertex j ∧
      fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u =
        -fanReturnColor Sg c (F.edge F.lastIndex) := by
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let e_j := F.edge j
  let v_j := F.otherVertex j
  let c_j := c e_j
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hj_len : j < F.edges.length := by omega
  have hℓ_len : ℓ < F.edges.length := by omega
  have hej_eq : F.edge j = F.edges[j] := F.edge_eq_getElem hj_len
  have heℓ_eq : F.edge ℓ = F.edges[ℓ] := F.edge_eq_getElem hℓ_len
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : Finite E((Sg.deleteEdges {e_j}).graph) := finite_edgeSet_deleteEdges {e_j}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have _ : (Sg.deleteEdges {e_j}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  let γ_j := fanShift Sg u γ₀ c F j
  have hγ_s := F.isZeroFree_fanShift_edge hc hγ₀ hs_lt
  have hγ_j := F.isZeroFree_fanShift_edge hc hγ₀ hj_len
  obtain ⟨ha0, hc_s0, hb0', hneg_sa0, hperm_eq'⟩ := F.last_kempe_facts hc hγ₀ ha
  have hb0 : b ≠ 0 := hb0'
  have hperm_eq : ∀ z, kempePerm c_s neg_sa z = kempePerm a b z := hperm_eq'
  have hγs_ej_vj : γ_s e_j v_j = c_j := by
    dsimp only [γ_s, e_j]
    rw [hej_eq, fanShift_lt_at_other (hi := hj_len) hj_s, ← hej_eq]
  have hcj_abs : |c_j| = |b| := by
    have h1 : γ_s e_j u = fanReturnColor Sg c e_j := by
      dsimp only [γ_s, e_j]
      rw [hej_eq, fanShift_lt_at_hinge (hi := hj_len) hj_s, ← hej_eq]
    rw [← abs_fanReturnColor Sg c e_j, ← h1]
    rcases hcol_bb with h | h
    · change |fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u| =
        |fanReturnColor Sg c (F.edge F.lastIndex)|
      rw [h]
    · change |fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u| =
        |fanReturnColor Sg c (F.edge F.lastIndex)|
      rw [h, abs_neg]
  have h_ej_base : Sg.graph.IsLink e_j x₁ y₁ := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_ej
    exact h_ej.1
  rcases h_ej_base.eq_and_eq_or_eq_and_eq (F.isLink_edge j) with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩
  · refine ⟨hx₁, hy₁, ?_⟩
    subst x₁
    subst y₁
    rcases hcol_bb with hb_pos | hb_neg
    · exfalso
      have hγs_eℓ_u : γ_s (F.edge ℓ) u = b := by
        dsimp only [γ_s]
        rw [heℓ_eq, fanShift_lt_at_hinge (hi := hℓ_len) hℓ_s, ← heℓ_eq, hr_ℓ]
      have hej_eq_eℓ : F.edge j = F.edge ℓ :=
        hγ_s.coloring.inj_at_vertex h_ej.inc_left h_last.inc_right (hb_pos.trans hγs_eℓ_u.symm)
      have hj_eq_ℓ : j = ℓ := F.edge_inj hj_len hℓ_len hej_eq_eℓ
      subst j
      have hgetLast : T.edges.getLast? = some (F.edge ℓ) := by
        rw [hT_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.getLast?_append]
        simp
      have hnodup : T.edges.Nodup := (Graph.Walk.isTrail_def _).mp hT.isTrail
      have hR_ne : ¬ R_tail.Nil := fun hnil ↦ F.otherVertex_ne ℓ hnil.eq
      obtain ⟨_, e_r, h_r, r', hR_cons⟩ := cons_of_not_nil R_tail hR_ne
      rw [hT_split, hR_cons, Graph.Walk.edges_append, Graph.Walk.edges_cons,
        Graph.Walk.edges_cons] at hgetLast hnodup
      have hl : (e_r :: r'.edges).getLast? = some (F.edge ℓ) := by
        simpa [List.getLast?_append] using hgetLast
      have hmem_tail : F.edge ℓ ∈ e_r :: r'.edges := List.mem_of_getLast? hl
      have hn2 : (F.edge ℓ :: e_r :: r'.edges).Nodup := (List.nodup_append.mp hnodup).2.1
      exact (List.nodup_cons.mp hn2).1 hmem_tail
    · exact hb_neg
  · exfalso
    subst x₁
    subst y₁
    have hP_ne : ¬ P.Nil := by
      intro hnil
      have hkw := hT.isKempeWalk
      rw [hT_split, isKempeWalk_append_nil hnil, isKempeWalk_cons] at hkw
      have h1 : |neg_sa| = |a| := by simp [neg_sa]
      exact habs (h1.symm.trans ((congrArg abs (hkw.1.symm.trans hγs_ej_vj)).trans hcj_abs))
    have hnot_ej : ∀ e ∈ P.edges, e ∉ ({e_j} : Set β) := fun e he hmem ↦
      hP_not_fan e he ((Set.mem_singleton_iff.mp hmem) ▸ F.mem_edges j)
    let P_j := transferWalkDeleteEdges P hnot_ej
    have hagree_j : ∀ e ∈ P.edges, ∀ w, γ_j e w = γ_s e w := fun e he w ↦
      (fanShift_eq_of_notMem_fan F (hP_not_fan e he) w).trans
        (fanShift_eq_of_notMem_fan F (hP_not_fan e he) w).symm
    have hP_mid := isKempeWalk_prefix_next hP_ne (hT_split ▸ hT.isKempeWalk)
    have hP_first : firstColorOfWalk γ_s 0 P = neg_sa := by
      have hfc := firstColorOfWalk_append_of_not_nil γ_s 0 hP_ne (.cons e_j h_ej R_tail)
      rw [← hT_split] at hfc
      exact hfc.symm.trans (hT.isKempeWalk.firstColorOfWalk_eq hT.not_nil)
    have hPj_kw : IsKempeWalk (Sg.deleteEdges {e_j}).graph γ_j c_s neg_sa P_j neg_sa := by
      have h := (isKempeWalk_transferWalkDeleteEdges_iff P hnot_ej hagree_j (fun _ ↦ rfl)).mpr
        hP_mid.1
      rwa [hP_first] at h
    have hPj_last : kempePerm c_s neg_sa (lastColorOfWalk γ_j 0 P_j) = c_j := by
      rw [lastColorOfWalk_transferWalkDeleteEdges 0 P hnot_ej hagree_j, ← hP_mid.2]
      exact hγs_ej_vj
    have hcj_miss_j := F.mem_missingColors_fanShift_other_edge hc le_rfl hj_len
    have hcs_miss_j := F.mem_missingColors_fanShift_other_edge hc hj_s.le hs_lt
    have hPj_max : IsMaximalKempeChain (Sg.deleteEdges {e_j}) γ_j c_s neg_sa v_s v_j P_j :=
      isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hP_ne)
        ((isTrail_transferWalkDeleteEdges_iff _ _).mpr
          (isTrail_append_left (hT_split ▸ hT.isTrail)))
        hPj_kw (by simpa only [hPj_last] using hcj_miss_j)
    have hneg_pres_j : neg_sa ∈ presentColors (Sg.deleteEdges {e_j}).graph γ_j v_s := by
      obtain ⟨v_f, f₁, hf₁, _, hP_cons⟩ := cons_of_not_nil P hP_ne
      have hf₁_mem : f₁ ∈ P.edges := by rw [hP_cons, Graph.Walk.edges_cons]; simp
      have hf₁_inc : (Sg.deleteEdges {e_j}).graph.Inc f₁ v_s := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
        have h1 := hf₁.inc_left
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
        exact ⟨h1.1, fun heq ↦ hnot_ej f₁ hf₁_mem (Set.mem_singleton_iff.mpr heq)⟩
      have hf₁_col : γ_j f₁ v_s = neg_sa := by
        rw [hagree_j f₁ hf₁_mem v_s]
        have hfc : firstColorOfWalk γ_s 0 P = γ_s f₁ v_s := by
          rw [hP_cons, firstColorOfWalk_cons]
        exact hfc.symm.trans hP_first
      exact mem_presentColors_iff.mpr ⟨f₁, hf₁_inc, hf₁_col⟩
    let ψ := swapOnWalk γ_j c_s neg_sa P_j
    have hψ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_j}) k ψ :=
      hγ_j.swap_of_isMaximalKempeChain hPj_max hcs_miss_j hneg_pres_j
    have ha_j := F.mem_missingColors_fanShift_hinge_edge hj_len ha
    have ha_ψ : a ∈ missingColors (Sg.deleteEdges {e_j}).graph k ψ u := by
      rw [swapOnWalk_missingColors_of_ne hγ_j.coloring hc_s0 hneg_sa0 hPj_max
        (F.otherVertex_ne s).symm (F.otherVertex_ne j).symm]
      exact ha_j
    have hlast_ψ : lastColorOfWalk γ_j 0 P_j ∈
        missingColors (Sg.deleteEdges {e_j}).graph k ψ v_j :=
      swapOnWalk_mem_missingColors_end hγ_j.coloring hc_s0 hneg_sa0 hPj_max hcs_miss_j hneg_pres_j
    have hlast_abs : |a| = |lastColorOfWalk γ_j 0 P_j| := by
      have harg := congrArg (kempePerm c_s neg_sa) hPj_last
      rw [kempePerm_invol hc_s0 hneg_sa0, hperm_eq] at harg
      rw [harg]
      exact (abs_kempePerm_of_abs_eq_right hb0 hcj_abs).symm
    exact contradict_equal_abs F hno hψ ha_ψ hlast_ψ hlast_abs

/-- Lemma `\label{le:2}` (`extension_lemma_two`): let `Σ = (G, σ)` be a finite loopless signed
multigraph with `e₀ = u v₀ ∈ E(G)`, let `k` be a positive even integer, and let `γ₀` be a
zero-free `k`-edge-coloring of `Σ - e₀` satisfying `AssignmentCondition` (Eq. `(2)`) and
`\overline{C}_{γ₀}(u) ≠ ∅`. Then there exist an edge `e' = u v' ∈ E(G)` and a zero-free
`k`-edge-coloring `ψ` of `Σ - e'` such that `u` and `v'` have missing colors of the same
magnitude. -/
theorem extension_lemma_two {Sg : SignedGraph α β} [Sg.graph.Loopless] [Finite E(Sg.graph)]
    {k : ℕ} (_hk_pos : 0 < k) (_hk_even : Even k)
    {e₀ : β} {u v₀ : α} (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    (hcond : AssignmentCondition Sg k e₀ u γ₀)
    (hne_miss : (missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u).Nonempty) :
    ∃ (e' : β) (v' : α) (ψ : β → α → ℤ) (a' d' : ℤ),
      Sg.graph.IsLink e' u v' ∧
      IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e'}) k ψ ∧
      a' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ u ∧
      d' ∈ missingColors (Sg.deleteEdges {e'}).graph k ψ v' ∧
      |a'| = |d'| := by
  by_contra hno
  obtain ⟨a, ha⟩ := hne_miss
  obtain ⟨c, hc⟩ := exists_fanColorAssignment hcond
  obtain ⟨F⟩ := exists_signedFan Sg hlink₀.inc_left γ₀ c
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s := F.isZeroFree_fanShift_edge hc hγ₀ hs_lt
  have ha_s := F.mem_missingColors_fanShift_hinge_edge hs_lt ha
  have hc_s := F.mem_missingColors_fanShift_other_edge hc le_rfl hs_lt
  obtain ⟨ha0, hc_s0, hb0', hneg_sa0, hperm_eq'⟩ := F.last_kempe_facts hc hγ₀ ha
  have hb0 : b ≠ 0 := hb0'
  have hperm_eq : ∀ z, kempePerm c_s neg_sa z = kempePerm a b z := hperm_eq'
  have hb_pres : b ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s u := by
    by_contra hnot
    have hb_miss : b ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s u := by
      refine (mem_missingColors_iff_notMem_presentColors ?_).mpr hnot
      rw [fanReturnColor_mem_colorSet_iff]
      exact mem_colorSet_of_mem_missingColors hc_s
    exact contradict_equal_abs F hno hγ_s hb_miss hc_s (abs_fanReturnColor Sg c e_s)
  have ha_pres_vs : a ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s v_s := by
    by_contra hnot
    have ha_miss_vs : a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s :=
      (mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors ha_s)).mpr hnot
    exact contradict_equal_abs F hno hγ_s ha_s ha_miss_vs rfl
  have hna_pres_vs : -a ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s v_s := by
    by_contra hnot
    have hna_miss_vs : -a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s :=
      (mem_missingColors_iff_notMem_presentColors
        (neg_mem_colorSet_iff.mpr (mem_colorSet_of_mem_missingColors ha_s))).mpr hnot
    exact contradict_equal_abs F hno hγ_s ha_s hna_miss_vs (by simp)
  have hneg_pres : neg_sa ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s v_s := by
    dsimp only [neg_sa]
    cases Sg.sign e_s <;> simpa using ‹_›
  have habs : |a| ≠ |b| := fun heq ↦
    contradict_equal_abs F hno hγ_s ha_s hc_s
      (heq.trans (abs_fanReturnColor Sg c (F.edge s)))
  obtain ⟨T, ℓ, hℓ_s, h_last, q_last, hT, _, hr_ℓ, hT_eq, heℓ_not_q⟩ :=
    signedFan_kempeChain_at_hinge F hc hγ₀ ha
      (fun γ' hγ' ha' hneg' ↦ contradict_equal_abs F hno hγ' ha' hneg' (by simp))
      hb_pres hneg_pres
  have hℓ_len : ℓ < F.edges.length := by omega
  have heℓ_T : F.edge ℓ ∈ T.edges := by
    rw [hT_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
    simp
  obtain ⟨x₁, y₁, e_first, h_first, P, R_tail, hT_split, he_first_F, hP_not_fan⟩ :=
    exists_first_edge_split T (fun e ↦ e ∈ F.edges) ⟨F.edge ℓ, heℓ_T, F.mem_edges ℓ⟩
  obtain ⟨j, hj_len, he_first_eq⟩ := F.mem_edges_iff.mp he_first_F
  have he_first_val : e_first = F.edge j :=
    he_first_eq.symm.trans (F.edge_eq_getElem hj_len).symm
  rcases he_first_val with rfl
  clear he_first_eq he_first_F
  have hj_s : j < s := by
    have h_ne_es : F.edge j ≠ e_s := by
      have hm := h_first.edge_mem
      rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff] at hm
      exact hm.2
    have hne_idx : j ≠ s := fun heq ↦ h_ne_es (by subst heq; rfl)
    have hlen_eq : s + 1 = F.edges.length := F.lastIndex_add_one
    omega
  have hej_T : F.edge j ∈ T.edges := by
    rw [hT_split, Graph.Walk.edges_append, Graph.Walk.edges_cons]
    simp
  have hej_inc_s : (Sg.deleteEdges {e_s}).graph.Inc (F.edge j) u := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
    exact ⟨F.inc_edge j, fun heq ↦ by have := F.edge_inj hj_len hs_lt heq; omega⟩
  have hT_ab : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s a b T neg_sa :=
    (isKempeWalk_perm_congr γ_s hperm_eq).mp hT.isKempeWalk
  have hreq4 : neg_sa = a ∨ neg_sa = b ∨ neg_sa = -a ∨ neg_sa = -b :=
    mem_four_of_neg_signToInt_mul (Or.inr (Or.inl rfl))
  have hcol_ej_3 : γ_s (F.edge j) u = b ∨ γ_s (F.edge j) u = -a ∨ γ_s (F.edge j) u = -b := by
    have h4 := hT_ab.mem_four hγ_s.coloring ha0 hb0 hreq4 hej_T hej_inc_s
    have hne_a : γ_s (F.edge j) u ≠ a := (mem_missingColors_iff.mp ha_s).2 _ hej_inc_s
    rcases h4 with h | h | h | h
    · exact (hne_a h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hcol_bb : γ_s (F.edge j) u = b ∨ γ_s (F.edge j) u = -b := by
    rcases hcol_ej_3 with h | hna | h
    · exact Or.inl h
    · exfalso
      have hrj : fanReturnColor Sg c (F.edge j) = -a := by
        have h1 : γ_s (F.edge j) u = fanReturnColor Sg c (F.edge j) := by
          dsimp only [γ_s]
          rw [F.edge_eq_getElem hj_len, fanShift_lt_at_hinge (hi := hj_len) hj_s,
            ← F.edge_eq_getElem hj_len]
        exact h1.symm.trans hna
      have hcj_abs : |a| = |c (F.edge j)| := by
        rw [← abs_fanReturnColor Sg c (F.edge j), hrj, abs_neg]
      have hγ_j := F.isZeroFree_fanShift_edge hc hγ₀ hj_len
      have ha_j := F.mem_missingColors_fanShift_hinge_edge hj_len ha
      have hcj_j := F.mem_missingColors_fanShift_other_edge hc le_rfl hj_len
      exact contradict_equal_abs F hno hγ_j ha_j hcj_j hcj_abs
    · exact Or.inr h
  obtain ⟨hx₁, hy₁, hγs_ej_u⟩ := le2_first_edge_direction hγ₀ hc F hno ha habs hℓ_s hj_s
    h_first P R_tail hT hT_split hP_not_fan hcol_bb h_last q_last hT_eq hr_ℓ
  subst x₁
  subst y₁
  have hP_ne : ¬ P.Nil := fun hnil ↦ F.otherVertex_ne s hnil.eq
  obtain ⟨w_p, e_prev, h_prev, P_init, hP_eq⟩ := exists_append_toWalk_of_not_nil P hP_ne
  have he_prev_P : e_prev ∈ P.edges := by
    rw [hP_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
    simp
  have he_prev_not_fan : e_prev ∉ F.edges := hP_not_fan e_prev he_prev_P
  have he_prev_T : e_prev ∈ T.edges := by
    rw [hT_split, Graph.Walk.edges_append]
    exact List.mem_append_left _ he_prev_P
  have hP_step := isKempeWalk_prefix_next hP_ne (hT_split ▸ hT.isKempeWalk)
  have hlast_P_eq : lastColorOfWalk γ_s 0 P = γ_s e_prev u := by
    rw [hP_eq, Graph.IsLink.toWalk_eq_cons,
      lastColorOfWalk_append_of_not_nil _ _ _ (by intro h; cases h), lastColorOfWalk_singleton]
  have hγs_eprev_u : γ_s e_prev u = -a := by
    have h1 : kempePerm c_s neg_sa (γ_s e_prev u) = -b := by
      rw [← hlast_P_eq, ← hP_step.2, hγs_ej_u]
    have harg := congrArg (kempePerm c_s neg_sa) h1
    rw [kempePerm_invol hc_s0 hneg_sa0, hperm_eq, kempePerm_apply_neg_right a hb0] at harg
    exact harg
  have hγs_eℓ_u : γ_s (F.edge ℓ) u = b := by
    dsimp only [γ_s]
    rw [F.edge_eq_getElem hℓ_len, fanShift_lt_at_hinge (hi := hℓ_len) hℓ_s,
      ← F.edge_eq_getElem hℓ_len, hr_ℓ]
  have h_only_three : ∀ e ∈ T.edges, (Sg.deleteEdges {e_s}).graph.Inc e u →
      e = F.edge ℓ ∨ e = e_prev ∨ e = F.edge j := fun e he heu ↦
    hT_ab.mem_three_of_inc_of_missing hγ_s.coloring ha0 hb0 ha_s hreq4
      h_last.inc_right h_prev.inc_right h_first.inc_left hγs_eℓ_u hγs_eprev_u hγs_ej_u he heu
  have hj_ne_ℓ : j ≠ ℓ := fun heq ↦ by
    subst j
    have h1 : -b = b := hγs_ej_u.symm.trans hγs_eℓ_u
    exact hb0 (by omega)
  have hej_ne_eℓ : F.edge j ≠ F.edge ℓ := fun heq ↦ hj_ne_ℓ (F.edge_inj hj_len hℓ_len heq)
  have hR_ne : ¬ R_tail.Nil := fun hnil ↦ F.otherVertex_ne j hnil.eq
  obtain ⟨w_r, e_end, h_end, Q, hR_eq⟩ := exists_append_toWalk_of_not_nil R_tail hR_ne
  have he_end_eq : e_end = F.edge ℓ := by
    have hgl1 : T.edges.getLast? = some (F.edge ℓ) := by
      rw [hT_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.getLast?_append]
      simp
    have hgl2 : T.edges.getLast? = some e_end := by
      rw [hT_split, hR_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons,
        Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
      rw [List.getLast?_append_of_ne_nil _ (by simp), ← List.cons_append,
        List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    exact Option.some.inj (hgl2.symm.trans hgl1)
  subst e_end
  have hw_r_eq : w_r = F.otherVertex ℓ := by
    have hl1 : Sg.graph.IsLink (F.edge ℓ) u w_r := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_end
      exact h_end.1.symm
    exact hl1.right_unique (F.isLink_edge ℓ)
  subst w_r
  have hnodup_T : (P.edges ++ F.edge j :: (Q.edges ++ [F.edge ℓ])).Nodup := by
    have htr := (Graph.Walk.isTrail_def _).mp hT.isTrail
    rwa [hT_split, hR_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_append, Graph.IsLink.edges_toWalk] at htr
  have hQ_not_fan : ∀ e ∈ Q.edges, e ∉ F.edges := by
    intro e he heF
    have hinc : (Sg.deleteEdges {e_s}).graph.Inc e u := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      refine ⟨F.inc_u e heF, fun heq ↦ ?_⟩
      have hmem := Q.edges_subset_edgeSet he
      rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff] at hmem
      exact hmem.2 heq
    have he_T : e ∈ T.edges := by
      rw [hT_split, hR_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons,
        Graph.Walk.edges_append]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))
    have hn_right := (List.nodup_append.mp hnodup_T).2
    have hn_cons := List.nodup_cons.mp hn_right.1
    have hn_Q := List.nodup_append.mp hn_cons.2
    rcases h_only_three e he_T hinc with rfl | rfl | rfl
    · exact hn_Q.2.2 _ he _ (by simp) rfl
    · exact he_prev_not_fan heF
    · exact hn_cons.1 (List.mem_append_left _ he)
  have hcj_eq : c (F.edge j) = signToInt (Sg.sign (F.edge j)) * b := by
    have hrj : fanReturnColor Sg c (F.edge j) = -b := by
      have h1 : γ_s (F.edge j) u = fanReturnColor Sg c (F.edge j) := by
        dsimp only [γ_s]
        rw [F.edge_eq_getElem hj_len, fanShift_lt_at_hinge (hi := hj_len) hj_s,
          ← F.edge_eq_getElem hj_len]
      exact h1.symm.trans hγs_ej_u
    calc c (F.edge j) = -(signToInt (Sg.sign (F.edge j))) * fanReturnColor Sg c (F.edge j) :=
        (neg_signToInt_mul_fanReturnColor Sg c (F.edge j)).symm
      _ = -(signToInt (Sg.sign (F.edge j))) * (-b) := by rw [hrj]
      _ = signToInt (Sg.sign (F.edge j)) * b := by simp
  have hγs_ej_vj :
      fanShift Sg u γ₀ c F F.lastIndex (F.edge j) (F.otherVertex j) = c (F.edge j) := by
    rw [F.edge_eq_getElem hj_len, fanShift_lt_at_other (hi := hj_len) hj_s,
      ← F.edge_eq_getElem hj_len]
  have hγs_eℓ_vℓ :
      fanShift Sg u γ₀ c F F.lastIndex (F.edge ℓ) (F.otherVertex ℓ) = c (F.edge ℓ) := by
    rw [F.edge_eq_getElem hℓ_len, fanShift_lt_at_other (hi := hℓ_len) hℓ_s,
      ← F.edge_eq_getElem hℓ_len]
  have hQ_ne : ¬ Q.Nil := by
    intro hnil
    have hkw := hT.isKempeWalk
    have hrew : T =
        (P.append (.cons (F.edge j) h_first Q)).append (.cons (F.edge ℓ) h_end .nil) := by
      have h1 : (P.append (.cons (F.edge j) h_first Q)).append (.cons (F.edge ℓ) h_end .nil) =
          P.append (.cons (F.edge j) h_first (Q.append h_end.toWalk)) := by
        rw [← Graph.Walk.append_assoc, Graph.Walk.cons_append, Graph.IsLink.toWalk_eq_cons]
      rw [h1, ← hR_eq, ← hT_split]
    rw [hrew] at hkw
    have hcon := kempeWalk_consecutive_of_nil hnil hkw
    rw [hperm_eq, hγs_ej_vj, hγs_eℓ_vℓ] at hcon
    have h1 : |c (F.edge ℓ)| = |b| := by
      rw [← abs_fanReturnColor Sg c (F.edge ℓ), hr_ℓ]
    have h2 : |kempePerm a b (c (F.edge j))| = |a| := by
      apply abs_kempePerm_of_abs_eq_right hb0
      rw [hcj_eq]
      cases Sg.sign (F.edge j) <;> simp
    exact habs (h2.symm.trans (hcon.symm ▸ h1))
  let t := min j ℓ
  have ht_le_j : t ≤ j := Nat.min_le_left j ℓ
  have ht_le_ℓ : t ≤ ℓ := Nat.min_le_right j ℓ
  have ht_s : t < s := lt_of_le_of_lt ht_le_j hj_s
  have ht_len : t < F.edges.length := by omega
  have _ : Finite E((Sg.deleteEdges {F.edge t}).graph) := finite_edgeSet_deleteEdges {F.edge t}
  have _ : (Sg.deleteEdges {F.edge t}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  let γ_t := fanShift Sg u γ₀ c F t
  have hγ_t := F.isZeroFree_fanShift_edge hc hγ₀ ht_len
  have hnot_et : ∀ e ∈ Q.edges, e ∉ ({F.edge t} : Set β) := fun e he hmem ↦
    hQ_not_fan e he ((Set.mem_singleton_iff.mp hmem) ▸ F.mem_edges t)
  let Q_t := transferWalkDeleteEdges Q hnot_et
  have hagree_t : ∀ e ∈ Q.edges, ∀ w, γ_t e w = γ_s e w := fun e he w ↦
    (fanShift_eq_of_notMem_fan F (hQ_not_fan e he) w).trans
      (fanShift_eq_of_notMem_fan F (hQ_not_fan e he) w).symm
  let sa_j := signToInt (Sg.sign (F.edge j)) * a
  have hsa_j0 : sa_j ≠ 0 := mul_ne_zero (signToInt_ne_zero _) ha0
  have hcj0 : c (F.edge j) ≠ 0 := by
    rw [hcj_eq]
    exact mul_ne_zero (signToInt_ne_zero _) hb0
  have hperm_j : ∀ z, kempePerm (c (F.edge j)) sa_j z = kempePerm c_s neg_sa z := fun z ↦ by
    dsimp only [sa_j]
    rw [hcj_eq, kempePerm_signToInt_mul_both (Sg.sign (F.edge j)) hb0 ha0, kempePerm_comm,
      hperm_eq]
  have hT_rew2 : T = (P.append (.cons (F.edge j) h_first .nil)).append (Q.append h_end.toWalk) := by
    have h1 : (P.append (.cons (F.edge j) h_first .nil)).append (Q.append h_end.toWalk) =
        P.append (.cons (F.edge j) h_first (Q.append h_end.toWalk)) := by
      rw [← Graph.Walk.append_assoc, Graph.Walk.cons_append, Graph.Walk.nil_append]
    rw [h1, ← hR_eq, ← hT_split]
  have hkw_T2 := hT.isKempeWalk
  rw [hT_rew2, isKempeWalk_append_iff] at hkw_T2
  have hQ_tail := isKempeWalk_prefix_next hQ_ne (by
    rw [← Graph.IsLink.toWalk_eq_cons]
    exact hkw_T2.2)
  have hQ_first : firstColorOfWalk γ_s 0 Q = sa_j := by
    have hreq := hkw_T2.2
    have hne_pref : ¬ (P.append (.cons (F.edge j) h_first .nil)).Nil := by
      intro hnil
      have hl : (P.append (.cons (F.edge j) h_first .nil)).length = 0 :=
        (Graph.Walk.length_eq_zero_iff).mpr hnil
      rw [Graph.Walk.length_append, Graph.Walk.length_cons] at hl
      omega
    rw [nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hne_pref,
      lastColorOfWalk_append_of_not_nil _ _ _ (fun h ↦ F.otherVertex_ne j h.eq.symm),
      lastColorOfWalk_singleton, hγs_ej_vj] at hreq
    have hQ_pref : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s c_s neg_sa Q
        (kempePerm c_s neg_sa (c (F.edge j))) := by
      rw [isKempeWalk_append_iff] at hreq
      exact hreq.1
    have hkperm : kempePerm a b (signToInt (Sg.sign (F.edge j)) * b) = sa_j := by
      dsimp only [sa_j]
      cases Sg.sign (F.edge j) <;> simp [hb0]
    rw [hQ_pref.firstColorOfWalk_eq hQ_ne, hperm_eq, hcj_eq, hkperm]
  have hQt_kw : IsKempeWalk (Sg.deleteEdges {F.edge t}).graph γ_t (c (F.edge j)) sa_j Q_t sa_j := by
    have h := (isKempeWalk_transferWalkDeleteEdges_iff Q hnot_et hagree_t hperm_j).mpr hQ_tail.1
    rwa [hQ_first] at h
  have hQt_last : kempePerm (c (F.edge j)) sa_j (lastColorOfWalk γ_t 0 Q_t) = c (F.edge ℓ) := by
    rw [lastColorOfWalk_transferWalkDeleteEdges 0 Q hnot_et hagree_t, hperm_j, ← hQ_tail.2]
    exact hγs_eℓ_vℓ
  have hcj_miss_t := F.mem_missingColors_fanShift_other_edge hc ht_le_j hj_len
  have hcℓ_miss_t := F.mem_missingColors_fanShift_other_edge hc ht_le_ℓ hℓ_len
  have hQ_trail : Q.IsTrail := by
    have htr := isTrail_append_right (hT_split ▸ hT.isTrail)
    rw [Graph.Walk.isTrail_def, Graph.Walk.edges_cons] at htr
    exact isTrail_append_left (hR_eq ▸ (Graph.Walk.isTrail_def _).mpr (List.nodup_cons.mp htr).2)
  have hQt_max : IsMaximalKempeChain (Sg.deleteEdges {F.edge t}) γ_t (c (F.edge j)) sa_j
      (F.otherVertex j) (F.otherVertex ℓ) Q_t :=
    isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hQ_ne)
      ((isTrail_transferWalkDeleteEdges_iff _ _).mpr hQ_trail) hQt_kw (hQt_last ▸ hcℓ_miss_t)
  have hsaj_pres_t :
      sa_j ∈ presentColors (Sg.deleteEdges {F.edge t}).graph γ_t (F.otherVertex j) := by
    obtain ⟨v'', f, hf, _, hQ_cons⟩ := cons_of_not_nil Q hQ_ne
    have hf_mem : f ∈ Q.edges := by rw [hQ_cons, Graph.Walk.edges_cons]; simp
    have hf_inc : (Sg.deleteEdges {F.edge t}).graph.Inc f (F.otherVertex j) := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      have h1 := hf.inc_left
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
      exact ⟨h1.1, fun heq ↦ hnot_et f hf_mem (Set.mem_singleton_iff.mpr heq)⟩
    have hf_col : γ_t f (F.otherVertex j) = sa_j := by
      rw [hagree_t f hf_mem (F.otherVertex j)]
      have hfc : firstColorOfWalk γ_s 0 Q = γ_s f (F.otherVertex j) := by
        rw [hQ_cons, firstColorOfWalk_cons]
      exact hfc.symm.trans hQ_first
    exact mem_presentColors_iff.mpr ⟨f, hf_inc, hf_col⟩
  let ψ := swapOnWalk γ_t (c (F.edge j)) sa_j Q_t
  have hψ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge t}) k ψ :=
    hγ_t.swap_of_isMaximalKempeChain hQt_max hcj_miss_t hsaj_pres_t
  have ha_t := F.mem_missingColors_fanShift_hinge_edge ht_len ha
  have ha_ψ : a ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k ψ u := by
    rw [swapOnWalk_missingColors_of_ne hγ_t.coloring hcj0 hsa_j0 hQt_max
      (F.otherVertex_ne j).symm (F.otherVertex_ne ℓ).symm]
    exact ha_t
  have hsaj_ψ : sa_j ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k ψ (F.otherVertex j) :=
    swapOnWalk_mem_missingColors_start hγ_t.coloring hcj0 hsa_j0 hQt_max hcj_miss_t hsaj_pres_t
  have hlast_ψ : lastColorOfWalk γ_t 0 Q_t ∈
      missingColors (Sg.deleteEdges {F.edge t}).graph k ψ (F.otherVertex ℓ) :=
    swapOnWalk_mem_missingColors_end hγ_t.coloring hcj0 hsa_j0 hQt_max hcj_miss_t hsaj_pres_t
  have hlast_val : lastColorOfWalk γ_t 0 Q_t = -(signToInt (Sg.sign (F.edge ℓ))) * a := by
    have harg := congrArg (kempePerm (c (F.edge j)) sa_j) hQt_last
    rw [kempePerm_invol hcj0 hsa_j0, hperm_j, hperm_eq] at harg
    have hcℓ_eq : c (F.edge ℓ) = -(signToInt (Sg.sign (F.edge ℓ))) * b := by
      calc c (F.edge ℓ) = -(signToInt (Sg.sign (F.edge ℓ))) * fanReturnColor Sg c (F.edge ℓ) :=
          (neg_signToInt_mul_fanReturnColor Sg c (F.edge ℓ)).symm
        _ = -(signToInt (Sg.sign (F.edge ℓ))) * b := by rw [hr_ℓ]
    rw [hcℓ_eq, kempePerm_neg_signToInt_mul ha0 hb0, kempePerm_apply_right] at harg
    exact harg
  rcases min_choice j ℓ with hmin | hmin
  · have ht_eq : t = j := hmin
    have hsaj_t : sa_j ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k ψ (F.otherVertex t) := by
      simpa only [ht_eq] using hsaj_ψ
    have habs_saj : |a| = |sa_j| := by dsimp only [sa_j]; cases Sg.sign (F.edge j) <;> simp
    exact contradict_equal_abs F hno hψ ha_ψ hsaj_t habs_saj
  · have ht_eq : t = ℓ := hmin
    rw [hlast_val] at hlast_ψ
    have hlast_t : -(signToInt (Sg.sign (F.edge ℓ))) * a ∈
        missingColors (Sg.deleteEdges {F.edge t}).graph k ψ (F.otherVertex t) := by
      simpa only [ht_eq] using hlast_ψ
    have habs_last : |a| = |-(signToInt (Sg.sign (F.edge ℓ))) * a| := by simp
    exact contradict_equal_abs F hno hψ ha_ψ hlast_t habs_last

/-- Corollary `\label{co:extension}` (`extension_corollary`): let `Σ = (G, σ)` be a finite loopless
signed multigraph with `e₀ = u v₀ ∈ E(G)`, and let `k` be a positive even integer. If `Σ - e₀`
admits a zero-free `k`-edge-coloring and the local degree bounds (Eq. `\label{eq:localdegree}`)
`d_G(u) ≤ k` and `d_G(v) + μ_G(u, v) ≤ k` (for all `v ∈ N_G(u)`) hold, then `Σ` admits a zero-free
`k`-edge-coloring. -/
theorem extension_corollary {Sg : SignedGraph α β} [Sg.graph.Loopless] [Finite E(Sg.graph)]
    {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    {e₀ : β} {u v₀ : α} (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    (hcol₀ : ∃ γ₀, IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    (hdeg_u : Sg.graph.incidenceCount u ≤ k)
    (hdeg_nbhd : ∀ v, Sg.graph.Adj u v →
      Sg.graph.incidenceCount v + Sg.graph.edgeMultiplicity u v ≤ k) :
    ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ := by
  obtain ⟨γ₀, hγ₀⟩ := hcol₀
  have hcond_any : ∀ (e : β) (γ : β → α → ℤ),
      IsSignedEdgeColoring (Sg.deleteEdges {e}) k γ →
      AssignmentCondition Sg k e u γ := by
    intro e γ hγ
    rw [assignmentCondition_iff]
    intro v hadj
    have hge := card_missingColors_deleteEdges_singleton_ge hγ v
    have hnb := hdeg_nbhd v hadj
    omega
  have hne_u : (missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u).Nonempty := by
    rw [← Finset.card_pos, SignedGraph.graph_deleteEdges,
      card_missingColors_deleteEdges_singleton_of_inc hγ₀.coloring hlink₀.inc_left hdeg_u]
    omega
  obtain ⟨e', v', ψ, a', d', hlink', hψ, ha', hd', habs'⟩ :=
    extension_lemma_two hk_pos hk_even hlink₀ hγ₀ (hcond_any e₀ γ₀ hγ₀.coloring) hne_u
  exact extension_lemma_one hk_pos hk_even hlink' hψ (hcond_any e' ψ hψ.coloring) ha' hd' habs'

end LemmaTwo

end Papers.arxiv_2609_33108
