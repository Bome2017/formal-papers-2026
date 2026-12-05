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

public import Papers.arxiv_2609_33108.ExtensionLemmaOneClaims

/-!
# Extension Lemma I

This module completes the proof of Lemma `\label{le:1}` (Section 3) of You Lu, Jingru Zhao, and
Li Zhang, *Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`):

- `le1_form_b_contradiction`: rules out form `(b)` (`T = P e_j u e_0 Q e_ℓ u`) via the parallel
  Kempe swaps on `P` in `γ_j` and `γ_0` and the secondary chain
  `S = K_{σ(e_j)a, -σ(e_j)a}^{γ_j'}(v_j, u)`.
- `extension_lemma_one` (Lemma `\label{le:1}`): under Eq. `(2)`, if `a ∈ \overline{C}_{γ₀}(u)` and
  `d ∈ \overline{C}_{γ₀}(v₀)` satisfy `|a| = |d|`, then `Σ` admits a zero-free `k`-edge-coloring.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

section LemmaOne

variable {α : Type u} {β : Type v}

/-- Elimination of form `(b)` (`T = P e_j u e_0 Q e_ℓ u`) in the proof of Lemma `\label{le:1}`:
swapping `P` in `γ_j` and `γ₀` produces colorings `γ_j'` and `η`, and analyzing the Kempe chain
`S = K_{σ(e_j)a, -σ(e_j)a}^{γ_j'}(v_j, w')` yields a zero-free `k`-edge-coloring of `Σ`,
contradicting `hno`. -/
theorem le1_form_b_contradiction {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u v₀ : α}
    (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {c : β → ℤ} (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    (hc0 : c e₀ = signToInt (Sg.sign e₀) * a)
    {ℓ j : ℕ} (hℓ_j : ℓ < j) (hj_s : j < F.lastIndex)
    (habs : |a| ≠ |fanReturnColor Sg c (F.edge F.lastIndex)|)
    (hγj_u : fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u =
      -fanReturnColor Sg c (F.edge F.lastIndex))
    {P : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk
      (F.otherVertex F.lastIndex) (F.otherVertex j)}
    {Q : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk v₀ (F.otherVertex ℓ)}
    (h₁ : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink (F.edge j) (F.otherVertex j) u)
    (h₂ : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink e₀ u v₀)
    (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
      (F.edge ℓ) (F.otherVertex ℓ) u)
    (hT : IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
      (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
      (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a) (F.otherVertex F.lastIndex) u
      ((P.append (.cons (F.edge j) h₁ (.cons e₀ h₂ Q))).append h_last.toWalk))
    (hP_not_fan : ∀ e ∈ P.edges, e ∉ F.edges) : False := by
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let e_j := F.edge j
  let v_j := F.otherVertex j
  let c_j := c e_j
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let γ_j := fanShift Sg u γ₀ c F j
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  let sa_j := signToInt (Sg.sign e_j) * a
  let neg_saj := -(signToInt (Sg.sign e_j)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hj_len : j < F.edges.length := by omega
  have h0_lt_j : 0 < j := Nat.zero_le ℓ |>.trans_lt hℓ_j
  have hes_eq : F.edge s = F.edges[s] := F.edge_eq_getElem hs_lt
  have hej_eq : F.edge j = F.edges[j] := F.edge_eq_getElem hj_len
  have he0_eq : F.edge 0 = e₀ := F.head_edge
  have hv0_eq : F.otherVertex 0 = v₀ := F.otherVertex_zero_eq hlink₀
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : Finite E((Sg.deleteEdges {e_j}).graph) := finite_edgeSet_deleteEdges {e_j}
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have _ : (Sg.deleteEdges {e_j}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have _ : (Sg.deleteEdges {e₀}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_s}) k γ_s := by
    have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ hs_lt
    rwa [← hes_eq] at h
  have hγ_j : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_j}) k γ_j := by
    have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ hj_len
    rwa [← hej_eq] at h
  have ha_s : a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s u := by
    have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) hs_lt
    rw [← hes_eq] at h
    exact h.symm ▸ ha
  have ha_j : a ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j u := by
    have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) hj_len
    rw [← hej_eq] at h
    exact h.symm ▸ ha
  have hc_s : c_s ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc le_rfl hs_lt
    rwa [← hes_eq] at h
  have ha0 : a ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even ha_s
  have hc_s0 : c_s ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even hc_s
  have hb0 : b ≠ 0 := by
    intro hb0
    have hcs0 : c_s = 0 := by
      calc c_s = -(signToInt (Sg.sign e_s)) * b :=
          (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
        _ = 0 := by rw [hb0, mul_zero]
    exact hc_s0 hcs0
  have hneg_sa0 : neg_sa ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (signToInt_ne_zero _)) ha0
  have hsa_j0 : sa_j ≠ 0 := mul_ne_zero (signToInt_ne_zero _) ha0
  have hneg_saj0 : neg_saj ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (signToInt_ne_zero _)) ha0
  have hperm_eq : ∀ z, kempePerm c_s neg_sa z = kempePerm a b z := fun z ↦ by
    have hcs_eq : c_s = -(signToInt (Sg.sign e_s)) * b :=
      (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
    dsimp only [neg_sa]
    rw [hcs_eq, kempePerm_neg_signToInt_mul_both (Sg.sign e_s) hb0 ha0, kempePerm_comm]
  have hγs_ej : γ_s e_j v_j = c_j := by
    dsimp only [γ_s, e_j]
    rw [hej_eq, fanShift_lt_at_other (hi := hj_len) hj_s, ← hej_eq]
  have hcj_eq : c_j = signToInt (Sg.sign e_j) * b := by
    have hrj : fanReturnColor Sg c e_j = -b := by
      have h1 : γ_s e_j u = fanReturnColor Sg c e_j := by
        dsimp only [γ_s, e_j]
        rw [hej_eq, fanShift_lt_at_hinge (hi := hj_len) hj_s, ← hej_eq]
      exact h1.symm.trans hγj_u
    calc c_j = -(signToInt (Sg.sign e_j)) * fanReturnColor Sg c e_j :=
        (neg_signToInt_mul_fanReturnColor Sg c e_j).symm
      _ = -(signToInt (Sg.sign e_j)) * (-b) := by rw [hrj]
      _ = signToInt (Sg.sign e_j) * b := by simp
  have hP_ne : ¬ P.Nil := by
    intro hnil
    have hkw := hT.isKempeWalk
    have hrew : (P.append (.cons e_j h₁ (.cons e₀ h₂ Q))).append h_last.toWalk =
        P.append ((Graph.Walk.cons e_j h₁ (.cons e₀ h₂ Q)).append h_last.toWalk) := by
      rw [← Graph.Walk.append_assoc]
    rw [hrew, isKempeWalk_append_nil hnil, Graph.Walk.cons_append, isKempeWalk_cons] at hkw
    have hcol1 : γ_s e_j v_j = neg_sa := hkw.1
    have habs_eq : |a| = |b| := by
      have h1 : |c_j| = |b| := by
        rw [hcj_eq]
        cases Sg.sign e_j <;> simp
      have h2 : |neg_sa| = |a| := by simp [neg_sa]
      rw [← h2, ← hcol1, hγs_ej, h1]
    exact habs habs_eq
  have hP_trail : P.IsTrail := isTrail_append_left (isTrail_append_left hT.isTrail)
  have he0_mem : e₀ ∈ F.edges := by
    have h := F.mem_edges 0
    rwa [he0_eq] at h
  have hnot_ej : ∀ e ∈ P.edges, e ∉ ({e_j} : Set β) := fun e he hmem ↦
    hP_not_fan e he ((Set.mem_singleton_iff.mp hmem) ▸ F.mem_edges j)
  have hnot_e0 : ∀ e ∈ P.edges, e ∉ ({e₀} : Set β) := fun e he hmem ↦
    hP_not_fan e he ((Set.mem_singleton_iff.mp hmem) ▸ he0_mem)
  let P_j := transferWalkDeleteEdges P hnot_ej
  let P_0 := transferWalkDeleteEdges P hnot_e0
  have hagree_j : ∀ e ∈ P.edges, ∀ w, γ_j e w = γ_s e w := fun e he w ↦
    (fanShift_eq_of_notMem_fan F (hP_not_fan e he) w).trans
      (fanShift_eq_of_notMem_fan F (hP_not_fan e he) w).symm
  have hagree_0 : ∀ e ∈ P.edges, ∀ w, γ₀ e w = γ_s e w := fun e he w ↦
    (fanShift_eq_of_notMem_fan F (hP_not_fan e he) w).symm
  have hT_assoc : (P.append (.cons e_j h₁ (.cons e₀ h₂ Q))).append h_last.toWalk =
      P.append (.cons e_j h₁ ((Graph.Walk.cons e₀ h₂ Q).append h_last.toWalk)) := by
    rw [← Graph.Walk.append_assoc, Graph.Walk.cons_append]
  have hP_mid := isKempeWalk_prefix_next hP_ne (hT_assoc ▸ hT.isKempeWalk)
  have hP_first : firstColorOfWalk γ_s 0 P = neg_sa := by
    have hfc := firstColorOfWalk_append_of_not_nil γ_s 0 hP_ne
      (.cons e_j h₁ ((Graph.Walk.cons e₀ h₂ Q).append h_last.toWalk))
    rw [← hT_assoc] at hfc
    exact hfc.symm.trans (hT.isKempeWalk.firstColorOfWalk_eq hT.not_nil)
  have hPj_kw : IsKempeWalk (Sg.deleteEdges {e_j}).graph γ_j c_s neg_sa P_j neg_sa := by
    have h := (isKempeWalk_transferWalkDeleteEdges_iff P hnot_ej hagree_j (fun _ ↦ rfl)).mpr
      hP_mid.1
    rwa [hP_first] at h
  have hP0_kw : IsKempeWalk (Sg.deleteEdges {e₀}).graph γ₀ c_s neg_sa P_0 neg_sa := by
    have h := (isKempeWalk_transferWalkDeleteEdges_iff P hnot_e0 hagree_0 (fun _ ↦ rfl)).mpr
      hP_mid.1
    rwa [hP_first] at h
  have hPj_last : kempePerm c_s neg_sa (lastColorOfWalk γ_j 0 P_j) = c_j := by
    rw [lastColorOfWalk_transferWalkDeleteEdges 0 P hnot_ej hagree_j, ← hP_mid.2]
    exact hγs_ej
  have hP0_last : kempePerm c_s neg_sa (lastColorOfWalk γ₀ 0 P_0) = c_j := by
    rw [lastColorOfWalk_transferWalkDeleteEdges 0 P hnot_e0 hagree_0, ← hP_mid.2]
    exact hγs_ej
  have hlast_P_val : lastColorOfWalk γ_s 0 P = sa_j := by
    have h1 : kempePerm c_s neg_sa (lastColorOfWalk γ_s 0 P) = c_j :=
      hP_mid.2.symm.trans hγs_ej
    have harg := congrArg (kempePerm c_s neg_sa) h1
    rw [kempePerm_invol hc_s0 hneg_sa0, hperm_eq, hcj_eq] at harg
    rw [harg]
    dsimp only [sa_j]
    cases Sg.sign e_j <;> simp [hb0]
  have hlast_Pj_val : lastColorOfWalk γ_j 0 P_j = sa_j :=
    (lastColorOfWalk_transferWalkDeleteEdges 0 P hnot_ej hagree_j).trans hlast_P_val
  have hlast_P0_val : lastColorOfWalk γ₀ 0 P_0 = sa_j :=
    (lastColorOfWalk_transferWalkDeleteEdges 0 P hnot_e0 hagree_0).trans hlast_P_val
  have hcj_miss_j : c_j ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j v_j := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc le_rfl hj_len
    rwa [← hej_eq] at h
  have hcj_miss_0 : c_j ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v_j :=
    hc.mem_missingColors (F.isLink_edge j)
  have hcs_miss_j : c_s ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j v_s := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc hj_s.le hs_lt
    rwa [← hej_eq, ← hes_eq] at h
  have hcs_miss_0 : c_s ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v_s :=
    hc.mem_missingColors (F.isLink_edge s)
  have hPj_max : IsMaximalKempeChain (Sg.deleteEdges {e_j}) γ_j c_s neg_sa v_s v_j P_j :=
    isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hP_ne)
      ((isTrail_transferWalkDeleteEdges_iff _ _).mpr hP_trail) hPj_kw (hPj_last ▸ hcj_miss_j)
  have hP0_max : IsMaximalKempeChain (Sg.deleteEdges {e₀}) γ₀ c_s neg_sa v_s v_j P_0 :=
    isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hP_ne)
      ((isTrail_transferWalkDeleteEdges_iff _ _).mpr hP_trail) hP0_kw (hP0_last ▸ hcj_miss_0)
  obtain ⟨v_f, f₁, hf₁, q_f, hP_cons⟩ := cons_of_not_nil P hP_ne
  have hf₁_mem : f₁ ∈ P.edges := by rw [hP_cons, Graph.Walk.edges_cons]; simp
  have hf₁_col : γ_s f₁ v_s = neg_sa := by
    have hfc : firstColorOfWalk γ_s 0 P = γ_s f₁ v_s := by rw [hP_cons, firstColorOfWalk_cons]
    exact hfc.symm.trans hP_first
  have hneg_pres_j : neg_sa ∈ presentColors (Sg.deleteEdges {e_j}).graph γ_j v_s := by
    have hf₁_inc : (Sg.deleteEdges {e_j}).graph.Inc f₁ v_s := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      have h1 := hf₁.inc_left
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
      exact ⟨h1.1, fun heq ↦ hnot_ej f₁ hf₁_mem (Set.mem_singleton_iff.mpr heq)⟩
    exact mem_presentColors_iff.mpr ⟨f₁, hf₁_inc, (hagree_j f₁ hf₁_mem v_s).trans hf₁_col⟩
  have hneg_pres_0 : neg_sa ∈ presentColors (Sg.deleteEdges {e₀}).graph γ₀ v_s := by
    have hf₁_inc : (Sg.deleteEdges {e₀}).graph.Inc f₁ v_s := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      have h1 := hf₁.inc_left
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
      exact ⟨h1.1, fun heq ↦ hnot_e0 f₁ hf₁_mem (Set.mem_singleton_iff.mpr heq)⟩
    exact mem_presentColors_iff.mpr ⟨f₁, hf₁_inc, (hagree_0 f₁ hf₁_mem v_s).trans hf₁_col⟩
  let γ_j' := swapOnWalk γ_j c_s neg_sa P_j
  let η := swapOnWalk γ₀ c_s neg_sa P_0
  have hγ_j' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_j}) k γ_j' :=
    hγ_j.swap_of_isMaximalKempeChain hPj_max hcs_miss_j hneg_pres_j
  have hη : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k η :=
    hγ₀.swap_of_isMaximalKempeChain hP0_max hcs_miss_0 hneg_pres_0
  have ha_j' : a ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j' u := by
    rw [swapOnWalk_missingColors_of_ne hγ_j.coloring hc_s0 hneg_sa0 hPj_max
      (F.otherVertex_ne s).symm (F.otherVertex_ne j).symm]
    exact ha_j
  have hsaj_miss_j' : sa_j ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j' v_j := by
    rw [← hlast_Pj_val]
    exact swapOnWalk_mem_missingColors_end hγ_j.coloring hc_s0 hneg_sa0 hPj_max hcs_miss_j
      hneg_pres_j
  have ha_η : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k η u := by
    rw [swapOnWalk_missingColors_of_ne hγ₀.coloring hc_s0 hneg_sa0 hP0_max
      (F.otherVertex_ne s).symm (F.otherVertex_ne j).symm]
    exact ha
  have hsaj_miss_η : sa_j ∈ missingColors (Sg.deleteEdges {e₀}).graph k η v_j := by
    rw [← hlast_P0_val]
    exact swapOnWalk_mem_missingColors_end hγ₀.coloring hc_s0 hneg_sa0 hP0_max hcs_miss_0
      hneg_pres_0
  have hc0_miss_η : signToInt (Sg.sign e₀) * a ∈
      missingColors (Sg.deleteEdges {e₀}).graph k η v₀ := by
    have hc0_miss_0 : signToInt (Sg.sign e₀) * a ∈
        missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v₀ :=
      hc0 ▸ hc.mem_missingColors hlink₀
    refine swapOnWalk_mem_missingColors_of_ne hγ₀.coloring hc_s0 hneg_sa0 hP0_max
      hcs_miss_0 hneg_pres_0 hc0_miss_0 ?_ ?_
    · intro heq
      have h1 : |signToInt (Sg.sign e₀) * a| = |a| := by cases Sg.sign e₀ <;> simp
      have h2 : |c_s| = |b| := by
        dsimp only [c_s]
        rw [← abs_fanReturnColor]
      exact habs (h1.symm.trans ((congrArg abs heq).trans h2))
    · rw [hP0_last]
      intro heq
      have h1 : |signToInt (Sg.sign e₀) * a| = |a| := by cases Sg.sign e₀ <;> simp
      have h2 : |c_j| = |b| := by rw [hcj_eq]; cases Sg.sign e_j <;> simp
      exact habs (h1.symm.trans ((congrArg abs heq).trans h2))
  have hnegsaj_pres_j' : neg_saj ∈ presentColors (Sg.deleteEdges {e_j}).graph γ_j' v_j := by
    by_contra hnot
    have hmiss : neg_saj ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j' v_j := by
      refine (mem_missingColors_iff_notMem_presentColors ?_).mpr hnot
      have hak := mem_colorSet_of_mem_missingColors ha_j'
      exact (neg_signToInt_mul_mem_colorSet_iff (Sg.sign e_j)).mpr hak
    exact contradict_of_missing_pair F hno hγ_j' ha_j' hmiss
  obtain ⟨w', S, hS⟩ := exists_kempeChain (Sg.deleteEdges {e_j}) γ_j' sa_j neg_saj v_j
    hnegsaj_pres_j'
  let γ_j'' := swapOnWalk γ_j' sa_j neg_saj S
  have hγ_j'' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_j}) k γ_j'' :=
    hγ_j'.swap_of_isMaximalKempeChain hS hsaj_miss_j' hnegsaj_pres_j'
  have hnegsaj_miss_j'' : neg_saj ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j'' v_j :=
    swapOnWalk_mem_missingColors_start hγ_j'.coloring hsa_j0 hneg_saj0 hS hsaj_miss_j'
      hnegsaj_pres_j'
  have ha_pres_j'' : a ∈ presentColors (Sg.deleteEdges {e_j}).graph γ_j'' u := by
    by_contra hnot
    have ha_miss_j'' : a ∈ missingColors (Sg.deleteEdges {e_j}).graph k γ_j'' u :=
      (mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors ha_j')).mpr hnot
    exact contradict_of_missing_pair F hno hγ_j'' ha_miss_j'' hnegsaj_miss_j''
  have hw' : w' = u := by
    by_contra hw'u
    have hvj_ne_u : u ≠ v_j := (F.otherVertex_ne j).symm
    have hpeq := swapOnWalk_presentColors_of_ne hγ_j'.coloring hsa_j0 hneg_saj0 hS hvj_ne_u
      (Ne.symm hw'u)
    rw [hpeq] at ha_pres_j''
    exact (mem_missingColors_iff_notMem_presentColors
      (mem_colorSet_of_mem_missingColors ha_j')).mp ha_j' ha_pres_j''
  subst w'
  have hperm_S : ∀ z, kempePerm sa_j neg_saj z = kempePerm a (-a) z := fun z ↦ by
    have hneg_eq : neg_saj = -sa_j := by simp [neg_saj, sa_j, neg_mul]
    rw [hneg_eq]
    refine kempePerm_neg_right_of_abs_eq ?_ z
    dsimp only [sa_j]
    cases Sg.sign e_j <;> simp
  have hlast_S : lastColorOfWalk γ_j' 0 S = -a := by
    have hvj_ne_u : v_j ≠ u := F.otherVertex_ne j
    have hpeq := swapOnWalk_presentColors_of_ne_ends_end hγ_j'.coloring hsa_j0 hneg_saj0 hS
      hsaj_miss_j' hnegsaj_pres_j' hvj_ne_u
    rw [hpeq, Finset.mem_insert, Finset.mem_sdiff] at ha_pres_j''
    rcases ha_pres_j'' with h_eq | ⟨ha_old, _⟩
    · have h1 : kempePerm a (-a) (lastColorOfWalk γ_j' 0 S) = a := by
        rw [← hperm_S]
        exact h_eq.symm
      have harg := congrArg (kempePerm a (-a)) h1
      simpa [kempePerm_invol ha0 (neg_ne_zero.mpr ha0)] using harg
    · exact ((mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors ha_j')).mp ha_j' ha_old).elim
  obtain ⟨w₀, e_lastS, h_lastS, S_pre, hS_eq, _, h_lastS_col⟩ := hS.exists_last_edge
  have he0_ne_ej : e₀ ≠ e_j := by
    intro heq
    have := F.edge_inj F.length_pos hj_len (he0_eq.trans heq)
    omega
  have he0_not_Pj : e₀ ∉ P_j.edges := by
    rw [edges_transferWalkDeleteEdges]
    exact fun h ↦ hP_not_fan e₀ h he0_mem
  have he0_inc_j : (Sg.deleteEdges {e_j}).graph.Inc e₀ u := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
    exact ⟨hlink₀.inc_left, he0_ne_ej⟩
  have hγj'_e0_u : γ_j' e₀ u = -a := by
    have h0 : γ_j (F.edges[0]'F.length_pos) u = -a := by
      dsimp only [γ_j]
      rw [fanShift_lt_at_hinge (hi := F.length_pos) h0_lt_j, F.getElem_zero, fanReturnColor_def,
        hc0]
      cases Sg.sign e₀ <;> simp
    rw [F.getElem_zero] at h0
    dsimp only [γ_j']
    rw [swapOnWalk_eq_of_notMem _ _ _ he0_not_Pj, h0]
  have he_lastS_eq : e_lastS = e₀ :=
    hγ_j'.coloring.inj_at_vertex h_lastS.inc_right he0_inc_j
      (h_lastS_col.trans (hlast_S.trans hγj'_e0_u.symm))
  subst e_lastS
  have hw₀_eq : w₀ = v₀ := by
    have hl : Sg.graph.IsLink e₀ u w₀ := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_lastS
      exact h_lastS.1.symm
    exact hl.right_unique hlink₀
  subst w₀
  have he0_not_Spre : e₀ ∉ S_pre.edges := by
    have htr := hS.isTrail
    rw [hS_eq, Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk,
      List.nodup_append] at htr
    exact fun hmem ↦ htr.2.2 e₀ hmem e₀ (by simp) rfl
  have hγj'_e0_v0 : γ_j' e₀ v₀ = signToInt (Sg.sign e₀) * a := by
    have h0 : γ_j (F.edges[0]'F.length_pos) v₀ = signToInt (Sg.sign e₀) * a := by
      dsimp only [γ_j]
      rw [fanShift_lt_of_ne F.length_pos h0_lt_j hlink₀.ne.symm, F.getElem_zero, hc0]
    rw [F.getElem_zero] at h0
    dsimp only [γ_j']
    rw [swapOnWalk_eq_of_notMem _ _ _ he0_not_Pj, h0]
  by_cases hSnil : S_pre.Nil
  · have hvj_eq : v_j = v₀ := hSnil.eq
    have hkwS := hS.isKempeWalk
    rw [hS_eq, isKempeWalk_append_nil hSnil, Graph.IsLink.toWalk_eq_cons,
      isKempeWalk_cons] at hkwS
    have hcol_eq : neg_saj = signToInt (Sg.sign e₀) * a :=
      hkwS.1.symm.trans (hvj_eq ▸ hγj'_e0_v0)
    have hsaj_eq : sa_j = -(signToInt (Sg.sign e₀)) * a := by
      have h1 : sa_j = -neg_saj := by simp [sa_j, neg_saj]
      rw [h1, hcol_eq]
      simp [neg_mul]
    have hmiss_v0 : -(signToInt (Sg.sign e₀)) * a ∈
        missingColors (Sg.deleteEdges {e₀}).graph k η v₀ := by
      rw [← hsaj_eq, ← hvj_eq]
      exact hsaj_miss_η
    have hη' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge 0}) k η := by
      rwa [he0_eq]
    have ha_η' : a ∈ missingColors (Sg.deleteEdges {F.edge 0}).graph k η u := by
      rwa [he0_eq]
    have hmiss_v0' : -(signToInt (Sg.sign (F.edge 0))) * a ∈
        missingColors (Sg.deleteEdges {F.edge 0}).graph k η (F.otherVertex 0) := by
      rwa [he0_eq, hv0_eq]
    exact contradict_of_missing_pair F hno hη' ha_η' hmiss_v0'
  · have hSpre_avoid_u : ∀ e ∈ S_pre.edges, ¬ (Sg.deleteEdges {e_j}).graph.Inc e u := by
      intro e he heu
      have he_S : e ∈ S.edges := by
        rw [hS_eq, Graph.Walk.edges_append]
        exact List.mem_append_left _ he
      have he0_S : e₀ ∈ S.edges := by
        rw [hS_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
        simp
      have hS_neg : IsKempeWalk (Sg.deleteEdges {e_j}).graph γ_j' a (-a) S neg_saj :=
        (isKempeWalk_perm_congr γ_j' hperm_S).mp hS.isKempeWalk
      have hreq_neg : neg_saj = a ∨ neg_saj = -a ∨ neg_saj = -a ∨ neg_saj = -(-a) := by
        dsimp only [neg_saj]
        cases Sg.sign e_j <;> simp
      have heq := hS_neg.eq_of_inc_of_neg_missing hγ_j'.coloring ha0 ha_j' hreq_neg
        he0_S h_lastS.inc_right he_S heu
      exact he0_not_Spre (heq ▸ he)
    have hSpre_not_fan : ∀ e ∈ S_pre.edges, e ∉ F.edges := by
      intro e he heF
      have hinc_j : (Sg.deleteEdges {e_j}).graph.Inc e u := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
        refine ⟨F.inc_u e heF, fun heq ↦ ?_⟩
        have hmem := S_pre.edges_subset_edgeSet he
        rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff] at hmem
        exact hmem.2 heq
      exact hSpre_avoid_u e he hinc_j
    have hSpre_not_e0 : ∀ e ∈ S_pre.edges, e ∉ ({e₀} : Set β) := fun e he hmem ↦
      he0_not_Spre ((Set.mem_singleton_iff.mp hmem) ▸ he)
    let S₀ := transferWalkDeleteEdges S_pre hSpre_not_e0
    have hagree_η : ∀ e ∈ S_pre.edges, ∀ w, η e w = γ_j' e w := by
      intro e he w
      have hbase : γ₀ e w = γ_j e w := (fanShift_eq_of_notMem_fan F (hSpre_not_fan e he) w).symm
      by_cases heP : e ∈ P.edges
      · have hePj : e ∈ P_j.edges := by rwa [edges_transferWalkDeleteEdges]
        have heP0 : e ∈ P_0.edges := by rwa [edges_transferWalkDeleteEdges]
        dsimp only [η, γ_j']
        rw [swapOnWalk_eq_of_mem _ _ _ heP0, swapOnWalk_eq_of_mem _ _ _ hePj, hbase]
      · have hePj : e ∉ P_j.edges := by rwa [edges_transferWalkDeleteEdges]
        have heP0 : e ∉ P_0.edges := by rwa [edges_transferWalkDeleteEdges]
        dsimp only [η, γ_j']
        rw [swapOnWalk_eq_of_notMem _ _ _ heP0, swapOnWalk_eq_of_notMem _ _ _ hePj, hbase]
    have hS_mid := isKempeWalk_prefix_next hSnil (by
      rw [← Graph.IsLink.toWalk_eq_cons]
      exact hS_eq ▸ hS.isKempeWalk)
    have hSpre_first : firstColorOfWalk γ_j' 0 S_pre = neg_saj := by
      have hfc := firstColorOfWalk_append_of_not_nil γ_j' 0 hSnil h_lastS.toWalk
      rw [← hS_eq] at hfc
      exact hfc.symm.trans (hS.isKempeWalk.firstColorOfWalk_eq hS.not_nil)
    have hS₀_kw : IsKempeWalk (Sg.deleteEdges {e₀}).graph η sa_j neg_saj S₀ neg_saj := by
      have h := (isKempeWalk_transferWalkDeleteEdges_iff S_pre hSpre_not_e0 hagree_η
        (fun _ ↦ rfl)).mpr hS_mid.1
      rwa [hSpre_first] at h
    have hS₀_last :
        kempePerm sa_j neg_saj (lastColorOfWalk η 0 S₀) = signToInt (Sg.sign e₀) * a := by
      rw [lastColorOfWalk_transferWalkDeleteEdges 0 S_pre hSpre_not_e0 hagree_η, ← hS_mid.2]
      exact hγj'_e0_v0
    have hS₀_max : IsMaximalKempeChain (Sg.deleteEdges {e₀}) η sa_j neg_saj v_j v₀ S₀ :=
      isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hSnil)
        ((isTrail_transferWalkDeleteEdges_iff _ _).mpr (isTrail_append_left (hS_eq ▸ hS.isTrail)))
        hS₀_kw (hS₀_last ▸ hc0_miss_η)
    have hnegsaj_pres_η : neg_saj ∈ presentColors (Sg.deleteEdges {e₀}).graph η v_j := by
      obtain ⟨v_g, g₁, hg₁, _, hSpre_cons⟩ := cons_of_not_nil S_pre hSnil
      have hg₁_mem : g₁ ∈ S_pre.edges := by rw [hSpre_cons, Graph.Walk.edges_cons]; simp
      have hg₁_inc : (Sg.deleteEdges {e₀}).graph.Inc g₁ v_j := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
        have h1 := hg₁.inc_left
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
        exact ⟨h1.1, fun heq ↦ hSpre_not_e0 g₁ hg₁_mem (Set.mem_singleton_iff.mpr heq)⟩
      have hg₁_col : η g₁ v_j = neg_saj := by
        rw [hagree_η g₁ hg₁_mem v_j]
        have hfc : firstColorOfWalk γ_j' 0 S_pre = γ_j' g₁ v_j := by
          rw [hSpre_cons, firstColorOfWalk_cons]
        exact hfc.symm.trans hSpre_first
      exact mem_presentColors_iff.mpr ⟨g₁, hg₁_inc, hg₁_col⟩
    let η_sw := swapOnWalk η sa_j neg_saj S₀
    have hη_sw : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k η_sw :=
      hη.swap_of_isMaximalKempeChain hS₀_max hsaj_miss_η hnegsaj_pres_η
    have ha_η_sw : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k η_sw u := by
      rw [swapOnWalk_missingColors_of_ne hη.coloring hsa_j0 hneg_saj0 hS₀_max
        (F.otherVertex_ne j).symm hlink₀.ne]
      exact ha_η
    have hlast_η_sw : lastColorOfWalk η 0 S₀ ∈
        missingColors (Sg.deleteEdges {e₀}).graph k η_sw v₀ :=
      swapOnWalk_mem_missingColors_end hη.coloring hsa_j0 hneg_saj0 hS₀_max hsaj_miss_η
        hnegsaj_pres_η
    have hlast_S₀_val : lastColorOfWalk η 0 S₀ = -(signToInt (Sg.sign e₀)) * a := by
      have harg := congrArg (kempePerm sa_j neg_saj) hS₀_last
      rw [kempePerm_invol hsa_j0 hneg_saj0, hperm_S] at harg
      rw [harg]
      cases Sg.sign e₀ <;> simp
    rw [hlast_S₀_val] at hlast_η_sw
    have hη_sw' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge 0}) k η_sw := by
      rwa [he0_eq]
    have ha_η_sw' : a ∈ missingColors (Sg.deleteEdges {F.edge 0}).graph k η_sw u := by
      rwa [he0_eq]
    have hlast_η_sw' : -(signToInt (Sg.sign (F.edge 0))) * a ∈
        missingColors (Sg.deleteEdges {F.edge 0}).graph k η_sw (F.otherVertex 0) := by
      rwa [he0_eq, hv0_eq]
    exact contradict_of_missing_pair F hno hη_sw' ha_η_sw' hlast_η_sw'

/-- Lemma `\label{le:1}` (`extension_lemma_one`): let `Σ = (G, σ)` be a finite loopless signed
multigraph with `e₀ = u v₀ ∈ E(G)`, let `k` be a positive even integer, and let `γ₀` be a
zero-free `k`-edge-coloring of `Σ - e₀` satisfying `AssignmentCondition` (Eq. `(2)`). If there
exist missing colors `a ∈ \overline{C}_{γ₀}(u)` and `d ∈ \overline{C}_{γ₀}(v₀)` with `|a| = |d|`,
then `Σ` admits a zero-free `k`-edge-coloring. -/
theorem extension_lemma_one {Sg : SignedGraph α β} [Sg.graph.Loopless] [Finite E(Sg.graph)]
    {k : ℕ} (_hk_pos : 0 < k) (_hk_even : Even k)
    {e₀ : β} {u v₀ : α} (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    (hcond : AssignmentCondition Sg k e₀ u γ₀)
    {a d : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    (hd : d ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v₀)
    (habs_ad : |a| = |d|) :
    ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ := by
  by_contra hno
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  have _ : (Sg.deleteEdges {e₀}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hneg0_pres : -(signToInt (Sg.sign e₀)) * a ∈
      presentColors (Sg.deleteEdges {e₀}).graph γ₀ v₀ := by
    by_contra hnot
    have hmiss : -(signToInt (Sg.sign e₀)) * a ∈
        missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v₀ := by
      refine (mem_missingColors_iff_notMem_presentColors ?_).mpr hnot
      exact (neg_signToInt_mul_mem_colorSet_iff (Sg.sign e₀)).mpr
        (mem_colorSet_of_mem_missingColors ha)
    rw [SignedGraph.graph_deleteEdges] at ha hmiss
    exact hno (hγ₀.extend_single_edge_missing hlink₀ ha hmiss)
  have hd_eq : d = signToInt (Sg.sign e₀) * a := by
    have habs_s : |d| = |signToInt (Sg.sign e₀) * a| := by
      rw [← habs_ad]
      cases Sg.sign e₀ <;> simp
    rcases abs_eq_abs.mp habs_s with h | h
    · exact h
    · exfalso
      have hd_neg : d = -(signToInt (Sg.sign e₀)) * a := by
        rw [h]
        simp [neg_mul]
      rw [hd_neg] at hd
      exact (mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors hd)).mp hd hneg0_pres
  have hc0_miss : signToInt (Sg.sign e₀) * a ∈
      missingColors (Sg.graph.deleteEdges {e₀}) k γ₀ v₀ := by
    rw [← SignedGraph.graph_deleteEdges, ← hd_eq]
    exact hd
  obtain ⟨c, hc, hc0⟩ := exists_fanColorAssignment_of_mem hcond hlink₀ hc0_miss
  obtain ⟨F⟩ := exists_signedFan Sg hlink₀.inc_left γ₀ c
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hes_eq : F.edge s = F.edges[s] := F.edge_eq_getElem hs_lt
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_s}) k γ_s := by
    have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ hs_lt
    rwa [← hes_eq] at h
  have ha_s : a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s u := by
    have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) hs_lt
    rw [← hes_eq] at h
    exact h.symm ▸ ha
  have hc_s : c_s ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc le_rfl hs_lt
    rwa [← hes_eq] at h
  have hb_pres : b ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s u := by
    by_contra hnot
    have hb_miss : b ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s u := by
      refine (mem_missingColors_iff_notMem_presentColors ?_).mpr hnot
      rw [fanReturnColor_mem_colorSet_iff]
      exact mem_colorSet_of_mem_missingColors hc_s
    have hcs_eq : -(signToInt (Sg.sign e_s)) * b = c_s :=
      neg_signToInt_mul_fanReturnColor Sg c e_s
    exact contradict_of_missing_pair F hno hγ_s hb_miss (hcs_eq.symm ▸ hc_s)
  have hneg_pres : neg_sa ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s v_s := by
    by_contra hnot
    have hneg_miss : neg_sa ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s := by
      refine (mem_missingColors_iff_notMem_presentColors ?_).mpr hnot
      exact (neg_signToInt_mul_mem_colorSet_iff (Sg.sign e_s)).mpr
        (mem_colorSet_of_mem_missingColors ha_s)
    exact contradict_of_missing_pair F hno hγ_s ha_s hneg_miss
  obtain ⟨T, ℓ, hℓ_s, h_last, q_last, hT, _, hr_ℓ, hT_eq, heℓ_not_q⟩ :=
    signedFan_kempeChain_at_hinge F hc hγ₀ ha
      (fun γ' hγ' ha' hneg' ↦ contradict_of_missing_pair F hno hγ' ha' hneg')
      hb_pres hneg_pres
  obtain ⟨habs, hℓ_pos⟩ := le1_distinct_magnitudes hlink₀ hγ₀ hc F hno ha hc0 hneg0_pres
    hℓ_s h_last q_last hT hr_ℓ hT_eq heℓ_not_q hb_pres
  obtain ⟨j, hℓ_j, hj_s, hej_T⟩ := le1_exists_later_edge hγ₀ hc F hno ha hℓ_s h_last q_last
    hT hr_ℓ hT_eq heℓ_not_q habs
  have hs_pos : 0 < s := by omega
  have hℓ_len : ℓ < F.edges.length := by omega
  have hj_len : j < F.edges.length := by omega
  have ha0 : a ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even ha_s
  have hc_s0 : c_s ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even hc_s
  have hb0 : b ≠ 0 := by
    intro hb0
    have hcs0 : c_s = 0 := by
      calc c_s = -(signToInt (Sg.sign e_s)) * b :=
          (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
        _ = 0 := by rw [hb0, mul_zero]
    exact hc_s0 hcs0
  have hperm_eq : ∀ z, kempePerm c_s neg_sa z = kempePerm a b z := fun z ↦ by
    have hcs_eq : c_s = -(signToInt (Sg.sign e_s)) * b :=
      (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
    dsimp only [neg_sa]
    rw [hcs_eq, kempePerm_neg_signToInt_mul_both (Sg.sign e_s) hb0 ha0, kempePerm_comm]
  have hT_ab : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s a b T neg_sa :=
    (isKempeWalk_perm_congr γ_s hperm_eq).mp hT.isKempeWalk
  have hreq4 : neg_sa = a ∨ neg_sa = b ∨ neg_sa = -a ∨ neg_sa = -b :=
    mem_four_of_neg_signToInt_mul (Or.inr (Or.inl rfl))
  have he0_ne_es : e₀ ≠ e_s := fun heq ↦ by
    have := F.edge_inj F.length_pos hs_lt (F.head_edge.trans heq)
    omega
  have he0_inc_s : (Sg.deleteEdges {e_s}).graph.Inc e₀ u := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
    exact ⟨hlink₀.inc_left, he0_ne_es⟩
  have hej_ne_es : F.edge j ≠ e_s := fun heq ↦ by
    have := F.edge_inj hj_len hs_lt heq
    omega
  have hej_inc_s : (Sg.deleteEdges {e_s}).graph.Inc (F.edge j) u := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
    exact ⟨F.inc_edge j, hej_ne_es⟩
  have hγs_eℓ_u : γ_s (F.edge ℓ) u = b := by
    dsimp only [γ_s]
    rw [F.edge_eq_getElem hℓ_len, fanShift_lt_at_hinge (hi := hℓ_len) hℓ_s,
      ← F.edge_eq_getElem hℓ_len, hr_ℓ]
  have hγs_e0_u : γ_s e₀ u = -a := by
    have h0 : γ_s (F.edges[0]'F.length_pos) u = -a := by
      dsimp only [γ_s]
      rw [fanShift_lt_at_hinge (hi := F.length_pos) hs_pos, F.getElem_zero, fanReturnColor_def, hc0]
      cases Sg.sign e₀ <;> simp
    rwa [F.getElem_zero] at h0
  have hγs_ej_u : γ_s (F.edge j) u = -b := by
    have h4 := hT_ab.mem_four hγ_s.coloring ha0 hb0 hreq4 hej_T hej_inc_s
    have hne_a : γ_s (F.edge j) u ≠ a := (mem_missingColors_iff.mp ha_s).2 _ hej_inc_s
    have hne_b : γ_s (F.edge j) u ≠ b := fun h ↦ by
      have heq := hγ_s.coloring.inj_at_vertex hej_inc_s h_last.inc_right (h.trans hγs_eℓ_u.symm)
      have := F.edge_inj hj_len hℓ_len heq
      omega
    have hne_na : γ_s (F.edge j) u ≠ -a := fun h ↦ by
      have heq := hγ_s.coloring.inj_at_vertex hej_inc_s he0_inc_s (h.trans hγs_e0_u.symm)
      have := F.edge_inj hj_len F.length_pos (heq.trans F.head_edge.symm)
      omega
    rcases h4 with h | h | h | h
    · exact (hne_a h).elim
    · exact (hne_b h).elim
    · exact (hne_na h).elim
    · exact h
  have h_only_three : ∀ e ∈ T.edges, (Sg.deleteEdges {e_s}).graph.Inc e u →
      e = F.edge ℓ ∨ e = e₀ ∨ e = F.edge j := fun e he heu ↦
    hT_ab.mem_three_of_inc_of_missing hγ_s.coloring ha0 hb0 ha_s hreq4
      h_last.inc_right he0_inc_s hej_inc_s hγs_eℓ_u hγs_e0_u hγs_ej_u he heu
  have hej_q : F.edge j ∈ q_last.edges := by
    rw [hT_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk] at hej_T
    rcases List.mem_append.mp hej_T with h | h
    · exact h
    · exfalso
      have heq : F.edge j = F.edge ℓ := List.mem_singleton.mp h
      have := F.edge_inj hj_len hℓ_len heq
      omega
  obtain ⟨x₁, y₁, e_f, h_f, P, q_rem, hq_split, he_f_u, hP_no_u⟩ :=
    exists_first_edge_split q_last (fun e ↦ (Sg.deleteEdges {e_s}).graph.Inc e u)
      ⟨F.edge j, hej_q, hej_inc_s⟩
  have hP_not_fan : ∀ e ∈ P.edges, e ∉ F.edges := by
    intro e he heF
    have hinc : (Sg.deleteEdges {e_s}).graph.Inc e u := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      refine ⟨F.inc_u e heF, fun heq ↦ ?_⟩
      have hmem := P.edges_subset_edgeSet he
      rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff] at hmem
      exact hmem.2 heq
    exact hP_no_u e he hinc
  have hy₁_eq_u : y₁ = u := by
    rcases he_f_u.eq_or_eq_of_isLink h_f with hx₁_u | hy₁_u
    · exfalso
      by_cases hPnil : P.Nil
      · exact F.otherVertex_ne s (hPnil.eq.trans hx₁_u.symm)
      · obtain ⟨_, e_prev, h_prev, _, hp_eq⟩ := exists_append_toWalk_of_not_nil P hPnil
        have hprev_mem : e_prev ∈ P.edges := by
          rw [hp_eq, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
          simp
        exact hP_no_u e_prev hprev_mem (hx₁_u ▸ h_prev.inc_right)
    · exact hy₁_u.symm
  subst y₁
  obtain ⟨y₂, e_g, h_g, Q, hq_rem_eq⟩ := cons_of_not_nil q_rem (fun hnil ↦
    (F.otherVertex_ne ℓ hnil.eq.symm).elim)
  have he_f_T : e_f ∈ T.edges := by
    rw [hT_eq, hq_split, Graph.Walk.edges_append, Graph.Walk.edges_append, Graph.Walk.edges_cons]
    simp
  have he_g_T : e_g ∈ T.edges := by
    rw [hT_eq, hq_split, hq_rem_eq, Graph.Walk.edges_append, Graph.Walk.edges_append,
      Graph.Walk.edges_cons, Graph.Walk.edges_cons]
    simp
  have hnodup_T : (P.edges ++ e_f :: e_g :: Q.edges ++ [F.edge ℓ]).Nodup := by
    have htr := (Graph.Walk.isTrail_def _).mp hT.isTrail
    rwa [hT_eq, hq_split, hq_rem_eq, Graph.Walk.edges_append, Graph.Walk.edges_append,
      Graph.Walk.edges_cons, Graph.Walk.edges_cons, Graph.IsLink.edges_toWalk] at htr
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
      rw [hT_eq, hq_split, hq_rem_eq, Graph.Walk.edges_append, Graph.Walk.edges_append,
        Graph.Walk.edges_cons, Graph.Walk.edges_cons]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    have h_f3 := h_only_three e_f he_f_T h_f.inc_right
    have h_g3 := h_only_three e_g he_g_T h_g.inc_left
    have h_e3 := h_only_three e he_T hinc
    have hn_mid : (e_f :: e_g :: Q.edges ++ [F.edge ℓ]).Nodup := by
      rw [List.append_assoc] at hnodup_T
      exact (List.nodup_append.mp hnodup_T).2.1
    rw [List.cons_append, List.cons_append, List.nodup_cons] at hn_mid
    have hn_g : (e_g :: (Q.edges ++ [F.edge ℓ])).Nodup := hn_mid.2
    rw [List.nodup_cons] at hn_g
    have hQ_nodup_last := List.nodup_append.mp hn_g.2
    have he_ne_ℓ : e ≠ F.edge ℓ := fun heq ↦ hQ_nodup_last.2.2 e he _ (by simp) heq
    have he_ne_f : e ≠ e_f := fun heq ↦ hn_mid.1
      (List.mem_cons_of_mem _ (List.mem_append_left _ (heq ▸ he)))
    have he_ne_g : e ≠ e_g := fun heq ↦ hn_g.1 (List.mem_append_left _ (heq ▸ he))
    have hf_ne_ℓ : e_f ≠ F.edge ℓ := fun heq ↦ hn_mid.1 (by simp [heq])
    have hg_ne_ℓ : e_g ≠ F.edge ℓ := fun heq ↦ hn_g.1 (by simp [heq])
    have hf_ne_g : e_f ≠ e_g := fun heq ↦ hn_mid.1 (by simp [heq])
    rcases h_e3 with he3 | he3 | he3
    · exact he_ne_ℓ he3
    · rcases h_f3 with hf | hf | hf
      · exact hf_ne_ℓ hf
      · exact he_ne_f (he3.trans hf.symm)
      · rcases h_g3 with hg | hg | hg
        · exact hg_ne_ℓ hg
        · exact he_ne_g (he3.trans hg.symm)
        · exact hf_ne_g (hf.trans hg.symm)
    · rcases h_f3 with hf | hf | hf
      · exact hf_ne_ℓ hf
      · rcases h_g3 with hg | hg | hg
        · exact hg_ne_ℓ hg
        · exact hf_ne_g (hf.trans hg.symm)
        · exact he_ne_g (he3.trans hg.symm)
      · exact he_ne_f (he3.trans hf.symm)
  have hf_ne_ℓ : e_f ≠ F.edge ℓ := fun heq ↦ heℓ_not_q
    (by rw [hq_split, Graph.Walk.edges_append, Graph.Walk.edges_cons]; simp [heq])
  have hg_ne_ℓ : e_g ≠ F.edge ℓ := fun heq ↦ heℓ_not_q
    (by rw [hq_split, hq_rem_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_cons]; simp [heq])
  have hf_ne_g : e_f ≠ e_g := by
    rw [List.append_assoc] at hnodup_T
    have hn := (List.nodup_append.mp hnodup_T).2.1
    rw [List.cons_append, List.cons_append, List.nodup_cons] at hn
    exact fun heq ↦ hn.1 (by simp [heq])
  rcases h_only_three e_f he_f_T h_f.inc_right with hf | hf | hf
  · exact hf_ne_ℓ hf
  · subst e_f
    have hg_ej : e_g = F.edge j := by
      rcases h_only_three e_g he_g_T h_g.inc_left with hg | hg | hg
      · exact (hg_ne_ℓ hg).elim
      · exact (hf_ne_g hg.symm).elim
      · exact hg
    subst e_g
    have hx₁ : x₁ = v₀ := by
      have hl : Sg.graph.IsLink e₀ u x₁ := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_f
        exact h_f.1.symm
      exact hl.right_unique hlink₀
    subst x₁
    have hy₂ : y₂ = F.otherVertex j := by
      have hl : Sg.graph.IsLink (F.edge j) u y₂ := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_g
        exact h_g.1
      exact hl.right_unique (F.isLink_edge j)
    subst y₂
    have hT' : IsMaximalKempeChain (Sg.deleteEdges {e_s}) γ_s (c e_s) neg_sa v_s u
        ((P.append (.cons e₀ h_f (.cons (F.edge j) h_g Q))).append h_last.toWalk) := by
      rwa [hT_eq, hq_split, hq_rem_eq] at hT
    exact le1_not_form_a hγ₀ hc F hno ha hℓ_j hj_s hr_ℓ habs hγs_ej_u h_f h_g h_last hT'
      hQ_not_fan
  · subst e_f
    have hg_e0 : e_g = e₀ := by
      rcases h_only_three e_g he_g_T h_g.inc_left with hg | hg | hg
      · exact (hg_ne_ℓ hg).elim
      · exact hg
      · exact (hf_ne_g hg.symm).elim
    subst e_g
    have hx₁ : x₁ = F.otherVertex j := by
      have hl : Sg.graph.IsLink (F.edge j) u x₁ := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_f
        exact h_f.1.symm
      exact hl.right_unique (F.isLink_edge j)
    subst x₁
    have hy₂ : y₂ = v₀ := by
      have hl : Sg.graph.IsLink e₀ u y₂ := by
        rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_g
        exact h_g.1
      exact hl.right_unique hlink₀
    subst y₂
    have hT' : IsMaximalKempeChain (Sg.deleteEdges {e_s}) γ_s (c e_s) neg_sa v_s u
        ((P.append (.cons (F.edge j) h_f (.cons e₀ h_g Q))).append h_last.toWalk) := by
      rwa [hT_eq, hq_split, hq_rem_eq] at hT
    exact le1_form_b_contradiction hlink₀ hγ₀ hc F hno ha hc0 hℓ_j hj_s habs hγs_ej_u
      h_f h_g h_last hT' hP_not_fan

end LemmaOne

end Papers.arxiv_2609_33108
