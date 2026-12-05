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

public import Papers.arxiv_2609_33108.WalkTransfer

/-!
# Extension Lemma I: Structural Claims on the Fan Kempe Chain

This module formalizes the three intermediate structural claims in the proof of Lemma `\label{le:1}`
(Section 3) of You Lu, Jingru Zhao, and Li Zhang,
*Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`), together with walk-destructuring
and contradiction helpers reused by `ExtensionLemmaOne.lean` and `ExtensionLemmaTwo.lean`:

- `le1_distinct_magnitudes` (Claim `\label{cl:le1-distinct-magnitudes}`): `|a| ≠ |b|` and
  `ℓ ∈ [1, s - 1]`.
- `le1_exists_later_edge` (Claim `\label{cl:le1-later-edge}`): `T` traverses a fan edge `e_j` with
  `j ∈ [ℓ + 1, s - 1]`.
- `le1_not_form_a` (Claim `\label{cl:le1-chain-order}`, elimination of form `(a)`): `T` cannot
  have form `P e_0 u e_j Q e_ℓ u`.

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

section Helpers

variable {α : Type u} {β : Type v}

/-- Any integer in `{-(σ s) b, -(σ s) a, (σ s) b, (σ s) a}` belongs to `{a, b, -a, -b}`. -/
theorem mem_four_of_neg_signToInt_mul {s : Graph.Sign} {a b z : ℤ}
    (hz : z = -(signToInt s) * b ∨ z = -(signToInt s) * a ∨
      z = -(-(signToInt s) * b) ∨ z = -(-(signToInt s) * a)) :
    z = a ∨ z = b ∨ z = -a ∨ z = -b := by
  cases s <;> simp only [signToInt_pos, signToInt_neg, neg_neg, one_mul, neg_mul] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl <;> tauto

/-- Decomposes a non-nil walk into its first edge and remaining tail. -/
theorem cons_of_not_nil {H : Graph α β} {x y : α} (p : H.Walk x y) (hp : ¬ p.Nil) :
    ∃ (z : α) (e : β) (h : H.IsLink e x z) (q : H.Walk z y), p = .cons e h q := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons e h q => exact ⟨_, e, h, q, rfl⟩

/-- Prepending a nil walk leaves `IsKempeWalk` unchanged. -/
theorem isKempeWalk_append_nil {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {x y z : α} {p : H.Walk x y} (hp : p.Nil) (q : H.Walk y z) :
    IsKempeWalk H γ a b (p.append q) req ↔ IsKempeWalk H γ a b q req := by
  cases hp
  rw [Graph.Walk.nil_append]

/-- When a middle factor `q` between two consecutive walk edges `e₁` and `e₂` is nil, the
outgoing color on `e₂` equals `kempePerm a b` applied to the incoming color of `e₁`. -/
theorem kempeWalk_consecutive_of_nil {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {x y z w u v' : α} {p₁ : H.Walk x y} {e₁ : β} {h₁ : H.IsLink e₁ y z}
    {q : H.Walk z w} (hq : q.Nil) {e₂ : β} {h₂ : H.IsLink e₂ w u} {p₂ : H.Walk u v'}
    (hkw : IsKempeWalk H γ a b ((p₁.append (.cons e₁ h₁ q)).append (.cons e₂ h₂ p₂)) req) :
    γ e₂ w = kempePerm a b (γ e₁ z) := by
  cases hq
  rw [isKempeWalk_append_iff, isKempeWalk_cons, nextColorOfWalk_append,
    nextColorOfWalk_cons, nextColorOfWalk_nil] at hkw
  exact hkw.2.1

/-- `edges` is invariant under copying walk endpoints. -/
theorem edges_copy {H : Graph α β} {x x' y y' : α} (p : H.Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).edges = p.edges := by
  subst hx
  subst hy
  simp

/-- `IsKempeWalk` is invariant under copying walk endpoints. -/
theorem isKempeWalk_copy {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {x x' y y' : α} (p : H.Walk x y) (hx : x = x') (hy : y = y') :
    IsKempeWalk H γ a b (p.copy hx hy) req ↔ IsKempeWalk H γ a b p req := by
  subst hx
  subst hy
  simp

/-- `lastColorOfWalk` is invariant under copying walk endpoints. -/
theorem lastColorOfWalk_copy {H : Graph α β} {γ : β → α → ℤ} (d₀ : ℤ)
    {x x' y y' : α} (p : H.Walk x y) (hx : x = x') (hy : y = y') :
    lastColorOfWalk γ d₀ (p.copy hx hy) = lastColorOfWalk γ d₀ p := by
  subst hx
  subst hy
  simp

/-- Contradicts the assumption that `Sg` has no zero-free `k`-edge-coloring when a zero-free
`k`-edge-coloring `γ'` of `Sg - e_t` leaves compatible missing colors at `u` and `v_t`. -/
theorem contradict_of_missing_pair {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ)
    {t : ℕ} {γ' : β → α → ℤ}
    (hγ' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge t}) k γ')
    {x : ℤ} (hx : x ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k γ' u)
    (hy : -(signToInt (Sg.sign (F.edge t))) * x ∈
      missingColors (Sg.deleteEdges {F.edge t}).graph k γ' (F.otherVertex t)) : False := by
  have _ : Finite E((Sg.deleteEdges {F.edge t}).graph) := finite_edgeSet_deleteEdges {F.edge t}
  rw [SignedGraph.graph_deleteEdges] at hx hy
  exact hno (hγ'.extend_single_edge_missing (F.isLink_edge t) hx hy)

/-- Shifting a zero-free `k`-edge-coloring `γ₀` of `Σ - e₀` to `F.edge t` (`t < F.edges.length`)
yields a zero-free `k`-edge-coloring of `Σ - F.edge t`. -/
theorem SignedFan.isZeroFree_fanShift_edge {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c) (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {t : ℕ} (ht : t < F.edges.length) :
    IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge t}) k (fanShift Sg u γ₀ c F t) := by
  have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ ht
  rwa [← F.edge_eq_getElem ht] at h

/-- Any color missing at the hinge `u` under `γ₀` remains missing under `fanShift ... t`. -/
theorem SignedFan.mem_missingColors_fanShift_hinge_edge {Sg : SignedGraph α β}
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c) {t : ℕ} (ht : t < F.edges.length)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u) :
    a ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k (fanShift Sg u γ₀ c F t) u := by
  have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) ht
  rw [← F.edge_eq_getElem ht] at h
  exact h.symm ▸ ha

/-- For `t ≤ i < F.edges.length`, color `c (F.edge i)` is missing at `F.otherVertex i` under
`fanShift ... t`. -/
theorem SignedFan.mem_missingColors_fanShift_other_edge {Sg : SignedGraph α β}
    [Sg.graph.Loopless] [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c) (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    {t i : ℕ} (hti : t ≤ i) (hi : i < F.edges.length) :
    c (F.edge i) ∈ missingColors (Sg.deleteEdges {F.edge t}).graph k
      (fanShift Sg u γ₀ c F t) (F.otherVertex i) := by
  have ht : t < F.edges.length := lt_of_le_of_lt hti hi
  have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc hti hi
  rwa [← F.edge_eq_getElem ht, ← F.edge_eq_getElem hi] at h

/-- Basic nonzeroness and Kempe-permutation identity at the final fan edge `e_s`. -/
theorem SignedFan.last_kempe_facts {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c) (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u) :
    a ≠ 0 ∧ c (F.edge F.lastIndex) ≠ 0 ∧ fanReturnColor Sg c (F.edge F.lastIndex) ≠ 0 ∧
      -(signToInt (Sg.sign (F.edge F.lastIndex))) * a ≠ 0 ∧
      ∀ z, kempePerm (c (F.edge F.lastIndex))
        (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a) z =
        kempePerm a (fanReturnColor Sg c (F.edge F.lastIndex)) z := by
  have hs_lt : F.lastIndex < F.edges.length := F.lastIndex_lt
  have hγ_s := F.isZeroFree_fanShift_edge hc hγ₀ hs_lt
  have ha_s := F.mem_missingColors_fanShift_hinge_edge hs_lt ha
  have hc_s := F.mem_missingColors_fanShift_other_edge hc le_rfl hs_lt
  have ha0 : a ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even ha_s
  have hc_s0 : c (F.edge F.lastIndex) ≠ 0 :=
    ne_zero_of_mem_missingColors_of_even hγ_s.even hc_s
  have hb0 : fanReturnColor Sg c (F.edge F.lastIndex) ≠ 0 := fun hb ↦ hc_s0 (by
    rw [← neg_signToInt_mul_fanReturnColor Sg c (F.edge F.lastIndex), hb, mul_zero])
  have hneg_sa0 : -(signToInt (Sg.sign (F.edge F.lastIndex))) * a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (signToInt_ne_zero _)) ha0
  refine ⟨ha0, hc_s0, hb0, hneg_sa0, fun z ↦ ?_⟩
  rw [← neg_signToInt_mul_fanReturnColor Sg c (F.edge F.lastIndex),
    kempePerm_neg_signToInt_mul_both _ hb0 ha0, kempePerm_comm]

end Helpers

section Claims

variable {α : Type u} {β : Type v}

/-- Claim `\label{cl:le1-distinct-magnitudes}`: in the proof of Lemma `\label{le:1}`,
the missing color `a` at `u` and the return color `b = r_s` have distinct magnitudes (`|a| ≠ |b|`),
and consequently the terminal fan edge index satisfies `0 < ℓ`. -/
theorem le1_distinct_magnitudes {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u v₀ : α}
    (hlink₀ : Sg.graph.IsLink e₀ u v₀)
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {c : β → ℤ} (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    (hc0 : c e₀ = signToInt (Sg.sign e₀) * a)
    (hneg0_pres : -(signToInt (Sg.sign e₀)) * a ∈
      presentColors (Sg.deleteEdges {e₀}).graph γ₀ v₀)
    {ℓ : ℕ} (hℓ_s : ℓ < F.lastIndex)
    (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
      (F.edge ℓ) (F.otherVertex ℓ) u)
    (q_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk
      (F.otherVertex F.lastIndex) (F.otherVertex ℓ))
    {T : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) u}
    (hT : IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
      (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
      (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a)
      (F.otherVertex F.lastIndex) u T)
    (hr_ℓ : fanReturnColor Sg c (F.edge ℓ) = fanReturnColor Sg c (F.edge F.lastIndex))
    (hT_eq : T = q_last.append h_last.toWalk) (heℓ_not_q : F.edge ℓ ∉ q_last.edges)
    (hb_pres : fanReturnColor Sg c (F.edge F.lastIndex) ∈
      presentColors (Sg.deleteEdges {F.edge F.lastIndex}).graph
        (fanShift Sg u γ₀ c F F.lastIndex) u) :
    |a| ≠ |fanReturnColor Sg c (F.edge F.lastIndex)| ∧ 0 < ℓ := by
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : Finite E((Sg.deleteEdges {e₀}).graph) := finite_edgeSet_deleteEdges {e₀}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have _ : (Sg.deleteEdges {e₀}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s := F.isZeroFree_fanShift_edge hc hγ₀ hs_lt
  have ha_s := F.mem_missingColors_fanShift_hinge_edge hs_lt ha
  obtain ⟨ha0, hc_s0, _, hneg_sa0, hperm_eq⟩ := F.last_kempe_facts hc hγ₀ ha
  have hab_ne : a ≠ b := fun heq ↦
    (mem_missingColors_iff_notMem_presentColors
      (mem_colorSet_of_mem_missingColors ha_s)).mp ha_s (heq ▸ hb_pres)
  have hne_abs : |a| ≠ |b| := by
    intro habs
    have hb_eq : b = -a := by
      rcases abs_eq_abs.mp habs with h | h
      · exact (hab_ne h).elim
      · omega
    have hℓ0 : ℓ = 0 := by
      have hr0 : fanReturnColor Sg c (F.edge 0) = -a := by
        rw [F.head_edge, fanReturnColor_def, hc0]
        cases Sg.sign e₀ <;> simp
      have hℓ_len : ℓ < F.edges.length - 1 := by simpa only [s, SignedFan.lastIndex_def] using hℓ_s
      have h0_len : 0 < F.edges.length - 1 := by omega
      refine (F.fanReturnColor_eq_iff_eq hγ₀.coloring hℓ_len h0_len).mp ?_
      rw [← F.edge_eq_getElem (by omega), ← F.edge_eq_getElem F.length_pos]
      exact hr_ℓ.trans (hb_eq.trans hr0.symm)
    subst hℓ0
    have he0_eq : F.edge 0 = e₀ := F.head_edge
    have hv0_eq : F.otherVertex 0 = v₀ := F.otherVertex_zero_eq hlink₀
    have hperm_neg : ∀ z, kempePerm c_s neg_sa z = kempePerm a (-a) z := fun z ↦ by
      have h1 : kempePerm c_s neg_sa z = kempePerm a b z := hperm_eq z
      rw [h1, hb_eq]
    by_cases hqnil : q_last.Nil
    · have hvs_eq : v_s = v₀ := hqnil.eq.trans hv0_eq
      have hkw1 : γ_s (F.edge 0) (F.otherVertex 0) = neg_sa := by
        have hkw := hT.isKempeWalk
        rw [hT_eq, isKempeWalk_append_nil hqnil, Graph.IsLink.toWalk_eq_cons,
          isKempeWalk_cons] at hkw
        exact hkw.1
      have hγs_e0 : γ_s (F.edge 0) (F.otherVertex 0) = signToInt (Sg.sign e₀) * a := by
        dsimp only [γ_s]
        rw [F.edge_eq_getElem F.length_pos, fanShift_lt_at_other (hi := F.length_pos) (by omega),
          ← F.edge_eq_getElem F.length_pos, he0_eq, hc0]
      have hcs_eq : c_s = -(signToInt (Sg.sign e₀)) * a := by
        have hcs1 : c_s = signToInt (Sg.sign e_s) * a := by
          dsimp only [c_s]
          rw [← neg_signToInt_mul_fanReturnColor Sg c e_s]
          change -(signToInt (Sg.sign e_s)) * b = _
          rw [hb_eq]
          simp
        have hneg_eq : neg_sa = signToInt (Sg.sign e₀) * a := hkw1.symm.trans hγs_e0
        dsimp only [neg_sa] at hneg_eq
        calc c_s = signToInt (Sg.sign e_s) * a := hcs1
          _ = -(-(signToInt (Sg.sign e_s)) * a) := by simp
          _ = -(signToInt (Sg.sign e₀) * a) := by rw [hneg_eq]
          _ = -(signToInt (Sg.sign e₀)) * a := by simp [neg_mul]
      have hc_s0_miss : c_s ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v₀ := by
        rw [← hvs_eq]
        exact hc.mem_missingColors (F.isLink_edge s)
      rw [hcs_eq] at hc_s0_miss
      exact (mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors hc_s0_miss)).mp hc_s0_miss hneg0_pres
    · have havoid_u : ∀ e ∈ q_last.edges, ¬ (Sg.deleteEdges {e_s}).graph.Inc e u := by
        intro e he heu
        have he_T : e ∈ T.edges := by
          rw [hT_eq, Graph.Walk.edges_append]
          exact List.mem_append_left _ he
        have he0_T : F.edge 0 ∈ T.edges := by rw [hT_eq, Graph.Walk.edges_append]; simp
        have hT_neg : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s a (-a) T neg_sa :=
          (isKempeWalk_perm_congr γ_s hperm_neg).mp hT.isKempeWalk
        have hreq_neg : neg_sa = a ∨ neg_sa = -a ∨ neg_sa = -a ∨ neg_sa = -(-a) := by
          dsimp only [neg_sa]
          cases Sg.sign e_s <;> simp
        have heq := hT_neg.eq_of_inc_of_neg_missing hγ_s.coloring ha0 ha_s hreq_neg
          he0_T h_last.inc_right he_T heu
        exact heℓ_not_q (heq ▸ he)
      have hnot_fan : ∀ e ∈ q_last.edges, e ∉ F.edges := by
        intro e he heF
        have hinc_s : (Sg.deleteEdges {e_s}).graph.Inc e u := by
          rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
          refine ⟨F.inc_u e heF, fun heq ↦ ?_⟩
          have hmem := q_last.edges_subset_edgeSet he
          rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
            Set.mem_singleton_iff] at hmem
          exact hmem.2 heq
        exact havoid_u e he hinc_s
      have hnot_e0 : ∀ e ∈ q_last.edges, e ∉ ({e₀} : Set β) := fun e he he0 ↦
        heℓ_not_q ((he0_eq.symm ▸ (Set.mem_singleton_iff.mp he0)) ▸ he)
      let R₀ : (Sg.deleteEdges {e₀}).graph.Walk v_s v₀ :=
        (transferWalkDeleteEdges q_last hnot_e0).copy rfl hv0_eq
      have hR₀_edges : R₀.edges = q_last.edges := by
        dsimp only [R₀]
        rw [edges_copy, edges_transferWalkDeleteEdges]
      have hR₀_ne : ¬ R₀.Nil := by
        rw [← Graph.Walk.edges_eq_nil, hR₀_edges, Graph.Walk.edges_eq_nil]
        exact hqnil
      have hR₀_trail : R₀.IsTrail := by
        rw [Graph.Walk.isTrail_def, hR₀_edges, ← Graph.Walk.isTrail_def]
        exact isTrail_append_left (hT_eq ▸ hT.isTrail)
      have hagree : ∀ e ∈ q_last.edges, ∀ w, γ₀ e w = γ_s e w := fun e he w ↦
        (fanShift_eq_of_notMem_fan F (hnot_fan e he) w).symm
      have hT_mid := isKempeWalk_prefix_next hqnil (by
        rw [← Graph.IsLink.toWalk_eq_cons]
        exact hT_eq ▸ hT.isKempeWalk)
      have hkw_R₀ : IsKempeWalk (Sg.deleteEdges {e₀}).graph γ₀ c_s neg_sa R₀ neg_sa := by
        have hkw_tr : IsKempeWalk (Sg.deleteEdges {e₀}).graph γ₀ c_s neg_sa
            (transferWalkDeleteEdges q_last hnot_e0) (firstColorOfWalk γ_s 0 q_last) :=
          (isKempeWalk_transferWalkDeleteEdges_iff q_last hnot_e0 hagree (fun _ ↦ rfl)).mpr hT_mid.1
        have hq_first : firstColorOfWalk γ_s 0 q_last = neg_sa := by
          have hfcT := firstColorOfWalk_append_of_not_nil γ_s 0 hqnil h_last.toWalk
          rw [← hT_eq] at hfcT
          rw [← hfcT]
          exact hT.isKempeWalk.firstColorOfWalk_eq hT.not_nil
        rw [hq_first] at hkw_tr
        exact (isKempeWalk_copy (transferWalkDeleteEdges q_last hnot_e0) rfl hv0_eq).mpr hkw_tr
      have hlast_R₀ :
          kempePerm c_s neg_sa (lastColorOfWalk γ₀ 0 R₀) = signToInt (Sg.sign e₀) * a := by
        have hlc : lastColorOfWalk γ₀ 0 (transferWalkDeleteEdges q_last hnot_e0) =
            lastColorOfWalk γ_s 0 q_last :=
          lastColorOfWalk_transferWalkDeleteEdges 0 q_last hnot_e0 hagree
        have hnext : kempePerm c_s neg_sa (lastColorOfWalk γ_s 0 q_last) =
            γ_s (F.edge 0) (F.otherVertex 0) := hT_mid.2.symm
        have hγs_e0 : γ_s (F.edge 0) (F.otherVertex 0) = signToInt (Sg.sign e₀) * a := by
          dsimp only [γ_s]
          rw [F.edge_eq_getElem F.length_pos, fanShift_lt_at_other (hi := F.length_pos) (by omega),
            ← F.edge_eq_getElem F.length_pos, he0_eq, hc0]
        calc kempePerm c_s neg_sa (lastColorOfWalk γ₀ 0 R₀)
            = kempePerm c_s neg_sa
                (lastColorOfWalk γ₀ 0 (transferWalkDeleteEdges q_last hnot_e0)) :=
              congrArg (kempePerm c_s neg_sa) (lastColorOfWalk_copy 0 _ rfl hv0_eq)
          _ = kempePerm c_s neg_sa (lastColorOfWalk γ_s 0 q_last) :=
              congrArg (kempePerm c_s neg_sa) hlc
          _ = γ_s (F.edge 0) (F.otherVertex 0) := hnext
          _ = signToInt (Sg.sign e₀) * a := hγs_e0
      have hc0_miss : signToInt (Sg.sign e₀) * a ∈
          missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v₀ :=
        hc0 ▸ hc.mem_missingColors hlink₀
      have hR₀_max : IsMaximalKempeChain (Sg.deleteEdges {e₀}) γ₀ c_s neg_sa v_s v₀ R₀ :=
        isMaximalKempeChain_of_next_missing hR₀_ne hR₀_trail hkw_R₀ (hlast_R₀ ▸ hc0_miss)
      have hc_s0_miss : c_s ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ v_s :=
        hc.mem_missingColors (F.isLink_edge s)
      have hneg_sa_pres0 : neg_sa ∈ presentColors (Sg.deleteEdges {e₀}).graph γ₀ v_s := by
        obtain ⟨v₁, e₁, h₁, _, _, he₁_mem, he₁_col⟩ := hT.exists_first_edge
        obtain ⟨v', f, hf, q', hq_eq⟩ := cons_of_not_nil q_last hqnil
        have hkw_c := hT.isKempeWalk
        rw [hT_eq, hq_eq, Graph.Walk.cons_append, isKempeWalk_cons] at hkw_c
        have hfe : f = e₁ := hγ_s.coloring.inj_at_vertex hf.inc_left h₁.inc_left
          (hkw_c.1.trans he₁_col.symm)
        have he₁_q : e₁ ∈ q_last.edges := by rw [hq_eq, Graph.Walk.edges_cons, ← hfe]; simp
        have he₁_e0 : e₁ ≠ e₀ := fun heq ↦ by
          rw [← he0_eq] at heq
          exact heℓ_not_q (heq ▸ he₁_q)
        have he₁_inc : (Sg.deleteEdges {e₀}).graph.Inc e₁ v_s := by
          rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
          have h1 := h₁.inc_left
          rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
          exact ⟨h1.1, he₁_e0⟩
        exact mem_presentColors_iff.mpr ⟨e₁, he₁_inc, (hagree e₁ he₁_q v_s).trans he₁_col⟩
      let η₀ := swapOnWalk γ₀ c_s neg_sa R₀
      have hη₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k η₀ :=
        hγ₀.swap_of_isMaximalKempeChain hR₀_max hc_s0_miss hneg_sa_pres0
      have ha_η₀ : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k η₀ u := by
        rw [swapOnWalk_missingColors_of_ne hγ₀.coloring hc_s0 hneg_sa0 hR₀_max
          (F.otherVertex_ne s).symm hlink₀.ne]
        exact ha
      have hlast_η₀ : lastColorOfWalk γ₀ 0 R₀ ∈
          missingColors (Sg.deleteEdges {e₀}).graph k η₀ v₀ :=
        swapOnWalk_mem_missingColors_end hγ₀.coloring hc_s0 hneg_sa0 hR₀_max hc_s0_miss
          hneg_sa_pres0
      have hlast_val : lastColorOfWalk γ₀ 0 R₀ = -(signToInt (Sg.sign e₀)) * a := by
        have harg := congrArg (kempePerm c_s neg_sa) hlast_R₀
        rw [kempePerm_invol hc_s0 hneg_sa0, hperm_neg] at harg
        rw [harg]
        cases Sg.sign e₀ <;> simp
      rw [hlast_val] at hlast_η₀
      have hη₀' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge 0}) k η₀ := by
        rwa [F.head_edge]
      have ha_η₀' : a ∈ missingColors (Sg.deleteEdges {F.edge 0}).graph k η₀ u := by
        rwa [F.head_edge]
      have hlast_η₀' : -(signToInt (Sg.sign (F.edge 0))) * a ∈
          missingColors (Sg.deleteEdges {F.edge 0}).graph k η₀ (F.otherVertex 0) := by
        rwa [F.head_edge, hv0_eq]
      exact contradict_of_missing_pair F hno hη₀' ha_η₀' hlast_η₀'
  refine ⟨hne_abs, ?_⟩
  by_contra hle
  have hℓ0 : ℓ = 0 := by omega
  subst hℓ0
  have hr0 : fanReturnColor Sg c (F.edge 0) = -a := by
    rw [F.head_edge, fanReturnColor_def, hc0]
    cases Sg.sign e₀ <;> simp
  have hba : b = -a := hr_ℓ.symm.trans hr0
  exact hne_abs (by simp [hba])

/-- Claim `\label{cl:le1-later-edge}`: in the proof of Lemma `\label{le:1}`, once `|a| ≠ |b|`,
the Kempe chain `T` traverses some fan edge `e_j` with `ℓ < j < s`. -/
theorem le1_exists_later_edge {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {c : β → ℤ} (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    {ℓ : ℕ} (hℓ_s : ℓ < F.lastIndex)
    (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
      (F.edge ℓ) (F.otherVertex ℓ) u)
    (q_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk
      (F.otherVertex F.lastIndex) (F.otherVertex ℓ))
    {T : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) u}
    (hT : IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
      (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
      (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a)
      (F.otherVertex F.lastIndex) u T)
    (hr_ℓ : fanReturnColor Sg c (F.edge ℓ) = fanReturnColor Sg c (F.edge F.lastIndex))
    (hT_eq : T = q_last.append h_last.toWalk) (heℓ_not_q : F.edge ℓ ∉ q_last.edges)
    (habs : |a| ≠ |fanReturnColor Sg c (F.edge F.lastIndex)|) :
    ∃ j, ℓ < j ∧ j < F.lastIndex ∧ F.edge j ∈ T.edges := by
  let s := F.lastIndex
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hℓ_len : ℓ < F.edges.length := by omega
  have heℓ_eq : F.edge ℓ = F.edges[ℓ] := F.edge_eq_getElem hℓ_len
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : Finite E((Sg.deleteEdges {F.edge ℓ}).graph) := finite_edgeSet_deleteEdges {F.edge ℓ}
  have _ : (Sg.deleteEdges {F.edge ℓ}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s := F.isZeroFree_fanShift_edge hc hγ₀ hs_lt
  obtain ⟨ha0, hc_s0, hb0, hneg_sa0, hperm_eq⟩ := F.last_kempe_facts hc hγ₀ ha
  by_contra hnone
  push Not at hnone
  have hq_ne : ¬ q_last.Nil := by
    intro hnil
    have hkw1 : γ_s (F.edge ℓ) (F.otherVertex ℓ) = neg_sa := by
      have hkw := hT.isKempeWalk
      rw [hT_eq, isKempeWalk_append_nil hnil, Graph.IsLink.toWalk_eq_cons,
        isKempeWalk_cons] at hkw
      exact hkw.1
    have hγs_eℓ : γ_s (F.edge ℓ) (F.otherVertex ℓ) = c (F.edge ℓ) := by
      dsimp only [γ_s]
      rw [heℓ_eq, fanShift_lt_at_other (hi := hℓ_len) hℓ_s, ← heℓ_eq]
    have habs_eq : |a| = |b| := by
      have h1 : |c (F.edge ℓ)| = |b| := by
        calc |c (F.edge ℓ)| = |fanReturnColor Sg c (F.edge ℓ)| :=
            (abs_fanReturnColor Sg c (F.edge ℓ)).symm
          _ = |b| := by rw [hr_ℓ]
      have h2 : |neg_sa| = |a| := by simp [neg_sa]
      rw [← h2, ← hkw1, hγs_eℓ, h1]
    exact habs habs_eq
  have hnot_tail : ∀ i, ℓ ≤ i → i < F.edges.length → F.edge i ∉ q_last.edges := by
    intro i hi_ge hi_len hmem
    rcases eq_or_lt_of_le hi_ge with rfl | hi_gt
    · exact heℓ_not_q hmem
    · rcases lt_trichotomy i s with hi_lt | rfl | hi_gt_s
      · exact hnone i hi_gt hi_lt
          (by rw [hT_eq, Graph.Walk.edges_append]; exact List.mem_append_left _ hmem)
      · have he_mem := q_last.edges_subset_edgeSet hmem
        rw [SignedGraph.graph_deleteEdges, Graph.edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_singleton_iff] at he_mem
        exact he_mem.2 rfl
      · have hle_len : s + 1 = F.edges.length := F.lastIndex_add_one
        omega
  have hnot_eℓ : ∀ e ∈ q_last.edges, e ∉ ({F.edge ℓ} : Set β) := fun e he heℓ ↦
    heℓ_not_q ((Set.mem_singleton_iff.mp heℓ) ▸ he)
  let γ_ℓ := fanShift Sg u γ₀ c F ℓ
  let R := transferWalkDeleteEdges q_last hnot_eℓ
  have hγ_ℓ := F.isZeroFree_fanShift_edge hc hγ₀ hℓ_len
  have hagree : ∀ e ∈ q_last.edges, ∀ w, γ_ℓ e w = γ_s e w := fun e he w ↦ by
    refine (fanShift_eq_of_notMem_tail F hℓ_s.le ?_ w).symm
    intro i hi_ge hi_len heq
    exact hnot_tail i hi_ge hi_len (heq ▸ he)
  have hT_mid := isKempeWalk_prefix_next hq_ne (by
    rw [← Graph.IsLink.toWalk_eq_cons]
    exact hT_eq ▸ hT.isKempeWalk)
  have hq_first : firstColorOfWalk γ_s 0 q_last = neg_sa := by
    have hfcT := firstColorOfWalk_append_of_not_nil γ_s 0 hq_ne h_last.toWalk
    rw [← hT_eq] at hfcT
    rw [← hfcT]
    exact hT.isKempeWalk.firstColorOfWalk_eq hT.not_nil
  have hR_kw : IsKempeWalk (Sg.deleteEdges {F.edge ℓ}).graph γ_ℓ c_s neg_sa R neg_sa := by
    have h := (isKempeWalk_transferWalkDeleteEdges_iff q_last hnot_eℓ hagree (fun _ ↦ rfl)).mpr
      hT_mid.1
    rwa [hq_first] at h
  have hR_last :
      kempePerm c_s neg_sa (lastColorOfWalk γ_ℓ 0 R) = c (F.edge ℓ) := by
    have hlc : lastColorOfWalk γ_ℓ 0 R = lastColorOfWalk γ_s 0 q_last :=
      lastColorOfWalk_transferWalkDeleteEdges 0 q_last hnot_eℓ hagree
    have hγs_eℓ : γ_s (F.edge ℓ) (F.otherVertex ℓ) = c (F.edge ℓ) := by
      dsimp only [γ_s]
      rw [heℓ_eq, fanShift_lt_at_other (hi := hℓ_len) hℓ_s, ← heℓ_eq]
    rw [hlc, ← hT_mid.2]
    exact hγs_eℓ
  have hcℓ_miss := F.mem_missingColors_fanShift_other_edge hc le_rfl hℓ_len
  have hR_max : IsMaximalKempeChain (Sg.deleteEdges {F.edge ℓ}) γ_ℓ c_s neg_sa
      v_s (F.otherVertex ℓ) R :=
    isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hq_ne)
      ((isTrail_transferWalkDeleteEdges_iff _ _).mpr (isTrail_append_left (hT_eq ▸ hT.isTrail)))
      hR_kw (hR_last ▸ hcℓ_miss)
  have hc_s_ℓ := F.mem_missingColors_fanShift_other_edge hc hℓ_s.le hs_lt
  have hneg_pres_ℓ : neg_sa ∈ presentColors (Sg.deleteEdges {F.edge ℓ}).graph γ_ℓ v_s := by
    obtain ⟨v₁, e₁, h₁, _, _, he₁_mem, he₁_col⟩ := hT.exists_first_edge
    obtain ⟨v', f, hf, q', hq_eq⟩ := cons_of_not_nil q_last hq_ne
    have hkw_c := hT.isKempeWalk
    rw [hT_eq, hq_eq, Graph.Walk.cons_append, isKempeWalk_cons] at hkw_c
    have hfe : f = e₁ := hγ_s.coloring.inj_at_vertex hf.inc_left h₁.inc_left
      (hkw_c.1.trans he₁_col.symm)
    have he₁_q : e₁ ∈ q_last.edges := by rw [hq_eq, Graph.Walk.edges_cons, ← hfe]; simp
    have he₁_eℓ : e₁ ≠ F.edge ℓ := fun heq ↦ heℓ_not_q (heq ▸ he₁_q)
    have he₁_inc : (Sg.deleteEdges {F.edge ℓ}).graph.Inc e₁ v_s := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      have h1 := h₁.inc_left
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
      exact ⟨h1.1, he₁_eℓ⟩
    exact mem_presentColors_iff.mpr ⟨e₁, he₁_inc, (hagree e₁ he₁_q v_s).trans he₁_col⟩
  let γ_ℓ' := swapOnWalk γ_ℓ c_s neg_sa R
  have hγ_ℓ' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge ℓ}) k γ_ℓ' :=
    hγ_ℓ.swap_of_isMaximalKempeChain hR_max hc_s_ℓ hneg_pres_ℓ
  have ha_ℓ := F.mem_missingColors_fanShift_hinge_edge hℓ_len ha
  have ha_ℓ' : a ∈ missingColors (Sg.deleteEdges {F.edge ℓ}).graph k γ_ℓ' u := by
    rw [swapOnWalk_missingColors_of_ne hγ_ℓ.coloring hc_s0 hneg_sa0 hR_max
      (F.otherVertex_ne s).symm (F.otherVertex_ne ℓ).symm]
    exact ha_ℓ
  have hlast_ℓ' : lastColorOfWalk γ_ℓ 0 R ∈
      missingColors (Sg.deleteEdges {F.edge ℓ}).graph k γ_ℓ' (F.otherVertex ℓ) :=
    swapOnWalk_mem_missingColors_end hγ_ℓ.coloring hc_s0 hneg_sa0 hR_max hc_s_ℓ hneg_pres_ℓ
  have hlast_val : lastColorOfWalk γ_ℓ 0 R = -(signToInt (Sg.sign (F.edge ℓ))) * a := by
    have harg := congrArg (kempePerm c_s neg_sa) hR_last
    rw [kempePerm_invol hc_s0 hneg_sa0, hperm_eq] at harg
    have hcℓ_eq : c (F.edge ℓ) = -(signToInt (Sg.sign (F.edge ℓ))) * b := by
      calc c (F.edge ℓ) = -(signToInt (Sg.sign (F.edge ℓ))) * fanReturnColor Sg c (F.edge ℓ) :=
          (neg_signToInt_mul_fanReturnColor Sg c (F.edge ℓ)).symm
        _ = -(signToInt (Sg.sign (F.edge ℓ))) * b := by rw [hr_ℓ]
    rw [hcℓ_eq, kempePerm_neg_signToInt_mul ha0 hb0, kempePerm_apply_right] at harg
    exact harg
  rw [hlast_val] at hlast_ℓ'
  exact contradict_of_missing_pair F hno hγ_ℓ' ha_ℓ' hlast_ℓ'

/-- Elimination of form `(a)` in Claim `\label{cl:le1-chain-order}`: the chain `T` cannot
follow `P e_0 u e_j Q e_ℓ u` when `Q` contains no fan edge. -/
theorem le1_not_form_a {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {c : β → ℤ} (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (F : SignedFan Sg e₀ u γ₀ c)
    (hno : ¬ ∃ γ, IsZeroFreeSignedEdgeColoring Sg k γ)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    {ℓ j : ℕ} (hℓ_j : ℓ < j) (hj_s : j < F.lastIndex)
    (hr_ℓ : fanReturnColor Sg c (F.edge ℓ) = fanReturnColor Sg c (F.edge F.lastIndex))
    (habs : |a| ≠ |fanReturnColor Sg c (F.edge F.lastIndex)|)
    (hγj_u : fanShift Sg u γ₀ c F F.lastIndex (F.edge j) u =
      -fanReturnColor Sg c (F.edge F.lastIndex))
    {v₀ : α}
    {P : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) v₀}
    {Q : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex j) (F.otherVertex ℓ)}
    (h₁ : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink e₀ v₀ u)
    (h₂ : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink (F.edge j) u (F.otherVertex j))
    (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
      (F.edge ℓ) (F.otherVertex ℓ) u)
    (hT : IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
      (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
      (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a) (F.otherVertex F.lastIndex) u
      ((P.append (.cons e₀ h₁ (.cons (F.edge j) h₂ Q))).append h_last.toWalk))
    (hQ_not_fan : ∀ e ∈ Q.edges, e ∉ F.edges) : False := by
  let s := F.lastIndex
  let e_s := F.edge s
  let e_j := F.edge j
  let v_j := F.otherVertex j
  let c_j := c e_j
  let e_ℓ := F.edge ℓ
  let v_ℓ := F.otherVertex ℓ
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hℓ_len : ℓ < F.edges.length := by omega
  have hj_len : j < F.edges.length := by omega
  have heℓ_eq : F.edge ℓ = F.edges[ℓ] := F.edge_eq_getElem hℓ_len
  have hej_eq : F.edge j = F.edges[j] := F.edge_eq_getElem hj_len
  have hℓ_s : ℓ < s := hℓ_j.trans hj_s
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : Finite E((Sg.deleteEdges {e_ℓ}).graph) := finite_edgeSet_deleteEdges {e_ℓ}
  have _ : (Sg.deleteEdges {e_ℓ}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  obtain ⟨ha0, _, hb0', _, hperm_eq'⟩ := F.last_kempe_facts hc hγ₀ ha
  have hb0 : b ≠ 0 := hb0'
  have hperm_eq : ∀ z, kempePerm (c e_s) neg_sa z = kempePerm a b z := hperm_eq'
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
  have hQ_ne : ¬ Q.Nil := by
    intro hnil
    have hstep : γ_s e_ℓ v_ℓ = kempePerm a b c_j := by
      rw [← hγs_ej, ← hperm_eq]
      have hkw := hT.isKempeWalk
      rw [Graph.IsLink.toWalk_eq_cons] at hkw
      have hinner :
          (P.append (.cons e₀ h₁ .nil)).append (.cons (F.edge j) h₂ Q) =
            P.append (.cons e₀ h₁ (.cons (F.edge j) h₂ Q)) := by
        rw [← Graph.Walk.append_assoc, Graph.Walk.cons_append, Graph.Walk.nil_append]
      rw [← hinner] at hkw
      exact kempeWalk_consecutive_of_nil hnil hkw
    have hγs_eℓ : γ_s e_ℓ v_ℓ = c e_ℓ := by
      dsimp only [γ_s, e_ℓ]
      rw [heℓ_eq, fanShift_lt_at_other (hi := hℓ_len) hℓ_s, ← heℓ_eq]
    have habs_eq : |a| = |b| := by
      have h1 : |c e_ℓ| = |b| := by
        calc |c e_ℓ| = |fanReturnColor Sg c e_ℓ| := (abs_fanReturnColor Sg c e_ℓ).symm
          _ = |b| := by rw [hr_ℓ]
      have h2 : |kempePerm a b c_j| = |a| := by
        apply abs_kempePerm_of_abs_eq_right hb0
        rw [hcj_eq]
        cases Sg.sign e_j <;> simp
      rw [← h2, ← hstep, hγs_eℓ, h1]
    exact habs habs_eq
  have hnot_eℓ : ∀ e ∈ Q.edges, e ∉ ({e_ℓ} : Set β) := fun e he hemem ↦
    hQ_not_fan e he ((Set.mem_singleton_iff.mp hemem) ▸ F.mem_edges ℓ)
  let γ_ℓ := fanShift Sg u γ₀ c F ℓ
  let Q' := transferWalkDeleteEdges Q hnot_eℓ
  have hγ_ℓ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_ℓ}) k γ_ℓ := by
    have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ hℓ_len
    rwa [← heℓ_eq] at h
  have hagree : ∀ e ∈ Q.edges, ∀ w, γ_ℓ e w = γ_s e w := fun e he w ↦
    (fanShift_eq_of_notMem_fan F (hQ_not_fan e he) w).trans
      (fanShift_eq_of_notMem_fan F (hQ_not_fan e he) w).symm
  let sa_j := signToInt (Sg.sign e_j) * a
  have hsa_j0 : sa_j ≠ 0 := mul_ne_zero (signToInt_ne_zero _) ha0
  have hcj0 : c_j ≠ 0 := by
    rw [hcj_eq]
    exact mul_ne_zero (signToInt_ne_zero _) hb0
  have hperm_j : ∀ z, kempePerm c_j sa_j z = kempePerm (c e_s) neg_sa z := fun z ↦ by
    dsimp only [sa_j]
    rw [hcj_eq, kempePerm_signToInt_mul_both (Sg.sign e_j) hb0 ha0, kempePerm_comm, hperm_eq]
  have hT_rew : (P.append (.cons e₀ h₁ (.cons e_j h₂ Q))).append h_last.toWalk =
      (P.append (Graph.Walk.cons e₀ h₁ (Graph.Walk.cons e_j h₂ .nil))).append
        (Q.append h_last.toWalk) := by
    have h1 : (P.append (Graph.Walk.cons e₀ h₁ (Graph.Walk.cons e_j h₂ .nil))).append Q =
        P.append (Graph.Walk.cons e₀ h₁ (Graph.Walk.cons e_j h₂ Q)) := by
      rw [← Graph.Walk.append_assoc, Graph.Walk.cons_append, Graph.Walk.cons_append,
        Graph.Walk.nil_append]
    rw [← h1, ← Graph.Walk.append_assoc]
  have hkw_T := hT.isKempeWalk
  rw [hT_rew, isKempeWalk_append_iff] at hkw_T
  have hQ_tail := isKempeWalk_prefix_next hQ_ne (by
    rw [← Graph.IsLink.toWalk_eq_cons]
    exact hkw_T.2)
  have hQ_first : firstColorOfWalk γ_s 0 Q = sa_j := by
    have hkw_Q : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s (c e_s) neg_sa
        (Q.append h_last.toWalk) (kempePerm (c e_s) neg_sa c_j) := by
      have hreq := hkw_T.2
      have hne_pref : ¬ (P.append (.cons e₀ h₁ (Graph.Walk.cons e_j h₂ .nil))).Nil := by
        intro hnil
        have hl : (P.append (.cons e₀ h₁ (Graph.Walk.cons e_j h₂ .nil))).length = 0 :=
          (Graph.Walk.length_eq_zero_iff).mpr hnil
        rw [Graph.Walk.length_append, Graph.Walk.length_cons, Graph.Walk.length_cons] at hl
        omega
      rw [nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hne_pref,
        lastColorOfWalk_append_of_not_nil _ _ _ (by intro h; cases h),
        lastColorOfWalk_cons_cons, lastColorOfWalk_singleton] at hreq
      have h1 : fanShift Sg u γ₀ c F F.lastIndex e_j (F.otherVertex j) = c_j := hγs_ej
      rw [h1] at hreq
      exact hreq
    have hQ_pref : IsKempeWalk (Sg.deleteEdges {e_s}).graph γ_s (c e_s) neg_sa
        Q (kempePerm (c e_s) neg_sa c_j) := by
      rw [isKempeWalk_append_iff] at hkw_Q
      exact hkw_Q.1
    have hkperm : kempePerm b a (signToInt (Sg.sign e_j) * b) = sa_j := by
      dsimp only [sa_j]
      cases Sg.sign e_j <;> simp [hb0]
    rw [hQ_pref.firstColorOfWalk_eq hQ_ne, hperm_eq, hcj_eq, kempePerm_comm, hkperm]
  have hQ'_kw : IsKempeWalk (Sg.deleteEdges {e_ℓ}).graph γ_ℓ c_j sa_j Q' sa_j := by
    have h := (isKempeWalk_transferWalkDeleteEdges_iff Q hnot_eℓ hagree hperm_j).mpr hQ_tail.1
    rwa [hQ_first] at h
  have hQ'_last : kempePerm c_j sa_j (lastColorOfWalk γ_ℓ 0 Q') = c e_ℓ := by
    have hlc : lastColorOfWalk γ_ℓ 0 Q' = lastColorOfWalk γ_s 0 Q :=
      lastColorOfWalk_transferWalkDeleteEdges 0 Q hnot_eℓ hagree
    have hγs_eℓ : γ_s e_ℓ v_ℓ = c e_ℓ := by
      dsimp only [γ_s, e_ℓ]
      rw [heℓ_eq, fanShift_lt_at_other (hi := hℓ_len) hℓ_s, ← heℓ_eq]
    rw [hlc, hperm_j, ← hQ_tail.2]
    exact hγs_eℓ
  have hcℓ_miss : c e_ℓ ∈ missingColors (Sg.deleteEdges {e_ℓ}).graph k γ_ℓ v_ℓ := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc le_rfl hℓ_len
    rwa [← heℓ_eq] at h
  have hQ_trail : Q.IsTrail := by
    have htr := isTrail_append_right (isTrail_append_left hT.isTrail)
    rw [Graph.Walk.isTrail_def, Graph.Walk.edges_cons, Graph.Walk.edges_cons] at htr
    exact (Graph.Walk.isTrail_def _).mpr (List.nodup_cons.mp (List.nodup_cons.mp htr).2).2
  have hQ'_max : IsMaximalKempeChain (Sg.deleteEdges {e_ℓ}) γ_ℓ c_j sa_j v_j v_ℓ Q' :=
    isMaximalKempeChain_of_next_missing (by rw [nil_transferWalkDeleteEdges_iff]; exact hQ_ne)
      ((isTrail_transferWalkDeleteEdges_iff _ _).mpr hQ_trail)
      hQ'_kw (hQ'_last ▸ hcℓ_miss)
  have hcj_miss : c_j ∈ missingColors (Sg.deleteEdges {e_ℓ}).graph k γ_ℓ v_j := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc hℓ_j.le hj_len
    rwa [← heℓ_eq, ← hej_eq] at h
  have hsaj_pres : sa_j ∈ presentColors (Sg.deleteEdges {e_ℓ}).graph γ_ℓ v_j := by
    obtain ⟨v'', f, hf, q'', hQ_cons⟩ := cons_of_not_nil Q hQ_ne
    have hf_mem : f ∈ Q.edges := by rw [hQ_cons, Graph.Walk.edges_cons]; simp
    have hfe_not_fan : f ∉ F.edges := hQ_not_fan f hf_mem
    have hfe_not_eℓ : f ≠ e_ℓ := fun heq ↦ hfe_not_fan (heq ▸ F.mem_edges ℓ)
    have hf_inc : (Sg.deleteEdges {e_ℓ}).graph.Inc f v_j := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
      have h1 := hf.inc_left
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc] at h1
      exact ⟨h1.1, hfe_not_eℓ⟩
    have hf_col : γ_ℓ f v_j = sa_j := by
      rw [hagree f hf_mem v_j]
      have hfc : firstColorOfWalk γ_s 0 Q = γ_s f v_j := by
        rw [hQ_cons, firstColorOfWalk_cons]
      exact hfc.symm.trans hQ_first
    exact mem_presentColors_iff.mpr ⟨f, hf_inc, hf_col⟩
  let γ_ℓ' := swapOnWalk γ_ℓ c_j sa_j Q'
  have hγ_ℓ' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_ℓ}) k γ_ℓ' :=
    hγ_ℓ.swap_of_isMaximalKempeChain hQ'_max hcj_miss hsaj_pres
  have ha_ℓ : a ∈ missingColors (Sg.deleteEdges {e_ℓ}).graph k γ_ℓ u := by
    have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) hℓ_len
    rw [← heℓ_eq] at h
    exact h.symm ▸ ha
  have ha_ℓ' : a ∈ missingColors (Sg.deleteEdges {e_ℓ}).graph k γ_ℓ' u := by
    rw [swapOnWalk_missingColors_of_ne hγ_ℓ.coloring hcj0 hsa_j0 hQ'_max
      (F.otherVertex_ne j).symm (F.otherVertex_ne ℓ).symm]
    exact ha_ℓ
  have hlast_ℓ' : lastColorOfWalk γ_ℓ 0 Q' ∈
      missingColors (Sg.deleteEdges {e_ℓ}).graph k γ_ℓ' v_ℓ :=
    swapOnWalk_mem_missingColors_end hγ_ℓ.coloring hcj0 hsa_j0 hQ'_max hcj_miss hsaj_pres
  have hlast_val : lastColorOfWalk γ_ℓ 0 Q' = -(signToInt (Sg.sign e_ℓ)) * a := by
    have harg := congrArg (kempePerm c_j sa_j) hQ'_last
    rw [kempePerm_invol hcj0 hsa_j0, hperm_j, hperm_eq] at harg
    have hcℓ_eq : c e_ℓ = -(signToInt (Sg.sign e_ℓ)) * b := by
      calc c e_ℓ = -(signToInt (Sg.sign e_ℓ)) * fanReturnColor Sg c e_ℓ :=
          (neg_signToInt_mul_fanReturnColor Sg c e_ℓ).symm
        _ = -(signToInt (Sg.sign e_ℓ)) * b := by rw [hr_ℓ]
    rw [hcℓ_eq, kempePerm_neg_signToInt_mul ha0 hb0, kempePerm_apply_right] at harg
    exact harg
  rw [hlast_val] at hlast_ℓ'
  exact contradict_of_missing_pair F hno hγ_ℓ' ha_ℓ' hlast_ℓ'

end Claims

end Papers.arxiv_2609_33108
