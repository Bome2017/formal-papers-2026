module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14673.CyclePerturbations

/-!
# Global Uniqueness of the Negative Edge on a Spectral-Radius Maximizer

Formalization of Claim 3.8 of `arXiv:2604.14673`, under standard Lean axioms:
no negative edge of a spectral-radius maximizer $\Gamma^* \in \mathbf{\Gamma}_{r,s}$
($3 \le r \le s$, $4 \le s$) lies outside a shortest chordless negative cycle $C$, and hence
$\Gamma^*$ has a unique negative edge lying on a rotated shortest chordless negative cycle.

## Main declarations

* `not_isNegEdge_outside_shortest_cycle`: Claim 3.8, no negative edge lies
  outside a shortest chordless negative cycle $C$.
* `maximizer_unique_negEdge_on_shortest_cycle`: combined characterization producing the unique
  negative edge $v_1 v_2$ on a shortest chordless negative cycle $C$ with $v_1 \in X, v_2 \in Y$.
* `not_isNegEdge_outside_cycle`: general corollary that no negative edge lies outside any
  negative cycle of a maximizer.

## Source correspondence

Corresponds to `signedbi-8.tex` Section 3 (lines 770–868):
* Claim 3.8 (`\label{non}`, lines 770–867): `not_isNegEdge_outside_shortest_cycle`,
  `not_isNegEdge_outside_cycle`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_14673

section LocalCycleHelpers

private lemma isNegEdge_of_walk_sign_neg {V : Type*} {Γ : SignedSimpleGraph V} :
    ∀ {u v : V} (w : Γ.graph.Walk u v), w.sign Γ.sign = -1 →
      ∃ a b : V, s(a, b) ∈ w.edges ∧ Γ.IsNegEdge a b
  | _, _, .nil, hw => by simp at hw
  | x, _, .cons (v := z) hadj q, hw => by
    rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def] at hw
    rcases Γ.edgeSign_eq_one_or_neg_one hadj with h1 | h1
    · rw [h1, one_mul] at hw
      obtain ⟨a, b, hm, hn⟩ := isNegEdge_of_walk_sign_neg q hw
      exact ⟨a, b, by simp [hm], hn⟩
    · exact ⟨x, z, by simp, ⟨hadj, h1⟩⟩

private lemma exists_negEdge_mem_edges_of_isNegCycle {V : Type*} {Γ : SignedSimpleGraph V}
    {u : V} {c : Γ.graph.Walk u u} (hc : Γ.IsNegCycle c) :
    ∃ a b : V, s(a, b) ∈ c.edges ∧ Γ.IsNegEdge a b :=
  isNegEdge_of_walk_sign_neg c hc.2

private lemma walk_sign_of_edges_perm {V : Type*} {Γ : SignedSimpleGraph V}
    {u₁ v₁ : V} {c₁ : Γ.graph.Walk u₁ u₁} {c₂ : Γ.graph.Walk v₁ v₁}
    (hperm : c₁.edges.Perm c₂.edges) : c₁.sign Γ.sign = c₂.sign Γ.sign := by
  classical
  let g : V → V → ℤˣ := fun x y ↦ if h : Γ.graph.Adj x y then Γ.edgeSign h else 1
  have hg : ∀ x y : V, g x y = g y x := fun x y ↦ by
    by_cases h : Γ.graph.Adj x y
    · have h' : Γ.graph.Adj y x := h.symm
      dsimp only [g]; split_ifs; exact (Γ.edgeSign_symm h).symm
    · have h' : ¬ Γ.graph.Adj y x := fun h0 ↦ h h0.symm
      dsimp only [g]; split_ifs; rfl
  let f : Sym2 V → ℤˣ := Sym2.lift ⟨g, hg⟩
  have hwalk : ∀ {a b : V} (w : Γ.graph.Walk a b), w.sign Γ.sign = (w.edges.map f).prod := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy q ih =>
      rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons,
        ih, ← SignedSimpleGraph.edgeSign_def]
      congr 1; simp only [f, Sym2.lift_mk, g]; split_ifs; rfl
  rw [hwalk c₁, hwalk c₂]
  exact (hperm.map _).prod_eq

private lemma rotate_cycle_to_edge_head {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {a b : V} (hadj : G.Adj a b)
    (he : s(a, b) ∈ c.edges) :
    ∃ (p : G.Walk b a),
      (SimpleGraph.Walk.cons hadj p).IsCycle ∧
      (SimpleGraph.Walk.cons hadj p).length = c.length ∧
      (SimpleGraph.Walk.cons hadj p).edges.Perm c.edges := by
  classical
  have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges he
  let c₁ := c.rotate a ha
  have hc₁ : c₁.IsCycle := hc.rotate ha
  have hc₁_len : c₁.length = c.length := c.length_rotate a ha
  have hc₁_perm : c₁.edges.Perm c.edges := (c.rotate_edges a ha).perm
  have he₁ : s(a, b) ∈ c₁.edges := hc₁_perm.mem_iff.mpr he
  rcases SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
      hc₁.isPath_dropLast he₁ with h1 | h2
  · cases hc₁_eq : c₁ with
    | nil => exact (hc₁.ne_nil hc₁_eq).elim
    | @cons _ v _ h' q =>
      rw [hc₁_eq, SimpleGraph.Walk.snd_cons] at h1
      have hv : v = b := h1.symm; subst hv
      exact ⟨q, hc₁_eq ▸ hc₁, hc₁_eq ▸ hc₁_len, hc₁_eq ▸ hc₁_perm⟩
  · cases hrev : c₁.reverse with
    | nil =>
      exfalso
      have hlen0 := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen0
      have := hc₁.three_le_length; omega
    | @cons _ v _ _ q =>
      have hsnd : c₁.reverse.snd = c₁.penultimate := SimpleGraph.Walk.snd_reverse c₁
      rw [hrev, SimpleGraph.Walk.snd_cons] at hsnd
      have hv : v = b := hsnd.trans h2.symm; subst hv
      refine ⟨q, hrev ▸ hc₁.reverse, ?_, ?_⟩
      · rw [← hrev, SimpleGraph.Walk.length_reverse, hc₁_len]
      · rw [← hrev, SimpleGraph.Walk.edges_reverse]; exact (List.reverse_perm _).trans hc₁_perm

private lemma isNegCycle_rotate_rev {V : Type*} {Γ : SignedSimpleGraph V} {v₁ v₂ : V}
    {h₁₂ : Γ.graph.Adj v₁ v₂} {p : Γ.graph.Walk v₂ v₁}
    (hC : Γ.IsNegCycle (.cons h₁₂ p)) :
    Γ.IsNegCycle (.cons h₁₂.symm p.reverse) := by
  obtain ⟨hp_path, hp_no⟩ := (SimpleGraph.Walk.cons_isCycle_iff p h₁₂).mp hC.1
  have hcyc : (SimpleGraph.Walk.cons h₁₂.symm p.reverse).IsCycle := by
    refine (SimpleGraph.Walk.cons_isCycle_iff p.reverse h₁₂.symm).mpr ⟨hp_path.reverse, fun hm ↦ ?_⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hm
    exact hp_no hm
  have hsign : (SimpleGraph.Walk.cons h₁₂.symm p.reverse).sign Γ.sign = -1 := by
    have horig := hC.2
    rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def] at horig ⊢
    rw [Γ.edgeSign_symm h₁₂, SimpleGraph.Walk.sign_reverse]
    rcases Int.units_eq_one_or (p.sign Γ.sign) with hs | hs
    · simpa [hs] using horig
    · simpa [hs] using horig
  exact ⟨hcyc, hsign⟩

end LocalCycleHelpers

section Case1

private lemma case1_half {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (hAB : (A = X ∧ B = Y) ∨ (A = Y ∧ B = X))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ u₁ u₂ u₃ : V, x u₁ = 0 → x u₂ = 0 → x u₃ = 0 → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃)
    {v₁ v₂ : V} (hv₁A : v₁ ∈ A) (hv₂B : v₂ ∈ B)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    {p : Γstar.graph.Walk v₂ v₁}
    (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (hC_chord : (SimpleGraph.Walk.cons h₁₂ p).IsChordless)
    (hC_min : ∀ ⦃w : V⦄ (C' : Γstar.graph.Walk w w),
      Γstar.IsNegCycle C' → (SimpleGraph.Walk.cons h₁₂ p).length ≤ C'.length)
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂))
    {a b : V} (hneg_ab : Γstar.IsNegEdge a b)
    (hout_ab : s(a, b) ∉ (SimpleGraph.Walk.cons h₁₂ p).edges)
    (honly_all : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hno_c4 : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
      Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
      s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂') ∧
      s(a, b) ≠ s(v₂', v₃) ∧ s(a, b) ≠ s(v₃, v₀))
    (hxa : x a = 0) (hxb : x b = 0)
    (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    {j : ℕ} (hj_half : j ≤ p.length / 2) (ha_eq : p.getVert j = a) : False := by
  classical
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hbip_AB : Γstar.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hbip, hbip.symm]
  have hdisj_AB : Disjoint A B := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hdisj, hdisj.symm]
  have hAB_ne : ∀ u ∈ A, ∀ v ∈ B, u ≠ v :=
    fun u hu v hv h ↦ Finset.disjoint_left.mp hdisj_AB hu (h ▸ hv)
  have hab_ne : a ≠ b := Γstar.graph.ne_of_adj hneg_ab.adj
  have hx_pos_out : ∀ w : V, w ≠ a → w ≠ b → 0 < x w := fun w hwa hwb ↦ by
    refine lt_of_le_of_ne (hx_nn w) fun h0 ↦ ?_
    rcases hzero_three a b w hxa hxb h0.symm with h | h | h
    exacts [hab_ne h, hwa h.symm, hwb h.symm]
  obtain ⟨⟨m, hm⟩, hC_ge6⟩ := SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
    hbip.isBipartite hcls.isNegC4Free hC_neg
  have ht_eq : (SimpleGraph.Walk.cons h₁₂ p).length = 2 * m := by omega
  have hp_len : p.length = 2 * m - 1 := by
    change p.length + 1 = 2 * m at ht_eq; omega
  have hm3 : 3 ≤ m := by omega
  have hj_le : j ≤ m - 1 := by rw [hp_len] at hj_half; omega
  have hj_p : j ≤ p.length := by rw [hp_len]; omega
  have hp_path : p.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff p h₁₂).mp hC_neg.1).1
  have hp_pos := not_mem_edges_tail_of_unique_cycle_negEdge hC_neg.1 honly_C
  have hv₁_ne_a : v₁ ≠ a := fun h ↦ by
    have he1 : p.getVert p.length = v₁ := p.getVert_length
    have hinj := hp_path.getVert_injOn hj_p (le_refl p.length) (ha_eq.trans (h.symm.trans he1.symm))
    rw [hp_len] at hinj; omega
  have hv₁_ne_b : v₁ ≠ b := fun h ↦ hb_not (h ▸ SimpleGraph.Walk.start_mem_support _)
  have hv₂_ne_b : v₂ ≠ b := fun h ↦ hb_not (by
    rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr (h ▸ p.start_mem_support)))
  have hpos_v₁ : 0 < x v₁ := hx_pos_out v₁ hv₁_ne_a hv₁_ne_b
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · -- Subcase 1a: j = 0 (a = v₂)
    have ha_v₂ : a = v₂ := ha_eq.symm.trans p.getVert_zero
    clear ha_eq
    subst a
    have hbA : b ∈ A := hbip_AB.symm.mem_of_mem_adj hv₂B hneg_ab.adj
    let vt := p.getVert (p.length - 1)
    have hpl1 : p.length - 1 ≤ p.length := Nat.sub_le _ _
    have hvt_supp : vt ∈ (SimpleGraph.Walk.cons h₁₂ p).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons.mpr (Or.inr (p.getVert_mem_support (p.length - 1)))
    have hvt_ne_v₂ : vt ≠ v₂ := fun h ↦ by
      have h0 : p.getVert 0 = v₂ := p.getVert_zero
      have hinj := hp_path.getVert_injOn hpl1 (Nat.zero_le p.length) (h.trans h0.symm)
      rw [hp_len] at hinj; omega
    have hvt_ne_b : vt ≠ b := fun h ↦ hb_not (h ▸ hvt_supp)
    have hvt_ne_v₁ : vt ≠ v₁ := fun h ↦ by
      have he1 : p.getVert p.length = v₁ := p.getVert_length
      have hinj := hp_path.getVert_injOn hpl1 (le_refl p.length) (h.trans he1.symm)
      rw [hp_len] at hinj; omega
    have hpos_vt : 0 < x vt := hx_pos_out vt hvt_ne_v₂ hvt_ne_b
    have hvt_B : vt ∈ B :=
      (getVert_mem_bipartite hbip_AB.symm p hv₂B (p.length - 1) hpl1).1 ⟨m - 1, by omega⟩
    have hvt_v₁ : Γstar.graph.Adj vt v₁ := by
      have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega), p.getVert_length] at hadj
    have hnadj_bvt : ¬ Γstar.graph.Adj b vt := fun hbv ↦
      (hno_c4 h₁₂ hneg_ab.adj hbv hvt_v₁ hv₁_ne_b hvt_ne_v₂.symm).2.1 rfl
    let Γ' := Γstar.addPosEdge b vt
    have hbip' : Γ'.HasBipartiteSizes r s :=
      hasBipartiteSizes_addPosEdge_sym hdisj huniv hX hY hbip hAB (Or.inl ⟨hbA, hvt_B⟩)
    have hunb' : Γ'.IsUnbalanced := isUnbalanced_addPosEdge_of_walk hC_neg
    have hc4' : Γ'.IsNegC4Free := by
      by_contra hnot
      obtain ⟨w₂, w₃, hw₂_ne_b, -, -, hvt_w₂, hw₂₃_adj, -, hsign_cases⟩ :=
        exists_neg_pos_pos_of_not_isNegC4Free_addPosEdge hcls.isNegC4Free honly_all
          (hAB_ne b hbA vt hvt_B) hnadj_bvt hnot
      have hw₂_A : w₂ ∈ A := hbip_AB.symm.mem_of_mem_adj hvt_B hvt_w₂
      have hw₃_B : w₃ ∈ B := hbip_AB.mem_of_mem_adj hw₂_A hw₂₃_adj
      rcases hsign_cases with ⟨hn1, _, _⟩ | ⟨_, hn2, hp3⟩ | ⟨hp1, hp2, hn3⟩
      · rcases honly_all vt w₂ hn1 with h | h
        · exact hvt_ne_v₂ (sym2_eq_bipartite_swap hdisj_AB hv₁A hv₂B hvt_B hw₂_A h.symm).2.symm
        · exact hvt_ne_v₂ (sym2_eq_bipartite_swap hdisj_AB hbA hv₂B hvt_B hw₂_A
            (Sym2.eq_swap.trans h.symm)).2.symm
      · rcases honly_all w₂ w₃ hn2 with h | h
        · obtain ⟨hw₂₁, hw₃₂⟩ := sym2_eq_bipartite_same hdisj_AB hw₂_A hw₃_B hv₁A hv₂B h
          subst w₂; subst w₃
          exact Γstar.not_isPosEdge_and_isNegEdge v₂ b ⟨hp3, hneg_ab⟩
        · exact hw₂_ne_b (sym2_eq_bipartite_same hdisj_AB hw₂_A hw₃_B hbA hv₂B
            (h.trans Sym2.eq_swap)).1
      · have hw₃_eq_v₂ : w₃ = v₂ := by
          rcases honly_all w₃ b hn3 with h | h
          · exact absurd (sym2_eq_bipartite_swap hdisj_AB hv₁A hv₂B hw₃_B hbA h.symm).1 hv₁_ne_b
          · exact (sym2_eq_bipartite_same hdisj_AB hbA hv₂B hbA hw₃_B
              ((Sym2.eq_swap.trans h.symm).trans Sym2.eq_swap)).2.symm
        subst w₃
        have hw₂_ne_v₁ : w₂ ≠ v₁ := fun h ↦ by
          subst w₂; exact Γstar.not_isPosEdge_and_isNegEdge v₁ v₂ ⟨hp2, hneg₁₂⟩
        have hs1 := hp1.edgeSign_eq hvt_w₂
        have hs2 := hp2.edgeSign_eq hw₂₃_adj
        have hs3 : Γstar.edgeSign h₁₂ = -1 := hneg₁₂.edgeSign_eq h₁₂
        have hs4 : Γstar.edgeSign hvt_v₁ = 1 := by
          have hpos_v₁vt : Γstar.IsPosEdge v₁ vt := by
            refine (Γstar.isPosEdge_iff_adj_and_not_isNegEdge v₁ vt).mpr ⟨hvt_v₁.symm, fun hn ↦ ?_⟩
            rcases honly_all v₁ vt hn with h | h
            · exact hvt_ne_v₂ (sym2_eq_bipartite_same hdisj_AB hv₁A hvt_B hv₁A hv₂B h).2
            · exact hv₁_ne_b (sym2_eq_bipartite_same hdisj_AB hv₁A hvt_B hbA hv₂B
                (h.trans Sym2.eq_swap)).1
          exact (Γstar.edgeSign_symm hvt_v₁).symm.trans (hpos_v₁vt.edgeSign_eq hvt_v₁.symm)
        apply (SignedSimpleGraph.isNegC4Free_def Γstar).mp hcls.isNegC4Free
        rw [SignedSimpleGraph.hasNegCycleOfLength_four_iff]
        refine ⟨v₁, v₂, w₂, vt, h₁₂, hw₂₃_adj.symm, hvt_w₂.symm, hvt_v₁,
          hw₂_ne_v₁.symm, hvt_ne_v₂.symm, ?_⟩
        rw [Γstar.edgeSign_symm hw₂₃_adj, Γstar.edgeSign_symm hvt_w₂, hs3, hs2, hs1, hs4]
        decide
    have hlt := Γstar.index_lt_addPosEdge hx_ne hx_eig
      (mul_nonneg (hx_nn b) (hx_nn vt)) (Or.inr hpos_vt.ne')
      (hAB_ne b hbA vt hvt_B) hnadj_bvt
    linarith [hmax Γ' ⟨hunb', hbip', hc4'⟩]
  · have hv₂_ne_a : v₂ ≠ a := fun h ↦ by
      have h0 : p.getVert 0 = v₂ := p.getVert_zero
      have hinj := hp_path.getVert_injOn (Nat.zero_le p.length) hj_p (h0.trans (h.trans ha_eq.symm))
      omega
    have hpos_v₂ : 0 < x v₂ := hx_pos_out v₂ hv₂_ne_a hv₂_ne_b
    rcases Nat.even_or_odd j with hj_even | hj_odd
    · -- Subcase 1c: j ≥ 2 is even (a ∈ B, b ∈ A)
      have haB : a ∈ B := by
        rw [← ha_eq]; exact (getVert_mem_bipartite hbip_AB.symm p hv₂B j hj_p).1 hj_even
      have hbA : b ∈ A := hbip_AB.symm.mem_of_mem_adj haB hneg_ab.adj
      have hnadj_v₂b : ¬ Γstar.graph.Adj v₂ b := by
        intro h2b
        rcases eq_or_lt_of_le (show 2 ≤ j by obtain ⟨k, hk⟩ := hj_even; omega) with rfl | hj4
        · have hv₃_ne_b : p.getVert 1 ≠ b := fun h ↦ hb_not (by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons.mpr (Or.inr (h ▸ p.getVert_mem_support 1)))
          have h23 : Γstar.graph.Adj v₂ (p.getVert 1) := by
            simpa [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
          have h34 : Γstar.graph.Adj (p.getVert 1) a := by
            simpa [ha_eq] using p.adj_getVert_succ (i := 1) (by omega)
          exact (hno_c4 h23 h34 hneg_ab.adj h2b.symm hv₂_ne_a hv₃_ne_b).2.2.1 rfl
        · have hbi : Γstar.graph.Adj b (p.getVert 0) := by
            rw [SimpleGraph.Walk.getVert_zero]; exact h2b.symm
          have hbi_pos : s(b, p.getVert 0) ≠ s(a, b) := by
            rw [SimpleGraph.Walk.getVert_zero]
            intro h
            exact hv₂_ne_a (sym2_eq_bipartite_same hdisj_AB hbA hv₂B hbA haB
              (h.trans Sym2.eq_swap)).2
          exact case1_short_cycle_b_back hp_path honly_C honly_all hC_neg.1 hneg_ab hb_not
            (Nat.zero_le j) hj_p ha_eq hbi hbi_pos (by rw [ht_eq]; omega) hC_min
      have hno_common_1b : ∀ u₂ : V, ¬ (Γstar.graph.Adj v₁ u₂ ∧ Γstar.graph.Adj b u₂) := by
        rintro u₂ ⟨h₁u, hbu⟩
        have hu₂B : u₂ ∈ B := hbip_AB.mem_of_mem_adj hv₁A h₁u
        have hu₂_ne_v₂ : u₂ ≠ v₂ := fun h ↦ hnadj_v₂b (h ▸ hbu.symm)
        have hu₂_ne_a : u₂ ≠ a := fun h ↦ by
          subst h
          have ha_supp : u₂ ∈ (SimpleGraph.Walk.cons h₁₂ p).support := by
            rw [SimpleGraph.Walk.support_cons, ← ha_eq]
            exact List.mem_cons.mpr (Or.inr (p.getVert_mem_support j))
          rcases adj_v₁_mem_support_of_isChordless hC_neg.1 hC_chord ha_supp h₁u with h2 | ht
          · exact hu₂_ne_v₂ h2
          · have hinj := hp_path.getVert_injOn hj_p (Nat.sub_le p.length 1) (ha_eq.trans ht)
            rw [hp_len] at hinj; omega
        let vt := p.getVert (p.length - 1)
        have hvt_ne_u₂ : u₂ ≠ vt := fun h ↦ by
          subst h
          have hbu_pos : s(b, p.getVert (p.length - 1)) ≠ s(a, b) := fun hs ↦
            hu₂_ne_a (sym2_eq_bipartite_same hdisj_AB hbA hu₂B hbA haB
              (hs.trans Sym2.eq_swap)).2
          exact case1_short_cycle_b_fwd hp_path honly_C honly_all hC_neg.1 hneg_ab hb_not
            (show j ≤ p.length - 1 by omega) (by omega) ha_eq hbu hbu_pos
            (by rw [ht_eq, hp_len]; omega) hC_min
        have hu₂_not_supp : u₂ ∉ (SimpleGraph.Walk.cons h₁₂ p).support := fun hu_s ↦ by
          rcases adj_v₁_mem_support_of_isChordless hC_neg.1 hC_chord hu_s h₁u with h2 | ht
          · exact hu₂_ne_v₂ h2
          · exact hvt_ne_u₂ ht
        have hbu_not : s(b, u₂) ≠ s(a, b) := fun hs ↦
          hu₂_ne_a (sym2_eq_bipartite_same hdisj_AB hbA hu₂B hbA haB (hs.trans Sym2.eq_swap)).2
        have h_suf_path : (walkSlice p j p.length hj_p).reverse.IsPath :=
          (walkSlice_isPath hp_path j p.length hj_p).reverse
        let qsuf : Γstar.graph.Walk v₁ (p.getVert j) :=
          (walkSlice p j p.length hj_p).reverse.copy p.getVert_length rfl
        have hqsuf_path : qsuf.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr h_suf_path
        have hqsuf_supp : qsuf.support ⊆ p.support := fun z hz ↦ by
          rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse]
            at hz
          exact walkSlice_support_subset p j p.length hj_p hz
        have hqsuf_edges : qsuf.edges ⊆ p.edges := fun e he ↦ by
          rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          exact walkSlice_edges_subset p j p.length hj_p he
        have hu₂_not_p : u₂ ∉ p.support := fun hm ↦
          hu₂_not_supp (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
        have hb_not_p : b ∉ p.support := fun hm ↦
          hb_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
        let q₂ : Γstar.graph.Walk u₂ (p.getVert j) := .cons h₁u.symm qsuf
        have hq₂_path : q₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff h₁u.symm qsuf).mpr
          ⟨hqsuf_path, fun hm ↦ hu₂_not_p (hqsuf_supp hm)⟩
        let q₃ : Γstar.graph.Walk b (p.getVert j) := .cons hbu q₂
        have hq₃_path : q₃.IsPath := (SimpleGraph.Walk.cons_isPath_iff hbu q₂).mpr
          ⟨hq₂_path, fun hm ↦ by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact (Γstar.graph.ne_of_adj hbu) rfl
            · exact hb_not_p (hqsuf_supp hm)⟩
        have hq₃_pos : ∀ x' y' : V, Γstar.IsNegEdge x' y' → s(x', y') ∉ q₃.edges := by
          intro x' y' hneg hmem
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with h1 | hmem2
          · have hb_neg : Γstar.IsNegEdge b u₂ := by
              rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hneg, hneg.symm]
            exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hb_not hbu_not hb_neg
          · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem2
            rcases hmem2 with h2 | hmem3
            · have hu₂_neg : Γstar.IsNegEdge u₂ v₁ := by
                rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [hneg, hneg.symm]
              have hne_ab : s(u₂, v₁) ≠ s(a, b) := fun hs ↦
                hv₁_ne_b (sym2_eq_bipartite_same hdisj_AB hv₁A hu₂B hbA haB
                  ((Sym2.eq_swap.trans hs).trans Sym2.eq_swap)).1
              exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hu₂_not_supp hne_ab hu₂_neg
            · exact hp_pos x' y' hneg (hqsuf_edges hmem3)
        have hneg_walk : Γstar.IsNegEdge (p.getVert j) b := ha_eq ▸ hneg_ab
        rcases eq_or_lt_of_le (show 2 ≤ j by obtain ⟨k, hk⟩ := hj_even; omega) with rfl | hj4
        · let c₃ : Γstar.graph.Walk (p.getVert 2) (p.getVert 2) := .cons hneg_walk.adj q₃
          have hc₃_sign : c₃.sign Γstar.sign = -1 := by
            rw [SimpleGraph.Walk.sign_cons, ← SignedSimpleGraph.edgeSign_def,
              hneg_walk.edgeSign_eq, walk_sign_eq_one_of_not_isNegEdge q₃ hq₃_pos, mul_one]
          have hv₂_not_q₃ : v₂ ∉ q₃.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons,
              SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (rfl | rfl | hm)
            · exact hv₂_ne_b rfl
            · exact hu₂_ne_v₂ rfl
            · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
                List.mem_reverse] at hm
              exact walkSlice_not_mem_zero hp_path (by omega) hj_p (le_refl p.length)
                (by rw [p.getVert_zero]; exact hm)
          have hv₁₂_not_c₃ : s(v₁, v₂) ∉ c₃.edges := fun hm ↦ by
            have hv₂_in : v₂ ∈ c₃.support :=
              c₃.mem_support_of_mem_edges hm (Sym2.mem_mk_right v₁ v₂)
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv₂_in
            rcases hv₂_in with h2 | h2
            · exact hv₂_ne_a (h2.trans ha_eq)
            · exact hv₂_not_q₃ h2
          let c₃_del := c₃.toDeleteEdge s(v₁, v₂) hv₁₂_not_c₃
          have hunb_del : (Γstar.deleteEdge v₁ v₂).IsUnbalanced :=
            isUnbalanced_of_closedWalk_neg c₃_del
              ((walk_sign_toDeleteEdge Γstar v₁ v₂ c₃ hv₁₂_not_c₃).trans hc₃_sign)
          have hcls_del : (Γstar.deleteEdge v₁ v₂).InExtremalClass r s :=
            ⟨hunb_del, hasBipartiteSizes_deleteEdges hcls.hasBipartiteSizes {s(v₁, v₂)},
              isNegC4Free_deleteEdges hcls.isNegC4Free {s(v₁, v₂)}⟩
          have hlt := Γstar.index_lt_deleteEdge_of_isNegEdge hx_ne hx_eig
            (mul_nonneg (hx_nn v₁) (hx_nn v₂)) (Or.inl hpos_v₁.ne') hneg₁₂
          linarith [hmax _ hcls_del]
        · have hq₃_len : q₃.length + 1 < (SimpleGraph.Walk.cons h₁₂ p).length := by
            change qsuf.length + 1 + 1 + 1 < _
            have hlen_qsuf : qsuf.length = p.length - j := by
              change ((walkSlice p j p.length hj_p).reverse.copy _ _).length = _
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse,
                walkSlice_length p j p.length hj_p (le_refl p.length)]
            rw [hlen_qsuf, ht_eq, hp_len]; omega
          exact contra_shorter_negCycle_append_edge hq₃_path hq₃_len hC_min
            hneg_walk.adj hneg_walk hq₃_pos
      let Γ'' := (Γstar.deleteEdge a b).addPosEdge v₂ b
      have hbip'' : Γ''.HasBipartiteSizes r s :=
        hasBipartiteSizes_deleteEdge_addPosEdge_sym hdisj huniv hX hY hbip hAB a b
          (Or.inr ⟨hv₂B, hbA⟩)
      have hunb'' : Γ''.IsUnbalanced := isUnbalanced_deleteEdge_addPosEdge_of_walk hC_neg hout_ab
      have hne_e : s(v₁, v₂) ≠ s(a, b) := fun hs ↦
        hv₁_ne_b (sym2_eq_bipartite_same hdisj_AB hv₁A hv₂B hbA haB (hs.trans Sym2.eq_swap)).1
      have hc4'' : Γ''.IsNegC4Free := by
        refine isNegC4Free_deleteEdge_addPosEdge_unique hneg₁₂ honly_all hne_e
          fun w z hw₂ hz₁ h₁w h₂z hwz ↦ ?_
        have hbip_del : Γ''.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
          refine ⟨hbip_AB.disjoint, fun p' q' hpq' ↦ ?_⟩
          rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
            SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hpq'
          rcases hpq' with ⟨hG, -⟩ | ⟨hs, -⟩
          · exact hbip_AB.mem_of_adj hG
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inr ⟨hv₂B, hbA⟩, Or.inl ⟨hbA, hv₂B⟩]
        have hwB : w ∈ B := hbip_del.mem_of_mem_adj hv₁A h₁w
        have hzA : z ∈ A := hbip_del.symm.mem_of_mem_adj hv₂B h₂z
        have h₁w_G : Γstar.graph.Adj v₁ w :=
          (adj_of_adj_deleteEdge_addPosEdge_ne h₁w fun hs ↦
            hv₁_ne_b (sym2_eq_bipartite_swap hdisj_AB hv₁A hwB hv₂B hbA hs).1).1
        have hwz_G : Γstar.graph.Adj w z :=
          (adj_of_adj_deleteEdge_addPosEdge_ne hwz fun hs ↦
            hw₂ (sym2_eq_bipartite_same hdisj_AB hzA hwB hbA hv₂B
              (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap))).2).1
        by_cases hzb : z = b
        · subst hzb; exact hno_common_1b w ⟨h₁w_G, hwz_G.symm⟩
        · have h₂z_G : Γstar.graph.Adj v₂ z :=
            (adj_of_adj_deleteEdge_addPosEdge_ne h₂z fun hs ↦
              hzb (sym2_eq_bipartite_same hdisj_AB hzA hv₂B hbA hv₂B
                (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap))).1).1
          exact contra_c4_unique_edge hcls.isNegC4Free hneg₁₂ honly_all hno_c4 hw₂ hz₁
            h₁w_G h₂z_G hwz_G
      exact contra_swapEdge_of_inExtremalClass hmax hx1 hx_eig hneg_ab hxa hxb hpos_v₂
        hv₂_ne_a hv₂_ne_b hnadj_v₂b ⟨hunb'', hbip'', hc4''⟩
    · -- Subcase 1b: j ≥ 1 is odd (a ∈ A, b ∈ B)
      have haA : a ∈ A := by
        rw [← ha_eq]; exact (getVert_mem_bipartite hbip_AB.symm p hv₂B j hj_p).2 hj_odd
      have hbB : b ∈ B := hbip_AB.mem_of_mem_adj haA hneg_ab.adj
      have hnadj_v₁b : ¬ Γstar.graph.Adj v₁ b := by
        intro h₁b
        rcases eq_or_lt_of_le (show 1 ≤ j by obtain ⟨k, hk⟩ := hj_odd; omega) with rfl | hj3
        · have h₂₃ : Γstar.graph.Adj v₂ a := by
            simpa [SimpleGraph.Walk.getVert_zero, ha_eq] using p.adj_getVert_succ (i := 0)
              (by rw [hp_len]; omega)
          exact (hno_c4 h₁₂ h₂₃ hneg_ab.adj h₁b.symm hv₁_ne_a hv₂_ne_b).2.2.1 rfl
        · have hbp_pos : s(b, p.getVert p.length) ≠ s(a, b) := fun hs ↦ by
            rw [p.getVert_length] at hs
            exact hv₁_ne_a (sym2_eq_bipartite_same hdisj_AB hv₁A hbB haA hbB
              (Sym2.eq_swap.trans hs)).1
          exact case1_short_cycle_b_fwd hp_path honly_C honly_all hC_neg.1 hneg_ab hb_not
            hj_p (le_refl p.length) ha_eq (p.getVert_length.symm ▸ h₁b.symm) hbp_pos
            (by rw [ht_eq, hp_len]; omega) hC_min
      let Γ' := (Γstar.deleteEdge a b).addPosEdge v₁ b
      have hbip' : Γ'.HasBipartiteSizes r s :=
        hasBipartiteSizes_deleteEdge_addPosEdge_sym hdisj huniv hX hY hbip hAB a b
          (Or.inl ⟨hv₁A, hbB⟩)
      have hunb' : Γ'.IsUnbalanced := isUnbalanced_deleteEdge_addPosEdge_of_walk hC_neg hout_ab
      have hne_e : s(v₁, v₂) ≠ s(a, b) := fun hs ↦
        hv₂_ne_b (sym2_eq_bipartite_same hdisj_AB hv₁A hv₂B haA hbB hs).2
      have hc4' : Γ'.IsNegC4Free := by
        refine isNegC4Free_deleteEdge_addPosEdge_unique hneg₁₂ honly_all hne_e
          fun w z hw₂ hz₁ h₁w h₂z hwz ↦ ?_
        have hbip_del : Γ'.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
          refine ⟨hbip_AB.disjoint, fun p' q' hpq' ↦ ?_⟩
          rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
            SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hpq'
          rcases hpq' with ⟨hG, -⟩ | ⟨hs, -⟩
          · exact hbip_AB.mem_of_adj hG
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inl ⟨hv₁A, hbB⟩, Or.inr ⟨hbB, hv₁A⟩]
        have hwB : w ∈ B := hbip_del.mem_of_mem_adj hv₁A h₁w
        have hzA : z ∈ A := hbip_del.symm.mem_of_mem_adj hv₂B h₂z
        have h₂z_G : Γstar.graph.Adj v₂ z :=
          (adj_of_adj_deleteEdge_addPosEdge_ne h₂z fun hs ↦
            hz₁ (sym2_eq_bipartite_swap hdisj_AB hv₁A hbB hv₂B hzA hs.symm).1.symm).1
        have hwz_G : Γstar.graph.Adj w z :=
          (adj_of_adj_deleteEdge_addPosEdge_ne hwz fun hs ↦
            hz₁ (sym2_eq_bipartite_swap hdisj_AB hv₁A hbB hwB hzA hs.symm).1.symm).1
        by_cases hwb : w = b
        · subst w
          have hbz_pair := adj_of_adj_deleteEdge_addPosEdge_ne hwz fun hs ↦
            hz₁ (sym2_eq_bipartite_swap hdisj_AB hv₁A hbB hbB hzA hs.symm).1.symm
          have hbz_G : Γstar.graph.Adj b z := hbz_pair.1
          have hbz_ne_ab : s(b, z) ≠ s(a, b) := hbz_pair.2
          have hz_ne_1 : z ≠ p.getVert 1 := fun hz1 ↦ by
            rcases eq_or_lt_of_le (show 1 ≤ j by obtain ⟨k, hk⟩ := hj_odd; omega) with rfl | hj3
            · exact hbz_ne_ab (by rw [hz1, ha_eq, Sym2.eq_swap])
            · exact case1_short_cycle_b_back hp_path honly_C honly_all hC_neg.1 hneg_ab hb_not
                (show 1 ≤ j by omega) hj_p ha_eq (hz1 ▸ hbz_G) (hz1 ▸ hbz_ne_ab)
                (by rw [ht_eq]; omega) hC_min
          have hz_not_supp : z ∉ (SimpleGraph.Walk.cons h₁₂ p).support := fun hzC ↦ by
            rcases adj_v₂_mem_support_of_isChordless hC_neg.1 hC_chord (by rw [hp_len]; omega)
                hzC h₂z_G with h | h
            exacts [hz₁ h, hz_ne_1 h]
          have hz_not_p : z ∉ p.support := fun hm ↦
            hz_not_supp (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
          have hb_not_p : b ∉ p.support := fun hm ↦
            hb_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr hm))
          let q₀ : Γstar.graph.Walk v₂ (p.getVert j) :=
            (walkSlice p 0 j (Nat.zero_le j)).copy p.getVert_zero rfl
          have hq₀_path : q₀.IsPath :=
            (SimpleGraph.Walk.isPath_copy _ _ _).mpr (walkSlice_isPath hp_path 0 j (Nat.zero_le j))
          have hq₀_supp : q₀.support ⊆ p.support := fun u hu ↦ by
            rw [SimpleGraph.Walk.support_copy] at hu
            exact walkSlice_support_subset p 0 j (Nat.zero_le j) hu
          have hq₀_edges : q₀.edges ⊆ p.edges := fun e he ↦ by
            rw [SimpleGraph.Walk.edges_copy] at he
            exact walkSlice_edges_subset p 0 j (Nat.zero_le j) he
          let q₁ : Γstar.graph.Walk z (p.getVert j) := .cons h₂z_G.symm q₀
          have hq₁_path : q₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff h₂z_G.symm q₀).mpr
            ⟨hq₀_path, fun hm ↦ hz_not_p (hq₀_supp hm)⟩
          let q₂ : Γstar.graph.Walk b (p.getVert j) := .cons hbz_G q₁
          have hq₂_path : q₂.IsPath := (SimpleGraph.Walk.cons_isPath_iff hbz_G q₁).mpr
            ⟨hq₁_path, fun hm ↦ by
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
              rcases hm with rfl | hm
              · exact (Γstar.graph.ne_of_adj hbz_G) rfl
              · exact hb_not_p (hq₀_supp hm)⟩
          have hq₂_len : q₂.length + 1 < (SimpleGraph.Walk.cons h₁₂ p).length := by
            change q₀.length + 1 + 1 + 1 < _
            have hq₀_len : q₀.length = j := by
              change ((walkSlice p 0 j (Nat.zero_le j)).copy _ _).length = j
              rw [SimpleGraph.Walk.length_copy, walkSlice_length p 0 j (Nat.zero_le j) hj_p]
              omega
            rw [hq₀_len, ht_eq]; omega
          have hq₂_pos : ∀ x' y' : V, Γstar.IsNegEdge x' y' → s(x', y') ∉ q₂.edges := by
            intro x' y' hneg hmem
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with h1 | hmem2
            · have hb_neg : Γstar.IsNegEdge b z := by
                rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [hneg, hneg.symm]
              exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hb_not hbz_ne_ab hb_neg
            · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem2
              rcases hmem2 with h2 | hmem3
              · have hz_neg : Γstar.IsNegEdge z v₂ := by
                  rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  exacts [hneg, hneg.symm]
                have hz₂_ne_ab : s(z, v₂) ≠ s(a, b) := fun hs ↦
                  hv₂_ne_b (sym2_eq_bipartite_same hdisj_AB hzA hv₂B haA hbB hs).2
                exact contra_unique_negEdge_outside_cycle h₁₂ honly_all hz_not_supp hz₂_ne_ab hz_neg
              · exact hp_pos x' y' hneg (hq₀_edges hmem3)
          have hneg_walk : Γstar.IsNegEdge (p.getVert j) b := ha_eq ▸ hneg_ab
          exact contra_shorter_negCycle_append_edge hq₂_path hq₂_len hC_min
            hneg_walk.adj hneg_walk hq₂_pos
        · have h₁w_G : Γstar.graph.Adj v₁ w :=
            (adj_of_adj_deleteEdge_addPosEdge_ne h₁w fun hs ↦
              hwb (sym2_eq_bipartite_same hdisj_AB hv₁A hwB hv₁A hbB hs).2).1
          exact contra_c4_unique_edge hcls.isNegC4Free hneg₁₂ honly_all hno_c4 hw₂ hz₁
            h₁w_G h₂z_G hwz_G
      exact contra_swapEdge_of_inExtremalClass hmax hx1 hx_eig hneg_ab hxa hxb hpos_v₁
        hv₁_ne_a hv₁_ne_b hnadj_v₁b ⟨hunb', hbip', hc4'⟩

end Case1

section Case2

private lemma ne_of_not_mem_cons_support_left {V : Type*} {G : SimpleGraph V} {v₁ v₂ x : V}
    {h₁₂ : G.Adj v₁ v₂} {p : G.Walk v₂ v₁}
    (hx : x ∉ (SimpleGraph.Walk.cons h₁₂ p).support) : v₁ ≠ x :=
  fun h ↦ hx (h ▸ SimpleGraph.Walk.start_mem_support _)

private lemma ne_of_not_mem_cons_support_right {V : Type*} {G : SimpleGraph V} {v₁ v₂ x : V}
    {h₁₂ : G.Adj v₁ v₂} {p : G.Walk v₂ v₁}
    (hx : x ∉ (SimpleGraph.Walk.cons h₁₂ p).support) : v₂ ≠ x :=
  fun h ↦ hx (by
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons.mpr (Or.inr (h ▸ p.start_mem_support)))

private lemma case2_not_adj_diag {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (hAB : (A = X ∧ B = Y) ∨ (A = Y ∧ B = X))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ a b : V} (hv₁A : v₁ ∈ A) (hv₂B : v₂ ∈ B) (hbA : b ∈ A) (haB : a ∈ B)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    {p : Γstar.graph.Walk v₂ v₁} (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (hneg_ab : Γstar.IsNegEdge a b)
    (honly_all : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hno_c4 : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
      Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
      s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂') ∧
      s(a, b) ≠ s(v₂', v₃) ∧ s(a, b) ≠ s(v₃, v₀))
    (ha_not : a ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hpos_v₂ : 0 < x v₂) (hadj_1a : Γstar.graph.Adj v₁ a) : False := by
  classical
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hbip_AB : Γstar.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hbip, hbip.symm]
  have hdisj_AB : Disjoint A B := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hdisj, hdisj.symm]
  have hv₁_ne_b : v₁ ≠ b := ne_of_not_mem_cons_support_left hb_not
  have hv₂_ne_a : v₂ ≠ a := ne_of_not_mem_cons_support_right ha_not
  have hv₂_ne_b : v₂ ≠ b := ne_of_not_mem_cons_support_right hb_not
  have hnadj_2b : ¬ Γstar.graph.Adj v₂ b := fun h₂b ↦
    (hno_c4 hadj_1a hneg_ab.adj h₂b.symm h₁₂.symm hv₁_ne_b hv₂_ne_a.symm).2.1 rfl
  let Γ' := Γstar.addPosEdge v₂ b
  have hbip' : Γ'.HasBipartiteSizes r s :=
    hasBipartiteSizes_addPosEdge_sym hdisj huniv hX hY hbip hAB (Or.inr ⟨hv₂B, hbA⟩)
  have hunb' : Γ'.IsUnbalanced := isUnbalanced_addPosEdge_of_walk hC_neg
  have hc4' : Γ'.IsNegC4Free := by
    by_contra hnot
    obtain ⟨w₂, w₃, hw₂_ne_v₂, hw₃_ne_b, -, hbw₂, hw₂₃, hw₃₂, hsign_cases⟩ :=
      exists_neg_pos_pos_of_not_isNegC4Free_addPosEdge hcls.isNegC4Free honly_all
        hv₂_ne_b hnadj_2b hnot
    have hw₂_B : w₂ ∈ B := hbip_AB.mem_of_mem_adj hbA hbw₂
    have hw₃_A : w₃ ∈ A := hbip_AB.symm.mem_of_mem_adj hw₂_B hw₂₃
    rcases hsign_cases with ⟨hn1, _, hp3⟩ | ⟨_, hn2, _⟩ | ⟨hp1, _, hn3⟩
    · have hw₂_eq_a : w₂ = a := by
        rcases honly_all b w₂ hn1 with h | h
        · exact absurd (sym2_eq_bipartite_same hdisj_AB hbA hw₂_B hv₁A hv₂B h).1 hv₁_ne_b.symm
        · exact (sym2_eq_bipartite_same hdisj_AB hbA hw₂_B hbA haB
            (h.trans Sym2.eq_swap)).2
      subst w₂
      have hw₃_ne_v₁ : w₃ ≠ v₁ := fun h ↦
        Γstar.not_isPosEdge_and_isNegEdge v₁ v₂ ⟨h ▸ hp3, hneg₁₂⟩
      exact contra_c4_unique_edge hcls.isNegC4Free hneg₁₂ honly_all hno_c4
        hv₂_ne_a.symm hw₃_ne_v₁ hadj_1a hw₃₂.symm hw₂₃
    · rcases honly_all w₂ w₃ hn2 with h | h
      · exact hw₂_ne_v₂ (sym2_eq_bipartite_swap hdisj_AB hv₁A hv₂B hw₂_B hw₃_A h.symm).2.symm
      · exact hw₃_ne_b (sym2_eq_bipartite_same hdisj_AB hbA haB hw₃_A hw₂_B
          (Sym2.eq_swap.trans (h.symm.trans Sym2.eq_swap))).1.symm
    · have hw₃_eq_v₁ : w₃ = v₁ := by
        rcases honly_all w₃ v₂ hn3 with h | h
        · exact (sym2_eq_bipartite_same hdisj_AB hw₃_A hv₂B hv₁A hv₂B h).1
        · exact absurd (sym2_eq_bipartite_same hdisj_AB hw₃_A hv₂B hbA haB
            (h.trans Sym2.eq_swap)).2 hv₂_ne_a
      subst w₃
      have hw₂_ne_a : w₂ ≠ a := fun h ↦
        Γstar.not_isPosEdge_and_isNegEdge b a ⟨h ▸ hp1, hneg_ab.symm⟩
      exact (hno_c4 hadj_1a hneg_ab.adj hbw₂ hw₂₃ hv₁_ne_b hw₂_ne_a.symm).2.1 rfl
  have hlt := Γstar.index_lt_addPosEdge hx_ne hx_eig
    (mul_nonneg (hx_nn v₂) (hx_nn b)) (Or.inl hpos_v₂.ne') hv₂_ne_b hnadj_2b
  linarith [hmax Γ' ⟨hunb', hbip', hc4'⟩]

private lemma case2_no_common_neighbor_pair {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ a b w z : V} {h₁₂ : Γstar.graph.Adj v₁ v₂} (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    {p : Γstar.graph.Walk v₂ v₁} (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂))
    (hneg_ab : Γstar.IsNegEdge a b)
    (honly_all : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (ha_not : a ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hnadj_1a : ¬ Γstar.graph.Adj v₁ a) (hnadj_2b : ¬ Γstar.graph.Adj v₂ b)
    (hpos_v₁ : 0 < x v₁)
    (h₁w : Γstar.graph.Adj v₁ w) (hbw : Γstar.graph.Adj b w)
    (h₂z : Γstar.graph.Adj v₂ z) (haz : Γstar.graph.Adj a z) : False := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hp_pos := not_mem_edges_tail_of_unique_cycle_negEdge hC_neg.1 honly_C
  have hp_no_12 : s(v₁, v₂) ∉ p.edges := ((SimpleGraph.Walk.cons_isCycle_iff p h₁₂).mp hC_neg.1).2
  have hv₂_ne_a : v₂ ≠ a := fun h ↦ ha_not (by
    rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr (h ▸ p.start_mem_support)))
  have hv₂_ne_b : v₂ ≠ b := fun h ↦ hb_not (by
    rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr (h ▸ p.start_mem_support)))
  have hw_ne_v₂ : w ≠ v₂ := fun h ↦ hnadj_2b (h ▸ hbw.symm)
  have hw_ne_a : w ≠ a := fun h ↦ hnadj_1a (h ▸ h₁w)
  have hz_ne_v₁ : z ≠ v₁ := fun h ↦ hnadj_1a (h ▸ haz.symm)
  have hz_ne_b : z ≠ b := fun h ↦ hnadj_2b (h ▸ h₂z)
  let q : Γstar.graph.Walk v₁ v₂ :=
    .cons h₁w (.cons hbw.symm (.cons hneg_ab.adj.symm (.cons haz (.cons h₂z.symm .nil))))
  let c : Γstar.graph.Walk v₂ v₂ := p.append q
  have hs1w_12 : s(v₁, w) ≠ s(v₁, v₂) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hw_ne_v₂ rfl
    · exact Γstar.graph.loopless.irrefl _ h₁w
  have hs_wb_12 : s(w, b) ≠ s(v₁, v₂) := fun hs ↦ hb_not (by
    rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr p.start_mem_support)
    · exact SimpleGraph.Walk.start_mem_support _)
  have hs_ba_12 : s(b, a) ≠ s(v₁, v₂) := fun hs ↦ hb_not (by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact SimpleGraph.Walk.start_mem_support _
    · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr p.start_mem_support))
  have hs_az_12 : s(a, z) ≠ s(v₁, v₂) := fun hs ↦ ha_not (by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact SimpleGraph.Walk.start_mem_support _
    · rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.mpr (Or.inr p.start_mem_support))
  have hs_zv2_12 : s(z, v₂) ≠ s(v₁, v₂) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨rfl, _⟩
    · exact hz_ne_v₁ h1
    · exact Γstar.graph.loopless.irrefl _ h₂z
  have hc_no12 : s(v₁, v₂) ∉ c.edges := by
    simp only [c, q, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (hm | h | h | h | h | h)
    exacts [hp_no_12 hm, hs1w_12 h.symm, hs_wb_12 h.symm, hs_ba_12 h.symm,
      hs_az_12 h.symm, hs_zv2_12 h.symm]
  have hpos_of_ne : ∀ {u v : V} (h : Γstar.graph.Adj u v),
      s(u, v) ≠ s(v₁, v₂) → s(u, v) ≠ s(a, b) → Γstar.edgeSign h = 1 := fun h h1 h2 ↦ by
    rcases Γstar.edgeSign_eq_one_or_neg_one h with s1 | s1
    · exact s1
    · exfalso; rcases honly_all _ _ ⟨h, s1⟩ with hs | hs; exacts [h1 hs, h2 hs]
  have hs1w_ab : s(v₁, w) ≠ s(a, b) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact ha_not (SimpleGraph.Walk.start_mem_support _)
    · exact hw_ne_a h
  have hswb_ab : s(w, b) ≠ s(a, b) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact hw_ne_a h
    · exact Γstar.graph.loopless.irrefl _ hbw
  have hsaz_ab : s(a, z) ≠ s(a, b) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact hz_ne_b h
    · exact Γstar.graph.loopless.irrefl _ haz
  have hsz2_ab : s(z, v₂) ≠ s(a, b) := fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact hv₂_ne_b h
    · exact hv₂_ne_a h
  have hc_sign : c.sign Γstar.sign = -1 := by
    have hp1 : p.sign Γstar.sign = 1 := walk_sign_eq_one_of_not_isNegEdge p hp_pos
    have hq_sign : q.sign Γstar.sign = -1 := by
      simp only [q, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one,
        ← SignedSimpleGraph.edgeSign_def]
      rw [hpos_of_ne h₁w hs1w_12 hs1w_ab, hpos_of_ne hbw.symm hs_wb_12 hswb_ab,
        hneg_ab.symm.edgeSign_eq hneg_ab.adj.symm, hpos_of_ne haz hs_az_12 hsaz_ab,
        hpos_of_ne h₂z.symm hs_zv2_12 hsz2_ab]
      decide
    rw [SimpleGraph.Walk.sign_append, hp1, hq_sign, one_mul]
  let c_del := c.toDeleteEdge s(v₁, v₂) hc_no12
  have hunb_del : (Γstar.deleteEdge v₁ v₂).IsUnbalanced :=
    isUnbalanced_of_closedWalk_neg c_del
      ((walk_sign_toDeleteEdge Γstar v₁ v₂ c hc_no12).trans hc_sign)
  have hcls_del : (Γstar.deleteEdge v₁ v₂).InExtremalClass r s :=
    ⟨hunb_del, hasBipartiteSizes_deleteEdges hcls.hasBipartiteSizes {s(v₁, v₂)},
      isNegC4Free_deleteEdges hcls.isNegC4Free {s(v₁, v₂)}⟩
  have hlt := Γstar.index_lt_deleteEdge_of_isNegEdge hx_ne hx_eig
    (mul_nonneg (hx_nn v₁) (hx_nn v₂)) (Or.inl hpos_v₁.ne') hneg₁₂
  linarith [hmax _ hcls_del]

private lemma case2_swap_of_no_common_neighbor {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y A B : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    (hAB : (A = X ∧ B = Y) ∨ (A = Y ∧ B = X))
    {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1) (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₁ v₂ a b : V} (hv₁A : v₁ ∈ A) (hv₂B : v₂ ∈ B) (hbA : b ∈ A) (haB : a ∈ B)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    {p : Γstar.graph.Walk v₂ v₁} (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (hneg_ab : Γstar.IsNegEdge a b) (hout_ab : s(a, b) ∉ (SimpleGraph.Walk.cons h₁₂ p).edges)
    (honly_all : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hno_c4 : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
      Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
      s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂') ∧
      s(a, b) ≠ s(v₂', v₃) ∧ s(a, b) ≠ s(v₃, v₀))
    (ha_not : a ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hxa : x a = 0) (hxb : x b = 0) (hpos_v₂ : 0 < x v₂)
    (hnadj_2b : ¬ Γstar.graph.Adj v₂ b)
    (hno_common : ∀ w : V, ¬ (Γstar.graph.Adj v₁ w ∧ Γstar.graph.Adj b w)) : False := by
  have hbip_AB : Γstar.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hbip, hbip.symm]
  have hdisj_AB : Disjoint A B := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hdisj, hdisj.symm]
  have hv₁_ne_b : v₁ ≠ b := ne_of_not_mem_cons_support_left hb_not
  have hv₂_ne_a : v₂ ≠ a := ne_of_not_mem_cons_support_right ha_not
  have hv₂_ne_b : v₂ ≠ b := ne_of_not_mem_cons_support_right hb_not
  let Γ'' := (Γstar.deleteEdge a b).addPosEdge v₂ b
  have hbip'' : Γ''.HasBipartiteSizes r s :=
    hasBipartiteSizes_deleteEdge_addPosEdge_sym hdisj huniv hX hY hbip hAB a b
      (Or.inr ⟨hv₂B, hbA⟩)
  have hunb'' : Γ''.IsUnbalanced := isUnbalanced_deleteEdge_addPosEdge_of_walk hC_neg hout_ab
  have hne_e : s(v₁, v₂) ≠ s(a, b) := fun hs ↦
    hv₁_ne_b (sym2_eq_bipartite_same hdisj_AB hv₁A hv₂B hbA haB (hs.trans Sym2.eq_swap)).1
  have hc4'' : Γ''.IsNegC4Free := by
    refine isNegC4Free_deleteEdge_addPosEdge_unique hneg₁₂ honly_all hne_e
      fun w z hw₂ hz₁ h₁w h₂z hwz ↦ ?_
    have hbip_del : Γ''.graph.IsBipartiteWith (A : Set V) (B : Set V) := by
      refine ⟨hbip_AB.disjoint, fun p' q' hpq' ↦ ?_⟩
      rw [SignedSimpleGraph.graph_addPosEdge, SimpleGraph.sup_adj,
        SignedSimpleGraph.graph_deleteEdge, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hpq'
      rcases hpq' with ⟨hG, -⟩ | ⟨hs, -⟩
      · exact hbip_AB.mem_of_adj hG
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr ⟨hv₂B, hbA⟩, Or.inl ⟨hbA, hv₂B⟩]
    have hwB : w ∈ B := hbip_del.mem_of_mem_adj hv₁A h₁w
    have hzA : z ∈ A := hbip_del.symm.mem_of_mem_adj hv₂B h₂z
    have h₁w_G : Γstar.graph.Adj v₁ w :=
      (adj_of_adj_deleteEdge_addPosEdge_ne h₁w fun hs ↦
        hv₁_ne_b (sym2_eq_bipartite_swap hdisj_AB hv₁A hwB hv₂B hbA hs).1).1
    have hwz_G : Γstar.graph.Adj w z :=
      (adj_of_adj_deleteEdge_addPosEdge_ne hwz fun hs ↦
        hw₂ (sym2_eq_bipartite_same hdisj_AB hzA hwB hbA hv₂B
          (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap))).2).1
    by_cases hzb : z = b
    · subst hzb; exact hno_common w ⟨h₁w_G, hwz_G.symm⟩
    · have h₂z_G : Γstar.graph.Adj v₂ z :=
        (adj_of_adj_deleteEdge_addPosEdge_ne h₂z fun hs ↦
          hzb (sym2_eq_bipartite_same hdisj_AB hzA hv₂B hbA hv₂B
            (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap))).1).1
      exact contra_c4_unique_edge hcls.isNegC4Free hneg₁₂ honly_all hno_c4 hw₂ hz₁
        h₁w_G h₂z_G hwz_G
  exact contra_swapEdge_of_inExtremalClass hmax hx1 hx_eig hneg_ab hxa hxb hpos_v₂
    hv₂_ne_a hv₂_ne_b hnadj_2b ⟨hunb'', hbip'', hc4''⟩

private lemma case2_outside {V : Type*} [Fintype V] {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    (hzero_three : ∀ u₁ u₂ u₃ : V, x u₁ = 0 → x u₂ = 0 → x u₃ = 0 → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃)
    {v₁ v₂ a b : V} (hv₁X : v₁ ∈ X) (hv₂Y : v₂ ∈ Y)
    {h₁₂ : Γstar.graph.Adj v₁ v₂} (hneg₁₂ : Γstar.IsNegEdge v₁ v₂)
    {p : Γstar.graph.Walk v₂ v₁} (hC_neg : Γstar.IsNegCycle (.cons h₁₂ p))
    (honly_C : ∀ c d : V, s(c, d) ∈ (SimpleGraph.Walk.cons h₁₂ p).edges →
      Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂))
    (hneg_ab : Γstar.IsNegEdge a b) (hout_ab : s(a, b) ∉ (SimpleGraph.Walk.cons h₁₂ p).edges)
    (honly_all : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(v₁, v₂) ∨ s(c, d) = s(a, b))
    (hno_c4 : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
      Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
      s(a, b) ≠ s(v₀, v₁') ∧ s(a, b) ≠ s(v₁', v₂') ∧
      s(a, b) ≠ s(v₂', v₃) ∧ s(a, b) ≠ s(v₃, v₀))
    (hxa : x a = 0) (hxb : x b = 0)
    (ha_not : a ∉ (SimpleGraph.Walk.cons h₁₂ p).support)
    (hb_not : b ∉ (SimpleGraph.Walk.cons h₁₂ p).support) : False := by
  have hab_ne : a ≠ b := Γstar.graph.ne_of_adj hneg_ab.adj
  have hx_pos_out : ∀ w : V, w ≠ a → w ≠ b → 0 < x w := fun w hwa hwb ↦ by
    refine lt_of_le_of_ne (hx_nn w) fun h0 ↦ ?_
    rcases hzero_three a b w hxa hxb h0.symm with h | h | h
    exacts [hab_ne h, hwa h.symm, hwb h.symm]
  have hv₁_ne_a : v₁ ≠ a := ne_of_not_mem_cons_support_left ha_not
  have hv₁_ne_b : v₁ ≠ b := ne_of_not_mem_cons_support_left hb_not
  have hv₂_ne_a : v₂ ≠ a := ne_of_not_mem_cons_support_right ha_not
  have hv₂_ne_b : v₂ ≠ b := ne_of_not_mem_cons_support_right hb_not
  have hpos_v₁ : 0 < x v₁ := hx_pos_out v₁ hv₁_ne_a hv₁_ne_b
  have hpos_v₂ : 0 < x v₂ := hx_pos_out v₂ hv₂_ne_a hv₂_ne_b
  have oriented : ∀ {c d : V}, c ∈ Y → d ∈ X → Γstar.IsNegEdge c d →
      s(c, d) = s(a, b) → x c = 0 → x d = 0 →
      c ∉ (SimpleGraph.Walk.cons h₁₂ p).support → d ∉ (SimpleGraph.Walk.cons h₁₂ p).support →
      False := by
    intro c d hcY hdX hneg_cd hcd_eq hxc hxd hc_not hd_not
    have honly_cd : ∀ u v : V, Γstar.IsNegEdge u v → s(u, v) = s(v₁, v₂) ∨ s(u, v) = s(c, d) :=
      fun u v h ↦ by simpa only [hcd_eq] using honly_all u v h
    have hno_c4_cd : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
        Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
        s(c, d) ≠ s(v₀, v₁') ∧ s(c, d) ≠ s(v₁', v₂') ∧
        s(c, d) ≠ s(v₂', v₃) ∧ s(c, d) ≠ s(v₃, v₀) := fun a0 a1 a2 a3 h02 h13 ↦ by
      simpa only [hcd_eq] using hno_c4 a0 a1 a2 a3 h02 h13
    have hnadj_1c : ¬ Γstar.graph.Adj v₁ c := fun h₁c ↦
      case2_not_adj_diag hcls hmax hdisj huniv hX hY hbip (Or.inl ⟨rfl, rfl⟩)
        hx_nn hx1 hx_eig hv₁X hv₂Y hdX hcY hneg₁₂ hC_neg hneg_cd honly_cd hno_c4_cd
        hc_not hd_not hpos_v₂ h₁c
    have hC_rev : Γstar.IsNegCycle (.cons h₁₂.symm p.reverse) := isNegCycle_rotate_rev hC_neg
    have hc_not_rev : c ∉ (SimpleGraph.Walk.cons h₁₂.symm p.reverse).support :=
      (mem_support_rotate_rev_iff h₁₂ p c).not.mpr hc_not
    have hd_not_rev : d ∉ (SimpleGraph.Walk.cons h₁₂.symm p.reverse).support :=
      (mem_support_rotate_rev_iff h₁₂ p d).not.mpr hd_not
    have honly_rev : ∀ u v : V, Γstar.IsNegEdge u v → s(u, v) = s(v₂, v₁) ∨ s(u, v) = s(d, c) :=
      fun u v h ↦ by simpa only [Sym2.eq_swap] using honly_cd u v h
    have hno_c4_rev : ∀ {v₀ v₁' v₂' v₃ : V}, Γstar.graph.Adj v₀ v₁' → Γstar.graph.Adj v₁' v₂' →
        Γstar.graph.Adj v₂' v₃ → Γstar.graph.Adj v₃ v₀ → v₀ ≠ v₂' → v₁' ≠ v₃ →
        s(d, c) ≠ s(v₀, v₁') ∧ s(d, c) ≠ s(v₁', v₂') ∧
        s(d, c) ≠ s(v₂', v₃) ∧ s(d, c) ≠ s(v₃, v₀) := fun a0 a1 a2 a3 h02 h13 ↦ by
      simpa only [Sym2.eq_swap] using hno_c4_cd a0 a1 a2 a3 h02 h13
    have hnadj_2d : ¬ Γstar.graph.Adj v₂ d := fun h₂d ↦
      case2_not_adj_diag hcls hmax hdisj huniv hX hY hbip (Or.inr ⟨rfl, rfl⟩)
        hx_nn hx1 hx_eig hv₂Y hv₁X hcY hdX hneg₁₂.symm hC_rev hneg_cd.symm honly_rev hno_c4_rev
        hd_not_rev hc_not_rev hpos_v₁ h₂d
    by_cases hcom1 : ∃ w : V, Γstar.graph.Adj v₁ w ∧ Γstar.graph.Adj d w
    · obtain ⟨w, h₁w, hdw⟩ := hcom1
      by_cases hcom2 : ∃ z : V, Γstar.graph.Adj v₂ z ∧ Γstar.graph.Adj c z
      · obtain ⟨z, h₂z, hcz⟩ := hcom2
        exact case2_no_common_neighbor_pair hcls hmax hx_nn hx1 hx_eig hneg₁₂ hC_neg honly_C
          hneg_cd honly_cd hc_not hd_not hnadj_1c hnadj_2d hpos_v₁ h₁w hdw h₂z hcz
      · have hout_rev : s(d, c) ∉ (SimpleGraph.Walk.cons h₁₂.symm p.reverse).edges := by
          rw [sym2_mem_edges_rotate_iff h₁₂ p, Sym2.eq_swap, hcd_eq]
          exact hout_ab
        exact case2_swap_of_no_common_neighbor hcls hmax hdisj huniv hX hY hbip (Or.inr ⟨rfl, rfl⟩)
          hx1 hx_eig hv₂Y hv₁X hcY hdX hneg₁₂.symm hC_rev hneg_cd.symm hout_rev
          honly_rev hno_c4_rev hd_not_rev hc_not_rev hxd hxc hpos_v₁ hnadj_1c
          fun z h ↦ hcom2 ⟨z, h⟩
    · exact case2_swap_of_no_common_neighbor hcls hmax hdisj huniv hX hY hbip (Or.inl ⟨rfl, rfl⟩)
        hx1 hx_eig hv₁X hv₂Y hdX hcY hneg₁₂ hC_neg hneg_cd (hcd_eq ▸ hout_ab)
        honly_cd hno_c4_cd hc_not hd_not hxc hxd hpos_v₂ hnadj_2d
        fun w h ↦ hcom1 ⟨w, h⟩
  have hb_mem : b ∈ (X : Set V) ∪ (Y : Set V) := huniv ▸ Set.mem_univ b
  rcases hb_mem with hbX | hbY
  · exact oriented (hbip.mem_of_mem_adj hbX hneg_ab.adj.symm) hbX hneg_ab rfl hxa hxb ha_not hb_not
  · exact oriented hbY (hbip.symm.mem_of_mem_adj hbY hneg_ab.adj.symm) hneg_ab.symm
      Sym2.eq_swap hxb hxa hb_not ha_not

end Case2

section Claim38

/-- If `C` is a shortest chordless negative cycle of a maximizer `Γstar` in `InExtremalClass r s`
(`r ≤ s`, `4 ≤ s`) with nonnegative unit eigenvector `x`, then every negative edge of `Γstar` lies
on `C`. -/
theorem not_isNegEdge_outside_shortest_cycle {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {v₀ : V} (hv₀X : v₀ ∈ X) {C : Γstar.graph.Walk v₀ v₀}
    (hC_neg : Γstar.IsNegCycle C) (hC_chord : C.IsChordless)
    (hC_min : ∀ ⦃w : V⦄ (C' : Γstar.graph.Walk w w), Γstar.IsNegCycle C' → C.length ≤ C'.length)
    {a b : V} (hneg : Γstar.IsNegEdge a b) : s(a, b) ∈ C.edges := by
  classical
  by_contra hout
  obtain ⟨u₁, u₂, hu₁₂_C, hneg₁₂, honly_C₀⟩ :=
    unique_negEdge_on_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig
      hv₀X hC_neg hC_chord
  have hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c :=
    fun a b c ha hb hc ↦ eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₀X hC_neg hC_chord ha hb hc
  have honly_all₀ : ∀ c d : V, Γstar.IsNegEdge c d → s(c, d) = s(u₁, u₂) ∨ s(c, d) = s(a, b) :=
    fun c d hcd ↦ by
      by_cases hmem : s(c, d) ∈ C.edges
      · exact Or.inl (honly_C₀ c d hmem hcd)
      · exact Or.inr (at_most_one_negEdge_outside_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
          hx_nn hx1 hx_eig hv₀X hC_neg hC_chord hcd hmem hneg hout)
  have hno_c4 : ∀ {x₀ x₁ x₂ x₃ : V}, Γstar.graph.Adj x₀ x₁ → Γstar.graph.Adj x₁ x₂ →
      Γstar.graph.Adj x₂ x₃ → Γstar.graph.Adj x₃ x₀ → x₀ ≠ x₂ → x₁ ≠ x₃ →
      s(a, b) ≠ s(x₀, x₁) ∧ s(a, b) ≠ s(x₁, x₂) ∧
      s(a, b) ≠ s(x₂, x₃) ∧ s(a, b) ≠ s(x₃, x₀) :=
    fun h₀₁ h₁₂ h₂₃ h₃₀ h02 h13 ↦ not_mem_four_cycle_of_isNegEdge_outside_cycle hrs hs4 hcls hmax
      hdisj huniv hX hY hbip hx_nn hx1 hx_eig hv₀X hC_neg hC_chord hneg hout
      h₀₁ h₁₂ h₂₃ h₃₀ h02 h13
  obtain ⟨hxa, hxb⟩ := zero_of_isNegEdge_outside_cycle hcls hmax hx_nn hx1 hx_eig hC_neg hneg hout
  have orient : ∀ {w₁ w₂ : V}, w₁ ∈ X → w₂ ∈ Y → Γstar.IsNegEdge w₁ w₂ →
      s(w₁, w₂) ∈ C.edges →
      (∀ c d : V, s(c, d) ∈ C.edges → Γstar.IsNegEdge c d → s(c, d) = s(w₁, w₂)) →
      False := by
    intro w₁ w₂ hw₁X hw₂Y hneg_w hw_C honly_w
    obtain ⟨p, hC'_cyc, hC'_len, hC'_perm⟩ := rotate_cycle_to_edge_head hC_neg.1 hneg_w.adj hw_C
    let C' : Γstar.graph.Walk w₁ w₁ := .cons hneg_w.adj p
    have hC'_neg : Γstar.IsNegCycle C' :=
      ⟨hC'_cyc, (walk_sign_of_edges_perm hC'_perm).trans hC_neg.2⟩
    have hC'_min : ∀ ⦃w : V⦄ (C'' : Γstar.graph.Walk w w),
        Γstar.IsNegCycle C'' → C'.length ≤ C''.length := fun w C'' hC'' ↦ by
      rw [hC'_len]; exact hC_min C'' hC''
    have hC'_chord : C'.IsChordless :=
      SignedSimpleGraph.isChordless_of_minimal_isNegCycle hC'_neg fun w C'' hC'' ↦ hC'_min C'' hC''
    have hout' : s(a, b) ∉ C'.edges := fun hm ↦ hout (hC'_perm.mem_iff.mp hm)
    have honly_C' : ∀ c d : V, s(c, d) ∈ C'.edges → Γstar.IsNegEdge c d → s(c, d) = s(w₁, w₂) :=
      fun c d hm hcd ↦ honly_w c d (hC'_perm.mem_iff.mp hm) hcd
    have honly_all' : ∀ c d : V, Γstar.IsNegEdge c d →
        s(c, d) = s(w₁, w₂) ∨ s(c, d) = s(a, b) := fun c d hcd ↦ by
      rcases honly_all₀ c d hcd with h | h
      · exact Or.inl (honly_w c d (h ▸ hu₁₂_C) hcd)
      · exact Or.inr h
    by_cases hmem : a ∈ C'.support ∨ b ∈ C'.support
    · have run_case1 : ∀ {c d : V}, Γstar.IsNegEdge c d → s(c, d) = s(a, b) →
          x c = 0 → x d = 0 → c ∈ C'.support → d ∉ C'.support → False := by
        intro c d hneg_cd hcd_eq hxc hxd hc_supp hd_not
        have hc_p : c ∈ p.support := by
          change c ∈ (SimpleGraph.Walk.cons hneg_w.adj p).support at hc_supp
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_supp
          rcases hc_supp with rfl | hc_p
          · exact p.end_mem_support
          · exact hc_p
        obtain ⟨k, hkc, hk_len⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hc_p
        have honly_cd : ∀ u v : V, Γstar.IsNegEdge u v →
            s(u, v) = s(w₁, w₂) ∨ s(u, v) = s(c, d) := fun u v h ↦ by
          simpa only [hcd_eq] using honly_all' u v h
        have hno_c4_cd : ∀ {x₀ x₁ x₂ x₃ : V}, Γstar.graph.Adj x₀ x₁ → Γstar.graph.Adj x₁ x₂ →
            Γstar.graph.Adj x₂ x₃ → Γstar.graph.Adj x₃ x₀ → x₀ ≠ x₂ → x₁ ≠ x₃ →
            s(c, d) ≠ s(x₀, x₁) ∧ s(c, d) ≠ s(x₁, x₂) ∧
            s(c, d) ≠ s(x₂, x₃) ∧ s(c, d) ≠ s(x₃, x₀) := fun a0 a1 a2 a3 h02 h13 ↦ by
          simpa only [hcd_eq] using hno_c4 a0 a1 a2 a3 h02 h13
        by_cases hk_half : k ≤ p.length / 2
        · exact case1_half hcls hmax hdisj huniv hX hY hbip (Or.inl ⟨rfl, rfl⟩)
            hx_nn hx1 hx_eig hzero_three hw₁X hw₂Y hneg_w hC'_neg hC'_chord hC'_min honly_C'
            hneg_cd (hcd_eq ▸ hout') honly_cd hno_c4_cd hxc hxd hd_not hk_half hkc
        · obtain ⟨⟨m, hm⟩, hC'_ge6⟩ :=
            SignedSimpleGraph.six_le_length_of_bipartite_negC4Free_isNegCycle
              hbip.isBipartite hcls.isNegC4Free hC'_neg
          have ht_eq : C'.length = 2 * m := by omega
          have hp_len : p.length = 2 * m - 1 := by
            change p.length + 1 = 2 * m at ht_eq; omega
          have hC'_rev : Γstar.IsNegCycle (.cons hneg_w.adj.symm p.reverse) :=
            isNegCycle_rotate_rev hC'_neg
          have hC'_rev_chord : (SimpleGraph.Walk.cons hneg_w.adj.symm p.reverse).IsChordless :=
            SignedSimpleGraph.isChordless_of_minimal_isNegCycle hC'_rev fun w C'' hC'' ↦ by
              rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
              exact hC'_min C'' hC''
          have hC'_rev_min : ∀ ⦃w : V⦄ (C'' : Γstar.graph.Walk w w),
              Γstar.IsNegCycle C'' →
              (SimpleGraph.Walk.cons hneg_w.adj.symm p.reverse).length ≤ C''.length :=
            fun w C'' hC'' ↦ by
              rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
              exact hC'_min C'' hC''
          have honly_rev : ∀ u v : V,
              s(u, v) ∈ (SimpleGraph.Walk.cons hneg_w.adj.symm p.reverse).edges →
              Γstar.IsNegEdge u v → s(u, v) = s(w₂, w₁) := fun u v hmu huv ↦ by
            rw [sym2_mem_edges_rotate_iff hneg_w.adj p] at hmu
            exact (honly_C' u v hmu huv).trans Sym2.eq_swap
          have hout_rev : s(c, d) ∉ (SimpleGraph.Walk.cons hneg_w.adj.symm p.reverse).edges :=
            fun hm' ↦ hout' (hcd_eq ▸ (sym2_mem_edges_rotate_iff hneg_w.adj p s(c, d)).mp hm')
          have honly_all_rev : ∀ u v : V, Γstar.IsNegEdge u v →
              s(u, v) = s(w₂, w₁) ∨ s(u, v) = s(c, d) := fun u v h ↦ by
            simpa only [Sym2.eq_swap (a := w₁) (b := w₂)] using honly_cd u v h
          have hd_not_rev : d ∉ (SimpleGraph.Walk.cons hneg_w.adj.symm p.reverse).support :=
            (mem_support_rotate_rev_iff hneg_w.adj p d).not.mpr hd_not
          have hk_rev_half : p.length - k ≤ p.reverse.length / 2 := by
            rw [SimpleGraph.Walk.length_reverse, hp_len]
            rw [hp_len] at hk_half
            omega
          have hk_rev_eq : p.reverse.getVert (p.length - k) = c := by
            rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self hk_len, hkc]
          exact case1_half hcls hmax hdisj huniv hX hY hbip (Or.inr ⟨rfl, rfl⟩)
            hx_nn hx1 hx_eig hzero_three hw₂Y hw₁X hneg_w.symm hC'_rev hC'_rev_chord hC'_rev_min
            honly_rev hneg_cd hout_rev honly_all_rev hno_c4_cd hxc hxd hd_not_rev hk_rev_half
            hk_rev_eq
      rcases hmem with haC | hbC
      · have hb_not : b ∉ C'.support := fun hbC ↦
          hout' (hC'_chord.mem_edges haC hbC hneg.adj)
        exact run_case1 hneg rfl hxa hxb haC hb_not
      · have ha_not : a ∉ C'.support := fun haC ↦
          hout' (Sym2.eq_swap ▸ hC'_chord.mem_edges hbC haC hneg.adj.symm)
        exact run_case1 hneg.symm Sym2.eq_swap hxb hxa hbC ha_not
    · push Not at hmem
      exact case2_outside hcls hmax hdisj huniv hX hY hbip hx_nn hx1 hx_eig hzero_three
        hw₁X hw₂Y hneg_w hC'_neg honly_C' hneg hout' honly_all' hno_c4 hxa hxb hmem.1 hmem.2
  rcases hbip.mem_of_adj hneg₁₂.adj with ⟨hu₁X, hu₂Y⟩ | ⟨hu₁Y, hu₂X⟩
  · exact orient hu₁X hu₂Y hneg₁₂ hu₁₂_C honly_C₀
  · exact orient hu₂X hu₁Y hneg₁₂.symm (Sym2.eq_swap ▸ hu₁₂_C)
      (fun c d hc hcd ↦ (honly_C₀ c d hc hcd).trans Sym2.eq_swap)

/-- Combined characterization of a spectral-radius maximizer `Γstar ∈ InExtremalClass r s`
(`r ≤ s`, `4 ≤ s`) with nonnegative unit eigenvector `x`: at most two zeros of `x`, connected
underlying graph, and a unique negative edge `s(v₁, v₂)` (`v₁ ∈ X`, `v₂ ∈ Y`) lying on a
shortest chordless negative cycle `cons h₁₂ p`. -/
theorem maximizer_unique_negEdge_on_shortest_cycle {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x) :
    (∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c) ∧
    Γstar.graph.Connected ∧
    ∃ (v₁ v₂ : V), v₁ ∈ X ∧ v₂ ∈ Y ∧
      ∃ (h₁₂ : Γstar.graph.Adj v₁ v₂) (p : Γstar.graph.Walk v₂ v₁),
        Γstar.IsNegCycle (.cons h₁₂ p) ∧
        (SimpleGraph.Walk.cons h₁₂ p).IsChordless ∧
        (∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) := by
  classical
  obtain ⟨v₀, hv₀X, C, hC_neg, hC_chord, hC_min⟩ :=
    SignedSimpleGraph.exists_shortest_negCycle_isChordless_mem_left hbip hcls.isUnbalanced
  have hzero_three : ∀ a b c : V, x a = 0 → x b = 0 → x c = 0 → a = b ∨ a = c ∨ b = c :=
    fun a b c ha hb hc ↦ eq_or_eq_of_three_zero hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₀X hC_neg hC_chord ha hb hc
  have hconn := connected_of_maximizer hrs hs4 hcls hmax hdisj huniv hX hY hbip
    hx_nn hx1 hx_eig hv₀X hC_neg hC_chord
  obtain ⟨u₁, u₂, hu₁₂_C, hneg₁₂, honly_C⟩ :=
    unique_negEdge_on_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₀X hC_neg hC_chord
  have hglobal : ∀ a b : V, Γstar.IsNegEdge a b → s(a, b) = s(u₁, u₂) := fun a b hab ↦
    honly_C a b (not_isNegEdge_outside_shortest_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig hv₀X hC_neg hC_chord (fun w C' hC' ↦ hC_min w C' hC') hab) hab
  have build_rot : ∀ {w₁ w₂ : V}, w₁ ∈ X → w₂ ∈ Y → Γstar.IsNegEdge w₁ w₂ →
      s(w₁, w₂) ∈ C.edges →
      (∀ a b : V, Γstar.IsNegEdge a b → s(a, b) = s(w₁, w₂)) →
      ∃ (v₁ v₂ : V), v₁ ∈ X ∧ v₂ ∈ Y ∧
        ∃ (h₁₂ : Γstar.graph.Adj v₁ v₂) (p : Γstar.graph.Walk v₂ v₁),
          Γstar.IsNegCycle (.cons h₁₂ p) ∧
          (SimpleGraph.Walk.cons h₁₂ p).IsChordless ∧
          (∀ a b : V, Γstar.IsNegEdge a b ↔ s(a, b) = s(v₁, v₂)) := by
    intro w₁ w₂ hw₁X hw₂Y hneg_w hw_C hglob_w
    obtain ⟨p, hC'_cyc, hC'_len, hC'_perm⟩ := rotate_cycle_to_edge_head hC_neg.1 hneg_w.adj hw_C
    let C' : Γstar.graph.Walk w₁ w₁ := .cons hneg_w.adj p
    have hC'_neg : Γstar.IsNegCycle C' :=
      ⟨hC'_cyc, (walk_sign_of_edges_perm hC'_perm).trans hC_neg.2⟩
    have hC'_chord : C'.IsChordless :=
      SignedSimpleGraph.isChordless_of_minimal_isNegCycle hC'_neg fun w C'' hC'' ↦ by
        rw [hC'_len]; exact hC_min w C'' hC''
    refine ⟨w₁, w₂, hw₁X, hw₂Y, hneg_w.adj, p, hC'_neg, hC'_chord, fun a b ↦ ⟨hglob_w a b, ?_⟩⟩
    intro hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hneg_w, hneg_w.symm]
  refine ⟨hzero_three, hconn, ?_⟩
  rcases hbip.mem_of_adj hneg₁₂.adj with ⟨hu₁X, hu₂Y⟩ | ⟨hu₁Y, hu₂X⟩
  · exact build_rot hu₁X hu₂Y hneg₁₂ hu₁₂_C hglobal
  · exact build_rot hu₂X hu₁Y hneg₁₂.symm (Sym2.eq_swap ▸ hu₁₂_C)
      fun a b hab ↦ (hglobal a b hab).trans Sym2.eq_swap

/-- In a spectral-radius maximizer `Γstar` in `InExtremalClass r s` (`r ≤ s`, `4 ≤ s`) with
nonnegative unit eigenvector `x`, every negative edge of `Γstar` belongs to every negative cycle
`C`. -/
theorem not_isNegEdge_outside_cycle {V : Type*} [Fintype V]
    {Γstar : SignedSimpleGraph V} {r s : ℕ}
    (hrs : r ≤ s) (hs4 : 4 ≤ s)
    (hcls : Γstar.InExtremalClass r s)
    (hmax : ∀ Γ' : SignedSimpleGraph V, Γ'.InExtremalClass r s → Γ'.index ≤ Γstar.index)
    {X Y : Finset V} (hdisj : Disjoint X Y)
    (huniv : (X : Set V) ∪ (Y : Set V) = Set.univ)
    (hX : X.card = r) (hY : Y.card = s)
    (hbip : Γstar.graph.IsBipartiteWith (X : Set V) (Y : Set V))
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : Γstar.adjMatrix *ᵥ x = Γstar.index • x)
    {w : V} {C : Γstar.graph.Walk w w} (hC_neg : Γstar.IsNegCycle C)
    {a b : V} (hneg : Γstar.IsNegEdge a b) : s(a, b) ∈ C.edges := by
  obtain ⟨-, -, v₁, v₂, -, -, -, -, -, -, hneg_iff⟩ :=
    maximizer_unique_negEdge_on_shortest_cycle hrs hs4 hcls hmax hdisj huniv hX hY hbip
      hx_nn hx1 hx_eig
  obtain ⟨c, d, hcd_C, hneg_cd⟩ := exists_negEdge_mem_edges_of_isNegCycle hC_neg
  have heq : s(a, b) = s(c, d) := ((hneg_iff a b).mp hneg).trans ((hneg_iff c d).mp hneg_cd).symm
  rwa [heq]

end Claim38

end Papers.arxiv_2604_14673
