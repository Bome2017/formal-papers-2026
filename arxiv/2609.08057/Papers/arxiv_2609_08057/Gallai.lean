module

public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Papers.arxiv_2609_08057.Chains

/-!
# Gallai's Theorem on Transitive Orientations of Prime Graphs via Chains

Formalization of Section 3 (`sec:the_proof`), Theorem 1.1 (`thm:gallai`), and the prime-graph
classification remark of Section 1 of Robert Brignall, Sean Mandrick, and Vincent Vatter,
*Chains and unique transitive orientations of prime graphs* (`arXiv:2609.08057`, 2026).

## Main declarations

- `Papers.arxiv_2609_08057.exists_isGreatest_adjIndex_of_isChain`
- `Papers.arxiv_2609_08057.sameEdgeClass_lastAdj_getLast_of_isChain`
  (`lemma:p1p2_pspm_same_edge_class`)
- `Papers.arxiv_2609_08057.sameEdgeClass_triangle_of_isChain` (`lemma:final`)
- `Papers.arxiv_2609_08057.not_isPrimeGraph_of_not_connected_of_three_distinct`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.connected_of_three_distinct`
- `Papers.arxiv_2609_08057.IsPrimeGraph.sameEdgeClass_of_adj_adj`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.sameEdgeClass`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.isTransitiveOrientationOf_eq_or_eq_reverse`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.transitiveOrientation_eq_or_eq_reverse`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.card_transitiveOrientation_le_two`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.fintype_card_transitiveOrientation_le_two` (`thm:gallai`)
- `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff`,
  `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff_fintype_card`,
  `Papers.arxiv_2609_08057.card_transitiveOrientation_bot`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot`
- Concrete prime-graph witnesses on `K₁`, `\overline{K}_2`, `K₂`, `P₄`, and `C₅`.

## Source correspondence

Corresponds to `Gallai-chains.tex` (`sec:intro`, `sec:the_proof`):
- `lemma:p1p2_pspm_same_edge_class`:
  `Papers.arxiv_2609_08057.exists_isGreatest_adjIndex_of_isChain`,
  `Papers.arxiv_2609_08057.sameEdgeClass_lastAdj_getLast_of_isChain`.
- `lemma:final`: `Papers.arxiv_2609_08057.sameEdgeClass_triangle_of_isChain`.
- `thm:gallai`: `Papers.arxiv_2609_08057.IsPrimeGraph.sameEdgeClass`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.isTransitiveOrientationOf_eq_or_eq_reverse`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.transitiveOrientation_eq_or_eq_reverse`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.card_transitiveOrientation_le_two`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.fintype_card_transitiveOrientation_le_two`.
- Section 1 (`sec:intro`) edgeless and non-edgeless classification:
  `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff`,
  `Papers.arxiv_2609_08057.edgeless_isPrimeGraph_iff_fintype_card`,
  `Papers.arxiv_2609_08057.card_transitiveOrientation_bot`,
  `Papers.arxiv_2609_08057.IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot`.
-/

@[expose] public section

namespace Papers.arxiv_2609_08057

open SimpleGraph

/-! ### 1. Section 3 Propagation Lemmas (`lemma:p1p2_pspm_same_edge_class`, `lemma:final`) -/

section ChainEdgeClasses

variable {V : Type*}

/-- For any chain `p` whose first two vertices are adjacent, there exists a greatest index
`s` with `s + 1 < p.length` such that `G.Adj p[s] p[s + 1]`. -/
theorem exists_isGreatest_adjIndex_of_isChain {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    (hadj01 : G.Adj (p[0]'(by have := hp.two_le_length; omega))
      (p[1]'(by have := hp.two_le_length; omega))) :
    ∃ s : ℕ, IsGreatest {i : ℕ | ∃ hi : i + 1 < p.length,
      G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)} s := by
  classical
  have hlen := hp.two_le_length
  let S : Finset ℕ := (Finset.range p.length).filter fun i ↦
    ∃ hi : i + 1 < p.length, G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨hlen, hadj01⟩⟩
  refine ⟨S.max' ⟨0, h0S⟩, ?_, ?_⟩
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    exact hmem.2
  · intro i hi
    refine Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi⟩)
    obtain ⟨hlt, _⟩ := hi
    omega

private lemma isGreatest_adjIndex_unique {p : List V} {G : SimpleGraph V} {s₁ s₂ : ℕ}
    (h₁ : IsGreatest {i : ℕ | ∃ hi : i + 1 < p.length,
      G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)} s₁)
    (h₂ : IsGreatest {i : ℕ | ∃ hi : i + 1 < p.length,
      G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)} s₂) : s₁ = s₂ :=
  le_antisymm (h₂.2 h₁.1) (h₁.2 h₂.1)

/-- Let `p` be a chain with `p[0] ~ p[1]`, and let `s` be the greatest index `i` with
`i + 1 < p.length` and `p[i] ~ p[i + 1]`. Then `p[s] ~ p[p.length - 1]` and this edge lies in the
same edge class as `p[0] ~ p[1]`. -/
theorem sameEdgeClass_lastAdj_getLast_of_isChain {G : SimpleGraph V} {p : List V}
    (hp : IsChain G p)
    (hadj01 : G.Adj (p[0]'(by have := hp.two_le_length; omega))
      (p[1]'(by have := hp.two_le_length; omega)))
    {s : ℕ}
    (hs : IsGreatest {i : ℕ | ∃ hi : i + 1 < p.length,
      G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi)} s) :
    ∃ hsm : G.Adj (p[s]'(Nat.lt_of_succ_lt hs.1.choose))
      (p[p.length - 1]'(by have := hp.two_le_length; omega)),
      G.SameEdgeClass
        ⟨s(p[s]'(Nat.lt_of_succ_lt hs.1.choose),
          p[p.length - 1]'(by have := hp.two_le_length; omega)), hsm⟩
        ⟨s(p[0]'(by have := hp.two_le_length; omega),
          p[1]'(by have := hp.two_le_length; omega)), hadj01⟩ := by
  induction p using List.reverseRecOn generalizing s with
  | nil =>
    have := hp.two_le_length
    simp at this
  | append_singleton q x ih =>
    have hlen_p := hp.two_le_length
    have hlen_app : (q ++ [x]).length = q.length + 1 := by simp
    by_cases hq_le : q.length ≤ 1
    · have hq_eq : q.length = 1 := by omega
      have hs_eq : s = 0 := by
        obtain ⟨hs_lt, _⟩ := hs.1
        omega
      have h0 : (q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose) =
          (q ++ [x])[0]'(by omega) := by
        congr 1
      have h1 : (q ++ [x])[(q ++ [x]).length - 1]'(by omega) =
          (q ++ [x])[1]'(by omega) := by
        congr 1; omega
      have hadj' : G.Adj ((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose))
          ((q ++ [x])[(q ++ [x]).length - 1]'(by omega)) := by
        rw [h0, h1]; exact hadj01
      refine ⟨hadj', ?_⟩
      have heq_edge :
          (⟨s((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose),
              (q ++ [x])[(q ++ [x]).length - 1]'(by omega)), hadj'⟩ : G.edgeSet) =
            ⟨s((q ++ [x])[0]'(by omega), (q ++ [x])[1]'(by omega)), hadj01⟩ := by
        apply Subtype.ext; dsimp only; rw [h0, h1]
      exact heq_edge ▸ sameEdgeClass_refl G _
    · have hq_ge2 : 2 ≤ q.length := by omega
      have htake_q : (q ++ [x]).take q.length = q := by simp
      have hq : IsChain G q := htake_q ▸ hp.take hq_ge2 (by simp)
      have hq0 : (q ++ [x])[0]'(by omega) = q[0]'(by omega) :=
        List.getElem_append_left (by omega)
      have hq1 : (q ++ [x])[1]'(by omega) = q[1]'(by omega) :=
        List.getElem_append_left (by omega)
      have hq_adj01 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) := by
        rw [← hq0, ← hq1]; exact hadj01
      obtain ⟨sq, hsq⟩ := exists_isGreatest_adjIndex_of_isChain hq hq_adj01
      obtain ⟨hq_adj_sm, hq_same⟩ := ih hq hq_adj01 hsq
      have hidx_last : q.length < (q ++ [x]).length := by omega
      have hqlast : (q ++ [x])[q.length]'hidx_last = x := by simp
      have hlast_p : (q ++ [x])[(q ++ [x]).length - 1]'(by omega) = x := by
        have hlen_sub : (q ++ [x]).length - 1 = q.length := by omega
        have heq : (q ++ [x])[(q ++ [x]).length - 1]'(by omega) =
            (q ++ [x])[q.length]'hidx_last := by congr 1
        exact heq.trans hqlast
      have hprev_eq : (q ++ [x])[q.length - 1]'(by omega) = q[q.length - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have hsq_lt : sq + 1 < q.length := hsq.1.choose
      have hsq_eq : (q ++ [x])[sq]'(by omega) = q[sq]'(by omega) :=
        List.getElem_append_left (by omega)
      have heq_p01 : (⟨s(q[0]'(by omega), q[1]'(by omega)), hq_adj01⟩ : G.edgeSet) =
          ⟨s((q ++ [x])[0]'(by omega), (q ++ [x])[1]'(by omega)), hadj01⟩ := by
        apply Subtype.ext; dsimp only; rw [hq0, hq1]
      have hq_same' : G.SameEdgeClass
          ⟨s(q[sq]'(by omega), q[q.length - 1]'(by omega)), hq_adj_sm⟩
          ⟨s((q ++ [x])[0]'(by omega), (q ++ [x])[1]'(by omega)), hadj01⟩ :=
        heq_p01 ▸ hq_same
      rcases hp.pendant_or_coPendant (by omega) hidx_last with
        ⟨_, _, hadj_x, hnone_x⟩ | ⟨_, _, hnadj_x, hall_x⟩
      · have hs_is_prev : s = q.length - 1 := by
          have hidx_succ : q.length - 1 + 1 < (q ++ [x]).length := by omega
          have heq_r : (q ++ [x])[q.length - 1 + 1]'hidx_succ =
              (q ++ [x])[q.length]'hidx_last := by congr 1; omega
          have hadj_last : G.Adj ((q ++ [x])[q.length - 1]'(by omega))
              ((q ++ [x])[q.length - 1 + 1]'hidx_succ) := by
            rw [heq_r]; exact hadj_x.symm
          have hslt := hs.1.choose
          exact le_antisymm (by omega) (hs.2 ⟨hidx_succ, hadj_last⟩)
        have hadj_x' : G.Adj (q[q.length - 1]'(by omega)) x := by
          have h' := hadj_x.symm
          rw [hprev_eq, hqlast] at h'
          exact h'
        have hn_sq_x : ¬ G.Adj (q[sq]'(by omega)) x := fun h ↦ by
          apply hnone_x sq (by omega)
          rw [hqlast, hsq_eq]
          exact h.symm
        have hforc : G.ForcingAdj
            ⟨s(q[sq]'(by omega), q[q.length - 1]'(by omega)), hq_adj_sm⟩
            ⟨s(q[q.length - 1]'(by omega), x), hadj_x'⟩ :=
          forcingAdj_of_p3 hq_adj_sm hadj_x' hn_sq_x
        have hsame_x : G.SameEdgeClass
            ⟨s(q[q.length - 1]'(by omega), x), hadj_x'⟩
            ⟨s((q ++ [x])[0]'(by omega), (q ++ [x])[1]'(by omega)), hadj01⟩ :=
          sameEdgeClass_trans (sameEdgeClass_symm hforc.sameEdgeClass) hq_same'
        have hps : (q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose) =
            q[q.length - 1]'(by omega) := by
          rw [← hprev_eq]; congr 1
        have hres_adj : G.Adj ((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose))
            ((q ++ [x])[(q ++ [x]).length - 1]'(by omega)) := by
          rw [hps, hlast_p]; exact hadj_x'
        refine ⟨hres_adj, ?_⟩
        have heq_edge :
            (⟨s((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose),
                (q ++ [x])[(q ++ [x]).length - 1]'(by omega)), hres_adj⟩ : G.edgeSet) =
              ⟨s(q[q.length - 1]'(by omega), x), hadj_x'⟩ := by
          apply Subtype.ext; dsimp only; rw [hps, hlast_p]
        exact heq_edge ▸ hsame_x
      · have hn_last : ¬ G.Adj (q[q.length - 1]'(by omega)) x := fun h ↦ by
          apply hnadj_x
          rw [hqlast, hprev_eq]
          exact h.symm
        have hsq_p_greatest : IsGreatest {i : ℕ | ∃ hi : i + 1 < (q ++ [x]).length,
            G.Adj ((q ++ [x])[i]'(Nat.lt_of_succ_lt hi)) ((q ++ [x])[i + 1]'hi)} sq := by
          refine ⟨⟨by omega, ?_⟩, fun j hj ↦ ?_⟩
          · rw [hsq_eq, List.getElem_append_left (by omega : sq + 1 < q.length)]
            exact hsq.1.choose_spec
          · obtain ⟨hj_lt, hadj_j⟩ := hj
            rcases Nat.lt_or_eq_of_le (by omega : j + 1 ≤ q.length) with hjq | hj_last
            · apply hsq.2
              refine ⟨hjq, ?_⟩
              rw [← List.getElem_append_left (by omega : j < q.length),
                ← List.getElem_append_left hjq]
              exact hadj_j
            · exfalso
              have hj_eq : j = q.length - 1 := by omega
              have hjp1 : j + 1 = q.length := by omega
              have heq_l : (q ++ [x])[j]'(Nat.lt_of_succ_lt hj_lt) =
                  q[q.length - 1]'(by omega) := by
                rw [← hprev_eq]; congr 1
              have heq_r : (q ++ [x])[j + 1]'hj_lt =
                  (q ++ [x])[q.length]'hidx_last := by congr 1
              rw [heq_l, heq_r, hqlast] at hadj_j
              exact hn_last hadj_j
        have hs_eq : s = sq := isGreatest_adjIndex_unique hs hsq_p_greatest
        have hadj_sq_x : G.Adj (q[sq]'(by omega)) x := by
          have h' := hall_x sq (by omega)
          rw [hqlast, hsq_eq] at h'
          exact h'.symm
        have hforc : G.ForcingAdj
            ⟨s(q[q.length - 1]'(by omega), q[sq]'(by omega)), hq_adj_sm.symm⟩
            ⟨s(q[sq]'(by omega), x), hadj_sq_x⟩ :=
          forcingAdj_of_p3 hq_adj_sm.symm hadj_sq_x hn_last
        have heq_swap :
            (⟨s(q[sq]'(by omega), q[q.length - 1]'(by omega)), hq_adj_sm⟩ : G.edgeSet) =
              ⟨s(q[q.length - 1]'(by omega), q[sq]'(by omega)), hq_adj_sm.symm⟩ :=
          Subtype.ext Sym2.eq_swap
        have hsame_x : G.SameEdgeClass
            ⟨s(q[sq]'(by omega), x), hadj_sq_x⟩
            ⟨s((q ++ [x])[0]'(by omega), (q ++ [x])[1]'(by omega)), hadj01⟩ :=
          sameEdgeClass_trans (sameEdgeClass_symm (heq_swap ▸ hforc).sameEdgeClass) hq_same'
        have hps : (q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose) = q[sq]'(by omega) := by
          rw [← hsq_eq]; congr 1
        have hres_adj : G.Adj ((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose))
            ((q ++ [x])[(q ++ [x]).length - 1]'(by omega)) := by
          rw [hps, hlast_p]; exact hadj_sq_x
        refine ⟨hres_adj, ?_⟩
        have heq_edge :
            (⟨s((q ++ [x])[s]'(Nat.lt_of_succ_lt hs.1.choose),
                (q ++ [x])[(q ++ [x]).length - 1]'(by omega)), hres_adj⟩ : G.edgeSet) =
              ⟨s(q[sq]'(by omega), x), hadj_sq_x⟩ := by
          apply Subtype.ext; dsimp only; rw [hps, hlast_p]
        exact heq_edge ▸ hsame_x

/-- Let `p` be a chain such that `p[0]`, `p[1]`, and `p[p.length - 1]` induce a triangle `K₃`.
Then at least one of the edges `p[0] p[p.length - 1]` or `p[1] p[p.length - 1]` lies in the same
edge class as `p[0] p[1]`. -/
theorem sameEdgeClass_triangle_of_isChain {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    (h12 : G.Adj (p[0]'(by have := hp.two_le_length; omega))
      (p[1]'(by have := hp.two_le_length; omega)))
    (h1m : G.Adj (p[0]'(by have := hp.two_le_length; omega))
      (p[p.length - 1]'(by have := hp.two_le_length; omega)))
    (h2m : G.Adj (p[1]'(by have := hp.two_le_length; omega))
      (p[p.length - 1]'(by have := hp.two_le_length; omega))) :
    G.SameEdgeClass
        ⟨s(p[0]'(by have := hp.two_le_length; omega),
          p[p.length - 1]'(by have := hp.two_le_length; omega)), h1m⟩
        ⟨s(p[0]'(by have := hp.two_le_length; omega),
          p[1]'(by have := hp.two_le_length; omega)), h12⟩ ∨
      G.SameEdgeClass
        ⟨s(p[1]'(by have := hp.two_le_length; omega),
          p[p.length - 1]'(by have := hp.two_le_length; omega)), h2m⟩
        ⟨s(p[0]'(by have := hp.two_le_length; omega),
          p[1]'(by have := hp.two_le_length; omega)), h12⟩ := by
  classical
  have hlen := hp.two_le_length
  have hlen4 : 4 ≤ p.length := by
    by_contra hlt
    have hlt' : p.length = 2 ∨ p.length = 3 := by omega
    rcases hlt' with h2 | h3
    · have heq : p[p.length - 1]'(by omega) = p[1]'(by omega) := by congr 1; omega
      rw [heq] at h2m
      exact G.loopless.irrefl _ h2m
    · have h2_eq : p[2]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rcases hp.pendant_or_coPendant (by omega) (by omega : 2 < p.length) with
        ⟨_, _, _, hnone⟩ | ⟨_, _, hnadj, _⟩
      · exact hnone 0 (by omega) (h2_eq ▸ h1m.symm)
      · have h1_eq : p[2 - 1]'(by omega) = p[1]'(by omega) := rfl
        exact hnadj (h2_eq ▸ h1_eq ▸ h2m.symm)
  have hco_last : IsCoPendantAt G p (p.length - 1) := by
    rcases hp.pendant_or_coPendant (by omega) (by omega : p.length - 1 < p.length) with
      ⟨_, _, _, hnone⟩ | hco
    · exact absurd h1m.symm (hnone 0 (by omega))
    · exact hco
  obtain ⟨_, _, hn_prev_last, hall_last⟩ := hco_last
  obtain ⟨s, hs⟩ := exists_isGreatest_adjIndex_of_isChain hp h12
  obtain ⟨hsm, hsame_s⟩ := sameEdgeClass_lastAdj_getLast_of_isChain hp h12 hs
  have hs_le : s + 1 < p.length - 1 := by
    have hslt := hs.1.choose
    rcases Nat.lt_or_eq_of_le (by omega : s + 1 ≤ p.length - 1) with hlt | heq
    · exact hlt
    · exfalso
      have hadj_last := hs.1.choose_spec
      have heq1 : p[s]'(Nat.lt_of_succ_lt hslt) = p[p.length - 1 - 1]'(by omega) := by
        congr 1; omega
      have heq2 : p[s + 1]'hslt = p[p.length - 1]'(by omega) := by congr 1
      rw [heq1, heq2] at hadj_last
      exact hn_prev_last hadj_last.symm
  let P : ℕ → Prop := fun j ↦
    ∃ hj : j + 1 < p.length - 1, ∃ hadj : G.Adj (p[j]'(by omega))
      (p[p.length - 1]'(by omega)),
      G.SameEdgeClass
        ⟨s(p[j]'(by omega), p[p.length - 1]'(by omega)), hadj⟩
        ⟨s(p[0]'(by omega), p[1]'(by omega)), h12⟩
  have hexP : ∃ j, P j := ⟨s, hs_le, hsm, hsame_s⟩
  have hj_spec := Nat.find_spec hexP
  set j := Nat.find hexP
  obtain ⟨hj_lt, hj_adj, hj_same⟩ := hj_spec
  have hj_lt' : j + 1 < p.length - 1 := hj_lt
  have hj_lt2 : j < 2 := by
    by_contra hj2
    have hj_ge2 : 2 ≤ j := by omega
    have hex_nonadj : ∃ i : ℕ, ∃ hi : i < j,
        ¬ G.Adj (p[i]'(by omega)) (p[j]'(by omega)) := by
      rcases hp.pendant_or_coPendant (by omega) (by omega : j < p.length) with
        ⟨_, _, _, hnone⟩ | ⟨_, _, hnadj, _⟩
      · exact ⟨0, by omega, fun h ↦ hnone 0 (by omega) h.symm⟩
      · exact ⟨j - 1, by omega, fun h ↦ hnadj h.symm⟩
    obtain ⟨i, hij, hnij⟩ := hex_nonadj
    have hi_adj : G.Adj (p[i]'(by omega)) (p[p.length - 1]'(by omega)) :=
      (hall_last i (by omega)).symm
    have hforc : G.ForcingAdj
        ⟨s(p[i]'(by omega), p[p.length - 1]'(by omega)), hi_adj⟩
        ⟨s(p[p.length - 1]'(by omega), p[j]'(by omega)), hj_adj.symm⟩ :=
      forcingAdj_of_p3 hi_adj hj_adj.symm hnij
    have hswap :
        (⟨s(p[p.length - 1]'(by omega), p[j]'(by omega)), hj_adj.symm⟩ : G.edgeSet) =
          ⟨s(p[j]'(by omega), p[p.length - 1]'(by omega)), hj_adj⟩ :=
      Subtype.ext Sym2.eq_swap
    have hi_same : G.SameEdgeClass
        ⟨s(p[i]'(by omega), p[p.length - 1]'(by omega)), hi_adj⟩
        ⟨s(p[0]'(by omega), p[1]'(by omega)), h12⟩ :=
      sameEdgeClass_trans (hswap ▸ hforc.sameEdgeClass) hj_same
    exact Nat.find_min hexP hij ⟨by omega, hi_adj, hi_same⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_lt2) with hj0 | hj1
  · have hj_eq : j = 0 := by omega
    have h0_eq : p[j]'(by omega) = p[0]'(by omega) := by congr 1
    have hedg0 :
        (⟨s(p[j]'(by omega), p[p.length - 1]'(by omega)), hj_adj⟩ : G.edgeSet) =
          ⟨s(p[0]'(by omega), p[p.length - 1]'(by omega)), h1m⟩ := by
      apply Subtype.ext; dsimp only; rw [h0_eq]
    exact Or.inl (hedg0 ▸ hj_same)
  · have h1_eq : p[j]'(by omega) = p[1]'(by omega) := by congr 1
    have hedg1 :
        (⟨s(p[j]'(by omega), p[p.length - 1]'(by omega)), hj_adj⟩ : G.edgeSet) =
          ⟨s(p[1]'(by omega), p[p.length - 1]'(by omega)), h2m⟩ := by
      apply Subtype.ext; dsimp only; rw [h1_eq]
    exact Or.inr (hedg1 ▸ hj_same)

end ChainEdgeClasses

/-! ### 2. Gallai's Theorem (`thm:gallai`) and Prime-Graph Classification -/

section GallaiTheorem

variable {V : Type*}

/-- Every disconnected nonempty graph on at least three vertices has a proper nontrivial module,
hence is not prime. -/
theorem not_isPrimeGraph_of_not_connected_of_three_distinct [Nonempty V] {G : SimpleGraph V}
    (hnconn : ¬ G.Connected) (h3 : ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w) :
    ¬ G.IsPrimeGraph := by
  intro hprime
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let C : Set V := (G.connectedComponentMk u₀).supp
  have hu₀_mem : u₀ ∈ C := ((G.connectedComponentMk u₀).mem_supp_iff u₀).mpr rfl
  have hC_mod : G.IsModule C := (G.connectedComponentMk u₀).isModule_supp
  have hC_ne_univ : C ≠ Set.univ := by
    intro huniv
    apply hnconn
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ C := huniv ▸ Set.mem_univ x
    have hy : y ∈ C := huniv ▸ Set.mem_univ y
    exact (G.connectedComponentMk u₀).reachable_of_mem_supp hx hy
  rcases hprime hC_mod with h_univ | hC_sub
  · exact hC_ne_univ h_univ
  · have hC_eq : C = {u₀} := by
      ext x
      exact ⟨fun hx ↦ hC_sub hx hu₀_mem, fun hx ↦ hx ▸ hu₀_mem⟩
    let M : Set V := Set.univ \ {u₀}
    have hM_mod : G.IsModule M := by
      rw [isModule_iff_forall_agreesOn]
      intro z hz
      have hzu₀ : z = u₀ := by
        by_contra hne
        exact hz ⟨Set.mem_univ z, hne⟩
      refine Or.inr fun y hy hadj ↦ ?_
      have hyC : y ∈ C := (G.connectedComponentMk u₀).mem_supp_of_adj_mem_supp hu₀_mem
        (hzu₀ ▸ hadj)
      rw [hC_eq, Set.mem_singleton_iff] at hyC
      exact hy.2 hyC
    have hM_ne_univ : M ≠ Set.univ := by
      intro huniv
      have hmem : u₀ ∈ M := huniv ▸ Set.mem_univ u₀
      exact hmem.2 rfl
    have hM_ntriv : M.Nontrivial := by
      obtain ⟨u, v, w, huv, huw, hvw⟩ := h3
      by_cases hu0 : u = u₀
      · exact ⟨v, ⟨Set.mem_univ v, fun h ↦ huv (hu0.trans (Set.mem_singleton_iff.mp h).symm)⟩,
          w, ⟨Set.mem_univ w, fun h ↦ huw (hu0.trans (Set.mem_singleton_iff.mp h).symm)⟩, hvw⟩
      · by_cases hv0 : v = u₀
        · exact ⟨u, ⟨Set.mem_univ u, fun h ↦ hu0 (Set.mem_singleton_iff.mp h)⟩,
            w, ⟨Set.mem_univ w, fun h ↦ hvw (hv0.trans (Set.mem_singleton_iff.mp h).symm)⟩, huw⟩
        · exact ⟨u, ⟨Set.mem_univ u, fun h ↦ hu0 (Set.mem_singleton_iff.mp h)⟩,
            v, ⟨Set.mem_univ v, fun h ↦ hv0 (Set.mem_singleton_iff.mp h)⟩, huv⟩
    exact (not_isPrimeGraph_iff.mpr ⟨M, hM_mod, hM_ne_univ, hM_ntriv⟩) hprime

/-- Any prime graph on at least three distinct vertices is connected. -/
theorem IsPrimeGraph.connected_of_three_distinct {G : SimpleGraph V} (hG : G.IsPrimeGraph)
    (h3 : ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w) : G.Connected := by
  have ⟨u, _⟩ := h3
  have _ : Nonempty V := ⟨u⟩
  by_contra hnconn
  exact not_isPrimeGraph_of_not_connected_of_three_distinct hnconn h3 hG

/-- Finite-type specialization: any prime graph on at least `3` vertices is connected. -/
theorem IsPrimeGraph.connected_of_three_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPrimeGraph) (hcard : 3 ≤ Fintype.card V) : G.Connected := by
  have h3 : ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    classical
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hpair_lt : ({u, v} : Finset V).card < Fintype.card V :=
      (Finset.card_le_two).trans_lt (by omega)
    have hne_univ : ({u, v} : Finset V) ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ] at hpair_lt
      exact Nat.lt_irrefl _ hpair_lt
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ ({u, v} : Finset V) := by
      by_contra hnone
      push Not at hnone
      exact hne_univ (Finset.eq_univ_of_forall hnone)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨u, v, w, huv, Ne.symm hw.1, Ne.symm hw.2⟩
  exact IsPrimeGraph.connected_of_three_distinct hG h3

private lemma getElem_zero_of_head?_eq {p : List V} {u : V} (hp : 0 < p.length)
    (h : p.head? = some u) : p[0]'hp = u := by
  cases p with
  | nil => simp at hp
  | cons x xs => simpa using h

private lemma getElem_one_of_getElem?_eq {p : List V} {v : V} (hp : 1 < p.length)
    (h : p[1]? = some v) : p[1]'hp = v := by
  rw [List.getElem?_eq_getElem hp] at h
  exact Option.some.inj h

private lemma getElem_last_of_getLast?_eq {p : List V} {w : V} (hp : 0 < p.length)
    (h : p.getLast? = some w) : p[p.length - 1]'((Nat.sub_lt hp Nat.zero_lt_one)) = w := by
  have hne : p ≠ [] := fun hnil ↦ by simp [hnil] at hp
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at h
  exact h

/-- In any prime graph, any two incident edges `a ~ b` and `b ~ c` belong to the same edge
class. -/
theorem IsPrimeGraph.sameEdgeClass_of_adj_adj {G : SimpleGraph V} (hG : G.IsPrimeGraph)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.SameEdgeClass ⟨s(a, b), hab⟩ ⟨s(b, c), hbc⟩ := by
  by_cases hac_eq : a = c
  · subst hac_eq
    have heq : (⟨s(a, b), hab⟩ : G.edgeSet) = ⟨s(b, a), hbc⟩ := Subtype.ext Sym2.eq_swap
    exact heq ▸ sameEdgeClass_refl G _
  · by_cases hac : G.Adj a c
    · have hab_ne : a ≠ b := hab.ne
      have hbc_ne : b ≠ c := hbc.ne
      obtain ⟨p, hp, hp_head, hp_one, hp_last⟩ :=
        isPrimeGraph_iff_forall_exists_chain.mp hG a b c hab_ne hac_eq hbc_ne
      have hlen_p := hp.two_le_length
      have hp0 : p[0]'(by omega) = a := getElem_zero_of_head?_eq (by omega) hp_head
      have hp1 : p[1]'(by omega) = b := getElem_one_of_getElem?_eq (by omega) hp_one
      have hpm : p[p.length - 1]'(by omega) = c :=
        getElem_last_of_getLast?_eq (by omega) hp_last
      have hp12 : G.Adj (p[0]'(by omega)) (p[1]'(by omega)) := hp0 ▸ hp1 ▸ hab
      have hp1m : G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := hp0 ▸ hpm ▸ hac
      have hp2m : G.Adj (p[1]'(by omega)) (p[p.length - 1]'(by omega)) := hp1 ▸ hpm ▸ hbc
      have htri1 := sameEdgeClass_triangle_of_isChain hp hp12 hp1m hp2m
      have heq_ab : (⟨s(p[0]'(by omega), p[1]'(by omega)), hp12⟩ : G.edgeSet) =
          ⟨s(a, b), hab⟩ := by apply Subtype.ext; dsimp only; rw [hp0, hp1]
      have heq_ac : (⟨s(p[0]'(by omega), p[p.length - 1]'(by omega)), hp1m⟩ : G.edgeSet) =
          ⟨s(a, c), hac⟩ := by apply Subtype.ext; dsimp only; rw [hp0, hpm]
      have heq_bc : (⟨s(p[1]'(by omega), p[p.length - 1]'(by omega)), hp2m⟩ : G.edgeSet) =
          ⟨s(b, c), hbc⟩ := by apply Subtype.ext; dsimp only; rw [hp1, hpm]
      rw [heq_ab, heq_ac, heq_bc] at htri1
      rcases htri1 with hac_ab | hbc_ab
      · obtain ⟨q, hq, hq_head, hq_one, hq_last⟩ :=
          isPrimeGraph_iff_forall_exists_chain.mp hG b c a hbc_ne hab_ne.symm (Ne.symm hac_eq)
        have hlen_q := hq.two_le_length
        have hq0 : q[0]'(by omega) = b := getElem_zero_of_head?_eq (by omega) hq_head
        have hq1 : q[1]'(by omega) = c := getElem_one_of_getElem?_eq (by omega) hq_one
        have hqm : q[q.length - 1]'(by omega) = a :=
          getElem_last_of_getLast?_eq (by omega) hq_last
        have hq12 : G.Adj (q[0]'(by omega)) (q[1]'(by omega)) := hq0 ▸ hq1 ▸ hbc
        have hq1m : G.Adj (q[0]'(by omega)) (q[q.length - 1]'(by omega)) :=
          hq0 ▸ hqm ▸ hab.symm
        have hq2m : G.Adj (q[1]'(by omega)) (q[q.length - 1]'(by omega)) :=
          hq1 ▸ hqm ▸ hac.symm
        have htri2 := sameEdgeClass_triangle_of_isChain hq hq12 hq1m hq2m
        have heq_bc' : (⟨s(q[0]'(by omega), q[1]'(by omega)), hq12⟩ : G.edgeSet) =
            ⟨s(b, c), hbc⟩ := by apply Subtype.ext; dsimp only; rw [hq0, hq1]
        have heq_ba' : (⟨s(q[0]'(by omega), q[q.length - 1]'(by omega)), hq1m⟩ : G.edgeSet) =
            ⟨s(a, b), hab⟩ := by apply Subtype.ext; dsimp only; rw [hq0, hqm, Sym2.eq_swap]
        have heq_ca' : (⟨s(q[1]'(by omega), q[q.length - 1]'(by omega)), hq2m⟩ : G.edgeSet) =
            ⟨s(a, c), hac⟩ := by apply Subtype.ext; dsimp only; rw [hq1, hqm, Sym2.eq_swap]
        rw [heq_bc', heq_ba', heq_ca'] at htri2
        rcases htri2 with hab_bc | hac_bc
        · exact hab_bc
        · exact sameEdgeClass_trans (sameEdgeClass_symm hac_ab) hac_bc
      · exact sameEdgeClass_symm hbc_ab
    · exact (forcingAdj_of_p3 hab hbc hac).sameEdgeClass

private theorem sameEdgeClass_walk {G : SimpleGraph V} (hG : G.IsPrimeGraph)
    {x c : V} (w : G.Walk x c) :
    ∀ {y d : V} (hyx : G.Adj y x) (hcd : G.Adj c d),
      G.SameEdgeClass ⟨s(y, x), hyx⟩ ⟨s(c, d), hcd⟩ := by
  induction w with
  | nil =>
    intro y d hyx hcd
    exact IsPrimeGraph.sameEdgeClass_of_adj_adj hG hyx hcd
  | @cons x z c hxz w' ih =>
    intro y d hyx hcd
    have hstep : G.SameEdgeClass ⟨s(y, x), hyx⟩ ⟨s(x, z), hxz⟩ :=
      IsPrimeGraph.sameEdgeClass_of_adj_adj hG hyx hxz
    exact sameEdgeClass_trans hstep (ih hxz hcd)

/-- **Gallai's transitive-orientation theorem (edge-class part)**: if a simple graph `G` is prime,
then any two of its edges belong to the same edge class. -/
theorem IsPrimeGraph.sameEdgeClass {G : SimpleGraph V} (hG : G.IsPrimeGraph) (e f : G.edgeSet) :
    G.SameEdgeClass e f := by
  by_cases h3 : ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w
  · have hconn : G.Connected := IsPrimeGraph.connected_of_three_distinct hG h3
    obtain ⟨e_val, he⟩ := e
    obtain ⟨f_val, hf⟩ := f
    induction e_val using Sym2.ind with | _ a b =>
    induction f_val using Sym2.ind with | _ c d =>
    have hab : G.Adj a b := he
    have hcd : G.Adj c d := hf
    obtain ⟨w⟩ := hconn.preconnected b c
    exact sameEdgeClass_walk hG w hab hcd
  · obtain ⟨e_val, he⟩ := e
    obtain ⟨f_val, hf⟩ := f
    induction e_val using Sym2.ind with | _ a b =>
    induction f_val using Sym2.ind with | _ c d =>
    have hab : G.Adj a b := he
    have hcd : G.Adj c d := hf
    have hca : c = a ∨ c = b := by
      by_contra hc
      push Not at hc
      exact h3 ⟨a, b, c, hab.ne, hc.1.symm, hc.2.symm⟩
    have hda : d = a ∨ d = b := by
      by_contra hd
      push Not at hd
      exact h3 ⟨a, b, d, hab.ne, hd.1.symm, hd.2.symm⟩
    have heq_ef : (⟨s(a, b), he⟩ : G.edgeSet) = ⟨s(c, d), hf⟩ := by
      rcases hca with rfl | rfl <;> rcases hda with rfl | rfl
      · exact absurd hcd (G.loopless.irrefl _)
      · rfl
      · exact Subtype.ext Sym2.eq_swap
      · exact absurd hcd (G.loopless.irrefl _)
    exact heq_ef ▸ sameEdgeClass_refl G _

/-- **Gallai's transitive-orientation theorem (digraph form)**: any two transitive orientations of
a prime graph are either equal or reversals of each other. -/
theorem IsPrimeGraph.isTransitiveOrientationOf_eq_or_eq_reverse {G : SimpleGraph V}
    (hG : G.IsPrimeGraph) {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsTransitiveOrientationOf G) (h₂ : D₂.IsTransitiveOrientationOf G) :
    D₂ = D₁ ∨ D₂ = D₁.reverse :=
  Digraph.IsTransitiveOrientationOf.eq_or_eq_reverse_of_forall_sameEdgeClass
    (IsPrimeGraph.sameEdgeClass hG) h₁ h₂

/-- **Gallai's transitive-orientation theorem (bundled form)**: any two transitive orientations of
a prime graph are either equal or reversals of each other. -/
theorem IsPrimeGraph.transitiveOrientation_eq_or_eq_reverse {G : SimpleGraph V}
    (hG : G.IsPrimeGraph) (ρ₁ ρ₂ : G.TransitiveOrientation) :
    ρ₂ = ρ₁ ∨ ρ₂ = ρ₁.reverse :=
  TransitiveOrientation.eq_or_eq_reverse_of_forall_sameEdgeClass
    (IsPrimeGraph.sameEdgeClass hG) ρ₁ ρ₂

/-- **Gallai's transitive-orientation theorem (cardinality bound)**: every prime graph has at most
two transitive orientations. -/
theorem IsPrimeGraph.card_transitiveOrientation_le_two {G : SimpleGraph V} (hG : G.IsPrimeGraph) :
    Nat.card G.TransitiveOrientation ≤ 2 :=
  card_transitiveOrientation_le_two_of_forall_sameEdgeClass (IsPrimeGraph.sameEdgeClass hG)

/-- Finite cardinality bound for Gallai's theorem: on a finite vertex type, every prime graph has
at most two transitive orientations. -/
theorem IsPrimeGraph.fintype_card_transitiveOrientation_le_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPrimeGraph) : Fintype.card G.TransitiveOrientation ≤ 2 := by
  simpa only [Nat.card_eq_fintype_card] using IsPrimeGraph.card_transitiveOrientation_le_two hG

/-- On a nonempty vertex type `V`, the edgeless graph `⊥` is prime if and only if `|V| = 1`
(`K₁`) or `|V| = 2` (`\overline{K}_2`). -/
theorem edgeless_isPrimeGraph_iff [Nonempty V] :
    (⊥ : SimpleGraph V).IsPrimeGraph ↔
      Nonempty ((⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin 1))) ∨
        Nonempty ((⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin 2))) := by
  constructor
  · intro hprime
    have hno3 : ¬ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      rintro ⟨u, v, w, huv, huw, hvw⟩
      have hmod : (⊥ : SimpleGraph V).IsModule ({u, v} : Set V) := isModule_bot _
      rcases hprime hmod with huniv | hsub
      · have hw : w ∈ ({u, v} : Set V) := huniv ▸ Set.mem_univ w
        rcases hw with rfl | rfl <;> contradiction
      · exact huv (hsub (by simp) (by simp))
    by_cases hntriv : Nontrivial V
    · obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have hall : ∀ x : V, x = u ∨ x = v := by
        intro x
        by_contra hx
        push Not at hx
        exact hno3 ⟨u, v, x, huv, hx.1.symm, hx.2.symm⟩
      classical
      let f : V → Fin 2 := fun x ↦ if x = u then 0 else 1
      have hbij : Function.Bijective f := by
        refine ⟨fun x y hxy ↦ ?_, fun i ↦ ?_⟩
        · rcases hall x with hx | hx <;> rcases hall y with hy | hy
          · exact hx.trans hy.symm
          · simp only [f, hx, hy, ↓reduceIte, huv.symm] at hxy; cases hxy
          · simp only [f, hx, hy, ↓reduceIte, huv.symm] at hxy; cases hxy
          · exact hx.trans hy.symm
        · fin_cases i
          · exact ⟨u, by simp [f]⟩
          · exact ⟨v, by simp [f, huv.symm]⟩
      exact Or.inr ⟨⟨Equiv.ofBijective f hbij, fun {_ _} ↦ by simp⟩⟩
    · rw [not_nontrivial_iff_subsingleton] at hntriv
      obtain ⟨u₀⟩ := ‹Nonempty V›
      let f : V → Fin 1 := fun _ ↦ 0
      have hbij : Function.Bijective f :=
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun i ↦ ⟨u₀, Fin.eq_zero i |>.symm⟩⟩
      exact Or.inl ⟨⟨Equiv.ofBijective f hbij, fun {_ _} ↦ by simp⟩⟩
  · rintro (h | h)
    · obtain ⟨φ⟩ := h
      rw [φ.isPrimeGraph_iff]
      exact isPrimeGraph_of_subsingleton _
    · obtain ⟨φ⟩ := h
      rw [φ.isPrimeGraph_iff]
      exact isPrimeGraph_of_ncard_le_two (by simp)

/-- Finite-type specialization of the edgeless prime-graph classification: `⊥` is prime iff
`Fintype.card V = 1` or `Fintype.card V = 2`. -/
theorem edgeless_isPrimeGraph_iff_fintype_card [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).IsPrimeGraph ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  rw [edgeless_isPrimeGraph_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨φ⟩ := h
      left; exact (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 1)
    · obtain ⟨φ⟩ := h
      right; exact (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2)
  · rintro (h1 | h2)
    · obtain ⟨e⟩ := Fintype.card_eq.mp (h1.trans (Fintype.card_fin 1).symm)
      exact Or.inl ⟨⟨e, fun {_ _} ↦ by simp⟩⟩
    · obtain ⟨e⟩ := Fintype.card_eq.mp (h2.trans (Fintype.card_fin 2).symm)
      exact Or.inr ⟨⟨e, fun {_ _} ↦ by simp⟩⟩

/-- Every edgeless graph has a unique transitive orientation (the trivial empty digraph). -/
theorem card_transitiveOrientation_bot :
    Nat.card (⊥ : SimpleGraph V).TransitiveOrientation = 1 :=
  Nat.card_unique

/-- Every non-edgeless prime graph has either no transitive orientations or precisely two, one the
reversal of the other. -/
theorem IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot {G : SimpleGraph V}
    (hG : G.IsPrimeGraph) (hne : G ≠ ⊥) :
    IsEmpty G.TransitiveOrientation ∨
      (Nat.card G.TransitiveOrientation = 2 ∧
        ∃ ρ : G.TransitiveOrientation, ρ ≠ ρ.reverse ∧
          ∀ σ : G.TransitiveOrientation, σ = ρ ∨ σ = ρ.reverse) := by
  by_cases hne_or : Nonempty G.TransitiveOrientation
  · obtain ⟨ρ⟩ := hne_or
    refine Or.inr ⟨card_transitiveOrientation_eq_two_of_forall_sameEdgeClass
        (IsPrimeGraph.sameEdgeClass hG) hne ρ, ρ, (ρ.reverse_ne_self_of_ne_bot hne).symm,
      fun σ ↦ IsPrimeGraph.transitiveOrientation_eq_or_eq_reverse hG ρ σ⟩
  · exact Or.inl (not_nonempty_iff.mp hne_or)

/-- Every prime graph on a nonempty vertex type that is isomorphic to neither `K₁` nor
`\overline{K}_2` has either no transitive orientations or precisely two, one the reversal of the
other. -/
theorem IsPrimeGraph.isEmpty_or_card_eq_two_of_not_iso [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPrimeGraph)
    (hK1 : ¬ Nonempty (G ≃g (⊥ : SimpleGraph (Fin 1))))
    (hK2 : ¬ Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2)))) :
    IsEmpty G.TransitiveOrientation ∨
      (Nat.card G.TransitiveOrientation = 2 ∧
        ∃ ρ : G.TransitiveOrientation, ρ ≠ ρ.reverse ∧
          ∀ σ : G.TransitiveOrientation, σ = ρ ∨ σ = ρ.reverse) := by
  have hne : G ≠ ⊥ := by
    rintro rfl
    rcases edgeless_isPrimeGraph_iff.mp hG with h1 | h2
    · exact hK1 h1
    · exact hK2 h2
  exact IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot hG hne

end GallaiTheorem

/-! ### 3. Prime-Graph Benchmarks (`K₁`, `\overline{K}_2`, `K₂`, `P₄`, `C₅`) -/

section PrimeWitnesses

/-- `K₁` (`⊥ : SimpleGraph (Fin 1)`) is prime and has a unique transitive orientation. -/
theorem witness_k1_prime_unique :
    (⊥ : SimpleGraph (Fin 1)).IsPrimeGraph ∧
      Nat.card (⊥ : SimpleGraph (Fin 1)).TransitiveOrientation = 1 :=
  ⟨isPrimeGraph_of_subsingleton _, card_transitiveOrientation_bot⟩

/-- `\overline{K}_2` (`⊥ : SimpleGraph (Fin 2)`) is prime and has a unique transitive
orientation. -/
theorem witness_k2_bar_prime_unique :
    (⊥ : SimpleGraph (Fin 2)).IsPrimeGraph ∧
      Nat.card (⊥ : SimpleGraph (Fin 2)).TransitiveOrientation = 1 :=
  ⟨edgeless_isPrimeGraph_iff_fintype_card.mpr (Or.inr (Fintype.card_fin 2)),
    card_transitiveOrientation_bot⟩

/-- `K₂` (`⊤ : SimpleGraph (Fin 2)`) is prime, non-edgeless, and has precisely two transitive
orientations, one the reversal of the other. -/
theorem witness_k2_prime_two :
    (⊤ : SimpleGraph (Fin 2)).IsPrimeGraph ∧
      Nat.card (⊤ : SimpleGraph (Fin 2)).TransitiveOrientation = 2 := by
  have hprime : (⊤ : SimpleGraph (Fin 2)).IsPrimeGraph :=
    isPrimeGraph_of_ncard_le_two (by simp)
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro h
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at h01
    exact h01
  have hcomp : Order.comparabilityGraph (Fin 2) = ⊤ := by
    ext x y
    simp only [Order.comparabilityGraph_adj, top_adj]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  obtain ⟨ρ⟩ : Nonempty (⊤ : SimpleGraph (Fin 2)).TransitiveOrientation :=
    hcomp ▸ Order.isComparabilityGraph_comparabilityGraph (Fin 2)
  rcases IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot hprime hne with hempty | ⟨hcard, _⟩
  · exact (hempty.false ρ).elim
  · exact ⟨hprime, hcard⟩

/-- `P₄` (`pathGraph 4`) is prime and has precisely two transitive orientations. -/
theorem witness_p4_prime_two :
    (pathGraph 4).IsPrimeGraph ∧
      Nat.card (pathGraph 4).TransitiveOrientation = 2 :=
  ⟨isPrimeGraph_pathGraph_four, card_transitiveOrientation_pathGraph_four⟩

/-- `C₅` (`cycleGraph 5`) is prime, non-edgeless, and admits no transitive orientations. -/
theorem witness_c5_prime_none :
    (cycleGraph 5).IsPrimeGraph ∧
      (cycleGraph 5) ≠ ⊥ ∧
      IsEmpty (cycleGraph 5).TransitiveOrientation := by
  have hprime : (cycleGraph 5).IsPrimeGraph := isPrimeGraph_cycleGraph_of_five_le (by omega)
  have hne : (cycleGraph 5) ≠ ⊥ := by
    intro h
    have h01 : (cycleGraph 5).Adj 0 1 := by decide
    rw [h] at h01
    exact h01
  rcases IsPrimeGraph.isEmpty_or_card_eq_two_of_ne_bot hprime hne with hempty | ⟨_, ρ, _⟩
  · exact ⟨hprime, hne, hempty⟩
  · exact absurd ⟨ρ⟩ not_isComparabilityGraph_cycleGraph_five

end PrimeWitnesses

end Papers.arxiv_2609_08057
