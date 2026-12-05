module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2606_27120.Game
public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Basic Graph Classes, Sabotage Number 2 Characterization, and Lower Sabotage Number

This module formalizes the exact sabotage numbers of paths, cycles, and complete graphs, the
characterization of connected graphs with sabotage number two, and the lower sabotage number
$\mathrm{sab}^-(G)$ from Section 2 of Jakovac, Klavžar, Mikalački, and Taranenko,
*Maker-Breaker Sabotage Game* (`arXiv:2606.27120`).

## Main declarations

* `Papers.arxiv_2606_27120.three_le_sabotageNumber_of_three_le_degree`,
  `Papers.arxiv_2606_27120.sabotageNumber_le_two_of_maxDegree_le_two`,
  `Papers.arxiv_2606_27120.sabotageNumber_eq_two_iff_maxDegree_le_two`,
  `Papers.arxiv_2606_27120.sabotageNumber_eq_two_iff_iso_pathGraph_or_cycleGraph`: degree bounds
  and the characterization of connected graphs with $\mathrm{sab}(G) = 2$ as paths ($n \ge 2$) and
  cycles ($n \ge 3$).
* `Papers.arxiv_2606_27120.sabotageNumber_pathGraph`,
  `Papers.arxiv_2606_27120.sabotageNumber_cycleGraph`,
  `Papers.arxiv_2606_27120.sabotageNumber_top`,
  `Papers.arxiv_2606_27120.sabotageNumber_completeGraph`,
  `Papers.arxiv_2606_27120.sabotageNumber_top_of_two_le_card`,
  `Papers.arxiv_2606_27120.sabotageNumber_completeGraph_of_two_le`: exact sabotage numbers of
  paths, cycles, and complete graphs.
* `Papers.arxiv_2606_27120.lowerSabotageNumber`,
  `Papers.arxiv_2606_27120.lowerSabotageNumber_le_sabotageNumber`,
  `Papers.arxiv_2606_27120.lowerSabotageNumber_eq_of_isTree`: the lower sabotage number
  $\mathrm{sab}^-(G)$ over spanning trees, $\mathrm{sab}^-(G) \le \mathrm{sab}(G)$ for connected
  `G`, and equality on trees.

## Source correspondence

* `\label{prp:path-cycle-complete}`: `sabotageNumber_pathGraph`, `sabotageNumber_cycleGraph`,
  `sabotageNumber_top`, `sabotageNumber_completeGraph`, `sabotageNumber_top_of_two_le_card`,
  `sabotageNumber_completeGraph_of_two_le`, `sabotageNumber_completeGraph_two`,
  `sabotageNumber_completeGraph_two_ne_sub_one`.
* Section 2 (p. 4, $\mathrm{sab}(G) = 2$ characterization):
  `three_le_sabotageNumber_of_three_le_degree`, `sabotageNumber_eq_two_iff_maxDegree_le_two`,
  `sabotageNumber_eq_two_iff_iso_pathGraph_or_cycleGraph`.
* `\label{cor:sab-versus-sab-minus}` and Section 2 (p. 5, lower sabotage number):
  `lowerSabotageNumber`, `exists_spanning_tree_sabotageNumber_eq`,
  `lowerSabotageNumber_le_sabotageNumber`, `lowerSabotageNumber_eq_of_isTree`.

## Formalization Notes

* In `\label{prp:path-cycle-complete}` (`arXiv:2606.27120`, Section 2, p. 3, display line 3), the
  piecewise formula writes $\mathrm{sab}(G) = n - 1$ for a complete graph on $n \ge 2$ vertices,
  whereas at $n = 2$ one has $K_2 \cong P_2$ and $\mathrm{sab}(K_2) = 2 \ne 2 - 1$ (as noted in
  the first line of the proof on p. 3: $\mathrm{sab}(K_2) = 2$). Accordingly,
  `sabotageNumber_completeGraph` proves $\mathrm{sab}(K_n) = n - 1$ for $n \ge 3$,
  `sabotageNumber_completeGraph_of_two_le` proves $\mathrm{sab}(K_n) = \max(2, n - 1)$ for all
  $n \ge 2$, and `sabotageNumber_completeGraph_two_ne_sub_one` records the $n = 2$ boundary witness.
  In addition, the lower-bound proof on $K_n$ chooses a backtracking neighbor maximizing remaining
  edges to unvisited vertices rather than an arbitrary backtracking edge (which on $K_6$ can become
  trapped at $4 < 5$ vertices).
-/

@[expose] public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Degree Bounds and Basic Graph Classes -/

section BasicGraphClasses

/-- If `G` has a vertex `v` of degree at least `3`, then `3 ≤ sabotageNumber G`: Runner starts
along an edge `u → v` into `v`, leaving at least two untraversed edges at `v`, of which Blocker
can delete at most one on his first turn. -/
theorem three_le_sabotageNumber_of_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] (hv : 3 ≤ G.degree v) :
    3 ≤ sabotageNumber G := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (by rw [card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v).card)
  have huv : G.Adj u v := ((mem_neighborFinset G v u).mp hu).symm
  obtain ⟨a, b, hva, hvb, hab, hau, hbu⟩ := exists_adj_adj_ne_of_three_le_degree hv u
  refine le_trans ?_ (le_sabotageNumber_of_adj huv)
  set rem₀ := G.edgeFinset.erase s(u, v)
  have hmem₀ : ∀ {x : V}, G.Adj v x → x ≠ u → s(v, x) ∈ rem₀ := fun hx hxu ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ (Sym2.eq_iff.mp heq).elim
      (fun h ↦ huv.ne h.1.symm) (fun h ↦ hxu h.2), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hx)⟩
  have hstep3 : ∀ (x : V), G.Adj v x → x ≠ u → ∀ (e : Sym2 V), s(v, x) ∈ rem₀.erase e →
      3 ≤ sabotageRunnerVal v {u, v} (rem₀.erase e) := by
    intro x hx hxu e hm
    have hx_not : x ∉ ({u, v} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxu, hx.ne'⟩
    have hc : (insert x ({u, v} : Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair huv.ne]
    exact (hc ▸ card_le_sabotageBlockerVal x _ _).trans (le_sabotageRunnerVal_of_mem hx.ne' hm)
  rw [le_sabotageBlockerVal_iff ⟨s(v, a), hmem₀ hva hau⟩]; intro e _
  by_cases hea : e = s(v, a)
  · refine hstep3 b hvb hbu e (Finset.mem_erase.mpr ⟨?_, hmem₀ hvb hbu⟩)
    rw [hea]; intro hba
    exact (Sym2.eq_iff.mp hba).elim (fun h ↦ hab h.2.symm) (fun h ↦ hva.ne h.1)
  · exact hstep3 a hva hau e (Finset.mem_erase.mpr ⟨Ne.symm hea, hmem₀ hva hau⟩)

/-- If every vertex of `G` has degree at most `2`, then `sabotageNumber G ≤ 2`: after any initial
move `u → v`, at most one untraversed edge remains incident to `v`, which Blocker can delete
immediately. -/
theorem sabotageNumber_le_two_of_forall_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) :
    sabotageNumber G ≤ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rcases G.edgeSet.eq_empty_or_nonempty with hempty | hne
    · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]; omega
    · rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]; intro u v huv
      set rem₀ := G.edgeFinset.erase s(u, v)
      have hrem_v : ((G.neighborFinset v).erase u).card ≤ 1 := by
        have her := Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm)
        have hdv := hdeg v; rw [← card_neighborFinset_eq_degree] at hdv; omega
      rcases rem₀.eq_empty_or_nonempty with hempty₀ | ⟨e₀, he₀⟩
      · rw [hempty₀, sabotageBlockerVal_empty, Finset.card_pair huv.ne]
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        by_cases hother : ∃ w, w ≠ v ∧ s(v, w) ∈ rem₀
        · obtain ⟨w, _, hw_mem⟩ := hother
          refine ⟨s(v, w), hw_mem, ?_⟩
          rw [sabotageRunnerVal_eq_card_of_forall, Finset.card_pair huv.ne]
          intro z _ hz_mem
          obtain ⟨hz_ne_vw, hz_rem₀⟩ := Finset.mem_erase.mp hz_mem
          have her_mem : ∀ x : V, s(v, x) ∈ rem₀ → x ∈ (G.neighborFinset v).erase u :=
            fun x hx ↦ Finset.mem_erase.mpr
              ⟨fun hxu ↦ (Finset.mem_erase.mp hx).1 (hxu ▸ Sym2.eq_swap),
                (mem_neighborFinset G v x).mpr
                  (G.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_of_mem_erase hx)))⟩
          exact hz_ne_vw (congrArg (fun x ↦ s(v, x))
            (Finset.card_le_one_iff.mp hrem_v (her_mem z hz_rem₀) (her_mem w hw_mem)))
        · push Not at hother; refine ⟨e₀, he₀, ?_⟩
          rw [sabotageRunnerVal_eq_card_of_forall, Finset.card_pair huv.ne]
          exact fun z hzv hz_mem ↦ hother z hzv (Finset.mem_of_mem_erase hz_mem)

/-- If `G.maxDegree ≤ 2`, then `sabotageNumber G ≤ 2`. -/
theorem sabotageNumber_le_two_of_maxDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 2) :
    sabotageNumber G ≤ 2 :=
  sabotageNumber_le_two_of_forall_degree_le_two fun v ↦ (G.degree_le_maxDegree v).trans hdeg

/-- Every cycle graph `cycleGraph n` on `n ≥ 3` vertices has sabotage number `2`. -/
theorem sabotageNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    sabotageNumber (cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact le_antisymm
    (sabotageNumber_le_two_of_forall_degree_le_two fun v ↦
      (cycleGraph_degree_three_le (n := m) (v := v)).le)
    (two_le_sabotageNumber_of_adj (u := (0 : Fin (m + 3))) (v := 1)
      (cycleGraph_adj.mpr (Or.inr (sub_zero 1))))

/-- Every path graph `pathGraph n` on `n ≥ 2` vertices has sabotage number `2`. -/
theorem sabotageNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    sabotageNumber (pathGraph n) = 2 := by
  apply le_antisymm
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · exact sabotageNumber_le_card (pathGraph 2)
    · exact (sabotageNumber_mono pathGraph_le_cycleGraph).trans (sabotageNumber_cycleGraph hlt).le
  · exact two_le_sabotageNumber_of_adj (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
      (pathGraph_adj.mpr (Or.inl rfl))

private lemma card_le_sub_one_of_notMem {V : Type*} [Fintype V]
    {vis : Finset V} {z : V} (hz : z ∉ vis) :
    vis.card ≤ Fintype.card V - 1 := by
  classical
  have hle := Finset.card_le_card (s := vis) (t := Finset.univ.erase z) fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxz ↦ hz (hxz ▸ hx), Finset.mem_univ x⟩
  simpa [Finset.card_erase_of_mem (Finset.mem_univ z)] using hle

private lemma sabotageBlockerVal_le_card_sub_one_of_notMem {V : Type*} [Fintype V]
    [DecidableEq V] {z : V} :
    ∀ n : ℕ, ∀ (v : V) (vis : Finset V) (rem : Finset (Sym2 V)),
      rem.card ≤ n → v ≠ z → z ∉ vis →
      sabotageBlockerVal v vis rem ≤ Fintype.card V - 1
  | 0, v, vis, rem, hcard, _, hz => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty]
      exact card_le_sub_one_of_notMem hz
  | n + 1, v, vis, rem, hcard, _, hz => by
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · simpa using card_le_sub_one_of_notMem hz
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        let e := if s(v, z) ∈ rem then s(v, z) else e₀
        have he : e ∈ rem := by dsimp [e]; split_ifs with h <;> assumption
        refine ⟨e, he, sabotageRunnerVal_le_iff.mpr
          ⟨card_le_sub_one_of_notMem hz, fun w _ hmem ↦ ?_⟩⟩
        have hwz : w ≠ z := by
          rintro rfl; dsimp [e] at hmem; split_ifs at hmem with hvz
          · exact (Finset.mem_erase.mp hmem).1 rfl
          · exact hvz (Finset.mem_of_mem_erase hmem)
        have hlt : ((rem.erase e).erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem he
          have := Finset.card_erase_le (s := rem.erase e) (a := s(v, w)); omega
        exact sabotageBlockerVal_le_card_sub_one_of_notMem n w (insert w vis) _
          hlt hwz (by simp [hwz.symm, hz])

private lemma exists_unvis_or_good_backtrack {V : Type*} [Fintype V] [DecidableEq V]
    {v prev : V} {vis X : Finset V} {rem' D' : Finset (Sym2 V)}
    (hk_hi : vis.card ≤ Fintype.card V - 2)
    (hv : v ∈ vis) (hprev : prev ∈ vis) (hv_prev : prev ≠ v)
    (hX_sub : X ⊆ vis.erase v) (hk_lo : 2 ≤ vis.card)
    (hD' : D'.card ≤ vis.card - 1 + X.card)
    (hout' : ∀ z u : V, z ≠ u → u ∉ vis → s(z, u) ∉ rem' → s(z, u) ∈ D')
    (hint' : ∀ y ∈ vis, y ≠ v → y ≠ prev → s(v, y) ∉ rem' → s(v, y) ∈ D')
    (hX' : ∀ x ∈ X, ∀ u : V, u ∉ vis → s(x, u) ∉ rem') :
    (∃ u, u ∉ vis ∧ s(v, u) ∈ rem') ∨
      ∃ w ∈ vis.erase v, s(v, w) ∈ rem' ∧
        2 ≤ ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem').card := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hno_u, hno_w⟩ := hcontra
  set U := Finset.univ \ vis
  have hU_card : U.card = Fintype.card V - vis.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ vis), Finset.card_univ]
  have hU_ge : 2 ≤ U.card := by omega
  have hv_notX : v ∉ X := fun hvX ↦ (Finset.mem_erase.mp (hX_sub hvX)).1 rfl
  set D₁ := (insert v X).biUnion fun x ↦ U.image fun u ↦ s(x, u)
  have hx_in_vis : ∀ x ∈ insert v X, x ∈ vis := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · exact hv
    · exact Finset.mem_of_mem_erase (hX_sub hxX)
  have hD₁_sub : D₁ ⊆ D' := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨x, hx, he_img⟩
    rcases Finset.mem_image.mp he_img with ⟨u, huU, rfl⟩
    have hu_not : u ∉ vis := (Finset.mem_sdiff.mp huU).2
    have hxu_ne : x ≠ u := fun h ↦ hu_not (h ▸ hx_in_vis x hx)
    have hnot_rem : s(x, u) ∉ rem' := by
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact hno_u u hu_not
      · exact hX' x hxX u hu_not
    exact hout' x u hxu_ne hu_not hnot_rem
  have hD₁_card : D₁.card = (X.card + 1) * U.card := by
    rw [Finset.card_biUnion]
    · have hconst : ∀ x ∈ insert v X, (U.image fun u ↦ s(x, u)).card = U.card := fun x hx ↦
        Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hu₁x⟩
          · rfl
          · exact absurd (hu₁x ▸ hx_in_vis x hx) (Finset.mem_sdiff.mp hu₁).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_insert_of_notMem hv_notX,
        smul_eq_mul]
    · intro x₁ _ x₂ hx₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨u₂, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hx₂u₁, _⟩
      · exact hne rfl
      · exact absurd (hx₂u₁ ▸ hx_in_vis x₂ hx₂) (Finset.mem_sdiff.mp hu₁).2
  have hX_le : X.card ≤ vis.card - 1 := by
    have := Finset.card_le_card hX_sub; have := Finset.card_erase_of_mem hv; omega
  rcases eq_or_lt_of_le hX_le with hX_eq | hX_lt
  · have hle := Finset.card_le_card hD₁_sub
    have hmul : vis.card * 2 ≤ (X.card + 1) * U.card := by
      have : X.card + 1 = vis.card := by omega
      rw [this]; exact Nat.mul_le_mul_left vis.card hU_ge
    omega
  · set W := (vis.erase v).erase prev
    set Y := W \ X
    have hprev_er : prev ∈ vis.erase v := Finset.mem_erase.mpr ⟨hv_prev, hprev⟩
    have hcard_base : W.card = vis.card - 2 := by
      dsimp only [W]; rw [Finset.card_erase_of_mem hprev_er, Finset.card_erase_of_mem hv]; omega
    have hY_card : vis.card - 2 ≤ Y.card + X.card := by
      have h1 : Y.card + (W ∩ X).card = W.card := Finset.card_sdiff_add_card_inter W X
      have h2 : (W ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hex_witness : ∀ y ∈ Y,
        ∃ e ∈ D', y ∈ e ∧ ∀ z ∈ e, z ≠ y → z = v ∨ z ∉ vis := by
      intro y hyY
      obtain ⟨hy_er2, _⟩ := Finset.mem_sdiff.mp hyY
      obtain ⟨hy_prev, hy_er1⟩ := Finset.mem_erase.mp hy_er2
      obtain ⟨hy_v, hy_vis⟩ := Finset.mem_erase.mp hy_er1
      by_cases hvy : s(v, y) ∈ rem'
      · have hfilt_lt : (U.filter fun u ↦ s(y, u) ∈ rem').card < U.card :=
          lt_of_lt_of_le (hno_w y hy_er1 hvy) hU_ge
        obtain ⟨u, huU, hu_nfilt⟩ := Finset.exists_mem_notMem_of_card_lt_card hfilt_lt
        have hu_nrem : s(y, u) ∉ rem' := fun hm ↦ hu_nfilt (Finset.mem_filter.mpr ⟨huU, hm⟩)
        have hu_not : u ∉ vis := (Finset.mem_sdiff.mp huU).2
        refine ⟨s(y, u), hout' y u (fun h ↦ hu_not (h ▸ hy_vis)) hu_not hu_nrem,
          Sym2.mem_mk_left y u, fun z hz hzy ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact absurd rfl hzy
        · exact Or.inr hu_not
      · refine ⟨s(v, y), hint' y hy_vis hy_v hy_prev hvy, Sym2.mem_mk_right v y,
          fun z hz hzy ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hzy
    let f : V → Sym2 V := fun y ↦
      if hy : y ∈ Y then (hex_witness y hy).choose else s(v, v)
    have hf_spec : ∀ y ∈ Y,
        f y ∈ D' ∧ y ∈ f y ∧ ∀ z ∈ f y, z ≠ y → z = v ∨ z ∉ vis := by
      intro y hy; dsimp only [f]; simp only [hy, ↓reduceDIte]
      exact (hex_witness y hy).choose_spec
    have hf_inj : Set.InjOn f Y := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hy₂_in : y₂ ∈ f y₁ := heq ▸ (hf_spec y₂ hy₂).2.1
      obtain ⟨hy₂_v, hy₂_vis⟩ := Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy₂).1).2
      rcases (hf_spec y₁ hy₁).2.2 y₂ hy₂_in (Ne.symm hne) with rfl | hnot
      · exact hy₂_v rfl
      · exact hnot hy₂_vis
    have hdisj : Disjoint D₁ (Y.image f) := by
      rw [Finset.disjoint_right]
      intro e he_img he₁
      rcases Finset.mem_image.mp he_img with ⟨y, hyY, rfl⟩
      rcases Finset.mem_biUnion.mp he₁ with ⟨x, hx, he_u⟩
      rcases Finset.mem_image.mp he_u with ⟨u, huU, heq⟩
      obtain ⟨hy_er2, hy_notX⟩ := Finset.mem_sdiff.mp hyY
      obtain ⟨hy_v, hy_vis⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hy_er2).2
      rcases Sym2.mem_iff.mp (heq ▸ (hf_spec y hyY).2.1) with rfl | rfl
      · rcases Finset.mem_insert.mp hx with rfl | hxX
        · exact hy_v rfl
        · exact hy_notX hxX
      · exact (Finset.mem_sdiff.mp huU).2 hy_vis
    have hunion_sub : D₁ ∪ Y.image f ⊆ D' :=
      Finset.union_subset hD₁_sub (Finset.image_subset_iff.mpr fun y hy ↦ (hf_spec y hy).1)
    have hcard_union : D₁.card + Y.card ≤ D'.card := by
      have h1 := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf_inj] at h1
      exact h1
    have hmul : (X.card + 1) * 2 ≤ D₁.card := hD₁_card ▸ Nat.mul_le_mul_left (X.card + 1) hU_ge
    omega

private lemma step_to_unvisited_inv {V : Type*} [DecidableEq V]
    {a u : V} {vis : Finset V} {rem D : Finset (Sym2 V)}
    (ha : a ∈ vis) (hu : u ∉ vis)
    (hout : ∀ z u' : V, z ≠ u' → u' ∉ vis → s(z, u') ∉ rem → s(z, u') ∈ D) :
    (∀ z u' : V, z ≠ u' → u' ∉ insert u vis → s(z, u') ∉ rem.erase s(a, u) → s(z, u') ∈ D) ∧
      (∀ y ∈ insert u vis, y ≠ u → y ≠ a → s(u, y) ∉ rem.erase s(a, u) → s(u, y) ∈ D) := by
  constructor
  · intro z u' hzu' hu'_ins hmem
    have hu'_not : u' ∉ vis := fun hm ↦ hu'_ins (Finset.mem_insert_of_mem hm)
    have hu'_ne_u : u' ≠ u := fun h ↦ hu'_ins (h ▸ Finset.mem_insert_self u vis)
    have hne_au : s(z, u') ≠ s(a, u) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hau'⟩
      · exact hu'_ne_u rfl
      · exact hu'_not (hau' ▸ ha)
    exact hout z u' hzu' hu'_not fun hm ↦ hmem (Finset.mem_erase.mpr ⟨hne_au, hm⟩)
  · intro y _ hyu hya hmem
    have hne_au : s(y, u) ≠ s(a, u) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hyu', _⟩
      · exact hya rfl
      · exact hyu hyu'
    rw [Sym2.eq_swap]
    exact hout y u hyu hu fun hm ↦
      hmem (by simpa [Sym2.eq_swap] using Finset.mem_erase.mpr ⟨hne_au, hm⟩)

private lemma card_sub_one_le_sabotageBlockerVal_top_aux {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, ∀ (v prev : V) (vis X : Finset V) (rem D : Finset (Sym2 V)),
      Fintype.card V - vis.card ≤ m →
      v ∈ vis → prev ∈ vis → prev ≠ v →
      X ⊆ vis.erase v → 2 ≤ vis.card →
      D.card ≤ vis.card - 2 + X.card →
      (∀ z u : V, z ≠ u → u ∉ vis → s(z, u) ∉ rem → s(z, u) ∈ D) →
      (∀ y ∈ vis, y ≠ v → y ≠ prev → s(v, y) ∉ rem → s(v, y) ∈ D) →
      (∀ x ∈ X, ∀ u : V, u ∉ vis → s(x, u) ∉ rem) →
      Fintype.card V - 1 ≤ sabotageBlockerVal v vis rem
  | 0, v, _, vis, _, rem, _, hfuel, _, _, _, _, _, _, _, _, _ =>
      (by omega : Fintype.card V - 1 ≤ vis.card).trans (card_le_sabotageBlockerVal v vis rem)
  | m + 1, v, prev, vis, X, rem, D, hfuel, hv, hprev, hv_prev, hX_sub, hk_lo,
      hD_card, hout, hint, hX => by
      by_cases hdone : Fintype.card V - 1 ≤ vis.card
      · exact hdone.trans (card_le_sabotageBlockerVal v vis rem)
      have hk_hi : vis.card ≤ Fintype.card V - 2 := by omega
      rcases rem.eq_empty_or_nonempty with rfl | hne
      · exfalso
        rcases exists_unvis_or_good_backtrack hk_hi hv hprev hv_prev hX_sub hk_lo
          (by omega) hout hint hX with ⟨_, _, hm⟩ | ⟨_, _, hm, _⟩ <;>
          exact Finset.notMem_empty _ hm
      · rw [le_sabotageBlockerVal_iff hne]
        intro e _
        set rem' := rem.erase e
        set D' := insert e D
        have hD'_step : D'.card ≤ D.card + 1 := Finset.card_insert_le e D
        have hD' : D'.card ≤ vis.card - 1 + X.card := by omega
        have hout' : ∀ z u : V, z ≠ u → u ∉ vis → s(z, u) ∉ rem' → s(z, u) ∈ D' :=
          fun z u hzu hu hm ↦ Finset.mem_insert.mpr ((em (s(z, u) = e)).imp_right fun hze ↦
            hout z u hzu hu fun hm₀ ↦ hm (Finset.mem_erase.mpr ⟨hze, hm₀⟩))
        have hint' : ∀ y ∈ vis, y ≠ v → y ≠ prev → s(v, y) ∉ rem' → s(v, y) ∈ D' :=
          fun y hy hyv hyp hm ↦ Finset.mem_insert.mpr ((em (s(v, y) = e)).imp_right fun hye ↦
            hint y hy hyv hyp fun hm₀ ↦ hm (Finset.mem_erase.mpr ⟨hye, hm₀⟩))
        have hX' : ∀ x ∈ X, ∀ u : V, u ∉ vis → s(x, u) ∉ rem' :=
          fun x hx u hu hm ↦ hX x hx u hu (Finset.mem_of_mem_erase hm)
        by_cases hex_unvis : ∃ u, u ∉ vis ∧ s(v, u) ∈ rem'
        · obtain ⟨u, hu_not, hvu_mem⟩ := hex_unvis
          have huv_ne : u ≠ v := fun h ↦ hu_not (h ▸ hv)
          have hcard_ins : (insert u vis).card = vis.card + 1 := Finset.card_insert_of_notMem hu_not
          have hX_sub_u : X ⊆ (insert u vis).erase u := by
            rw [Finset.erase_insert hu_not]; exact hX_sub.trans (Finset.erase_subset v vis)
          obtain ⟨hout_u, hint_u⟩ := step_to_unvisited_inv hv hu_not hout'
          have hX_u : ∀ x ∈ X, ∀ u' : V, u' ∉ insert u vis → s(x, u') ∉ rem'.erase s(v, u) :=
            fun x hx u' hu' hm ↦ hX' x hx u' (fun h ↦ hu' (Finset.mem_insert_of_mem h))
              (Finset.mem_of_mem_erase hm)
          exact (card_sub_one_le_sabotageBlockerVal_top_aux m u v (insert u vis) X
            (rem'.erase s(v, u)) D' (by omega) (Finset.mem_insert_self u vis)
            (Finset.mem_insert_of_mem hv) huv_ne.symm hX_sub_u (by omega) (by omega)
            hout_u hint_u hX_u).trans (le_sabotageRunnerVal_of_mem huv_ne hvu_mem)
        · obtain ⟨w, hw_er, hvw_mem, hcross⟩ :=
            (exists_unvis_or_good_backtrack hk_hi hv hprev hv_prev hX_sub hk_lo
              hD' hout' hint' hX').resolve_left hex_unvis
          push Not at hex_unvis
          obtain ⟨hw_ne, hw_vis⟩ := Finset.mem_erase.mp hw_er
          set rem₁ := rem'.erase s(v, w)
          have hcross₁ : ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem₁) =
              ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem') := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, rem₁,
              Finset.mem_erase]
            refine ⟨fun ⟨hu, _, hm⟩ ↦ ⟨hu, hm⟩, fun ⟨hu, hm⟩ ↦ ⟨hu, ?_, hm⟩⟩
            intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, hwu⟩ | ⟨_, hvu⟩
            · exact hu (hwu ▸ hw_vis)
            · exact hu (hvu ▸ hv)
          have hcross₁_ge : 2 ≤ ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem₁).card :=
            hcross₁.symm ▸ hcross
          have hrem₁_ne : rem₁.Nonempty := by
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega :
              0 < ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem₁).card)
            exact ⟨s(w, u), (Finset.mem_filter.mp hu).2⟩
          refine le_trans ?_ (le_sabotageRunnerVal_of_mem hw_ne hvw_mem)
          rw [Finset.insert_eq_of_mem hw_vis, le_sabotageBlockerVal_iff hrem₁_ne]
          intro e₂ _
          set rem₂ := rem₁.erase e₂
          set D₂ := insert e₂ D'
          obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega :
            1 < ((Finset.univ \ vis).filter fun u ↦ s(w, u) ∈ rem₁).card)
          have hu₁_not : u₁ ∉ vis := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).2
          have hu₂_not : u₂ ∉ vis := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).2
          have hex_u : ∃ u, u ∉ vis ∧ s(w, u) ∈ rem₂ := by
            by_cases he₂_u₁ : s(w, u₁) = e₂
            · refine ⟨u₂, hu₂_not, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hu₂).2⟩⟩
              rw [← he₂_u₁]; intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h21⟩ | ⟨hwu₁, _⟩
              · exact hu12 h21.symm
              · exact hu₁_not (hwu₁ ▸ hw_vis)
            · exact ⟨u₁, hu₁_not, Finset.mem_erase.mpr ⟨he₂_u₁, (Finset.mem_filter.mp hu₁).2⟩⟩
          obtain ⟨u, hu_not, hwu_mem⟩ := hex_u
          have huw_ne : u ≠ w := fun h ↦ hu_not (h ▸ hw_vis)
          have hv_notX : v ∉ X := fun hvX ↦ (Finset.mem_erase.mp (hX_sub hvX)).1 rfl
          have hcard_ins : (insert u vis).card = vis.card + 1 := Finset.card_insert_of_notMem hu_not
          have hcard_X : (insert v X).card = X.card + 1 := Finset.card_insert_of_notMem hv_notX
          have hX_sub_u : insert v X ⊆ (insert u vis).erase u := by
            rw [Finset.erase_insert hu_not]
            exact Finset.insert_subset hv (hX_sub.trans (Finset.erase_subset v vis))
          have hD₂_step : D₂.card ≤ D'.card + 1 := Finset.card_insert_le e₂ D'
          have hD₂ : D₂.card ≤ (insert u vis).card - 2 + (insert v X).card := by omega
          have hout₂ : ∀ z u' : V, z ≠ u' → u' ∉ vis → s(z, u') ∉ rem₂ → s(z, u') ∈ D₂ := by
            intro z u' hzu' hu' hmem
            by_cases hze₂ : s(z, u') = e₂
            · exact hze₂ ▸ Finset.mem_insert_self e₂ D'
            · have hne_vw : s(z, u') ≠ s(v, w) := by
                intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hvu'⟩
                · exact hu' hw_vis
                · exact hu' (hvu' ▸ hv)
              exact Finset.mem_insert_of_mem (hout' z u' hzu' hu' fun hm ↦
                hmem (Finset.mem_erase.mpr ⟨hze₂, Finset.mem_erase.mpr ⟨hne_vw, hm⟩⟩))
          obtain ⟨hout_u, hint_u⟩ := step_to_unvisited_inv hw_vis hu_not hout₂
          have hX_u : ∀ x ∈ insert v X, ∀ u' : V, u' ∉ insert u vis →
              s(x, u') ∉ rem₂.erase s(w, u) := by
            intro x hx u' hu'_ins hm
            have hu'_not : u' ∉ vis := fun h ↦ hu'_ins (Finset.mem_insert_of_mem h)
            have hm_rem' : s(x, u') ∈ rem' :=
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            rcases Finset.mem_insert.mp hx with rfl | hxX
            · exact hex_unvis u' hu'_not hm_rem'
            · exact hX' x hxX u' hu'_not hm_rem'
          exact (card_sub_one_le_sabotageBlockerVal_top_aux m u w (insert u vis) (insert v X)
            (rem₂.erase s(w, u)) D₂ (by omega) (Finset.mem_insert_self u vis)
            (Finset.mem_insert_of_mem hw_vis) huw_ne.symm hX_sub_u (by omega) hD₂
            hout_u hint_u hX_u).trans (le_sabotageRunnerVal_of_mem huw_ne hwu_mem)

/-- On any finite type `V` with `3 ≤ Fintype.card V`, the complete graph `(⊤ : SimpleGraph V)` has
sabotage number `Fintype.card V - 1`. -/
theorem sabotageNumber_top {V : Type*} [Fintype V] (h : 3 ≤ Fintype.card V) :
    sabotageNumber (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hadj₀ : (⊤ : SimpleGraph V).Adj u₀ v₀ := huv₀
  have hne : (⊤ : SimpleGraph V).edgeSet.Nonempty :=
    ⟨s(u₀, v₀), (⊤ : SimpleGraph V).mem_edgeSet.mpr hadj₀⟩
  apply le_antisymm
  · rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
    intro u v huv
    have hcard_uv : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
    obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {u, v}) (t := Finset.univ) (by rw [hcard_uv, Finset.card_univ]; omega)
    exact sabotageBlockerVal_le_card_sub_one_of_notMem _ v {u, v} _ le_rfl
      (fun hvz ↦ hz_not (hvz ▸ by simp)) hz_not
  · refine le_trans ?_ (le_sabotageNumber_of_adj hadj₀)
    have hcard_pair : ({u₀, v₀} : Finset V).card = 2 := Finset.card_pair huv₀
    refine card_sub_one_le_sabotageBlockerVal_top_aux (Fintype.card V) v₀ u₀ {u₀, v₀} ∅
      ((⊤ : SimpleGraph V).edgeFinset.erase s(u₀, v₀)) ∅ (by omega)
      (by simp) (by simp) huv₀ (Finset.empty_subset _) (by omega) (by simp) ?_ ?_ ?_
    · intro z u hzu hu_not hmem
      exfalso; apply hmem
      refine Finset.mem_erase.mpr ⟨?_, mem_edgeFinset.mpr ((⊤ : SimpleGraph V).mem_edgeSet.mpr hzu)⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hu_not
    · intro y hy hyv hyu
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hyu
      · exact absurd (Finset.mem_singleton.mp hy') hyv
    · exact fun x hx ↦ False.elim (Finset.notMem_empty x hx)

/-- On a two-element vertex type `V`, `(⊤ : SimpleGraph V)` is isomorphic to `pathGraph 2` and has
sabotage number `2`. -/
theorem sabotageNumber_top_of_card_eq_two {V : Type*} [Fintype V] (h : Fintype.card V = 2) :
    sabotageNumber (⊤ : SimpleGraph V) = 2 := by
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  exact le_antisymm (h ▸ sabotageNumber_le_card (⊤ : SimpleGraph V))
    (two_le_sabotageNumber_of_adj (G := ⊤) huv)

/-- On any finite vertex type `V` with `2 ≤ Fintype.card V`, the complete graph
`(⊤ : SimpleGraph V)` has sabotage number `max 2 (Fintype.card V - 1)`. -/
theorem sabotageNumber_top_of_two_le_card {V : Type*} [Fintype V] (h : 2 ≤ Fintype.card V) :
    sabotageNumber (⊤ : SimpleGraph V) = max 2 (Fintype.card V - 1) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [sabotageNumber_top_of_card_eq_two heq.symm, ← heq]; rfl
  · rw [sabotageNumber_top hlt]; omega

/-- The complete graph `completeGraph (Fin n)` on `n ≥ 3` vertices has sabotage number `n - 1`. -/
theorem sabotageNumber_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    sabotageNumber (completeGraph (Fin n)) = n - 1 := by
  simpa using sabotageNumber_top (V := Fin n) (by simpa using hn)

/-- For all `n ≥ 2`, `completeGraph (Fin n)` has sabotage number `max 2 (n - 1)`. -/
theorem sabotageNumber_completeGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    sabotageNumber (completeGraph (Fin n)) = max 2 (n - 1) := by
  simpa using sabotageNumber_top_of_two_le_card (V := Fin n) (by simpa using hn)

/-- Boundary case $n = 2$: `completeGraph (Fin 2)` has sabotage number `2`. -/
theorem sabotageNumber_completeGraph_two :
    sabotageNumber (completeGraph (Fin 2)) = 2 :=
  sabotageNumber_top_of_card_eq_two (Fintype.card_fin 2)

/-- On two vertices, `sabotageNumber (completeGraph (Fin 2)) = 2 ≠ 2 - 1`. -/
theorem sabotageNumber_completeGraph_two_ne_sub_one :
    sabotageNumber (completeGraph (Fin 2)) ≠ 2 - 1 := by
  rw [sabotageNumber_completeGraph_two]; omega

/-- Every connected finite graph in which every vertex has degree at most `2` is isomorphic either
to `pathGraph (Fintype.card V)` or (with `3 ≤ Fintype.card V`) to
`cycleGraph (Fintype.card V)`. -/
theorem nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
      (3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl ((IsTree.mk hG hacyc).nonempty_iso_pathGraph_of_degree_le_two hdeg)
  · classical
    rw [isAcyclic_iff_forall_not_isCycle] at hacyc
    push Not at hacyc
    obtain ⟨u, p, hp⟩ := hacyc
    have h3 : 3 ≤ p.length := hp.three_le_length
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < p.length)).mpr ⟨u, p, hp, rfl⟩
    obtain ⟨k, hm⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by omega⟩
    let f' : Copy (cycleGraph (k + 3)) G := hm ▸ f
    have hf'_inj : Function.Injective f' := f'.injective
    have hnbhd : ∀ i : Fin (k + 3),
        ((cycleGraph (k + 3)).neighborFinset i).image f' = G.neighborFinset (f' i) := by
      intro i
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        exact (mem_neighborFinset G _ _).mpr
          (f'.toHom.map_adj ((mem_neighborFinset _ i j).mp hj))
      · rw [Finset.card_image_of_injective _ hf'_inj,
          card_neighborFinset_eq_degree (G := cycleGraph (k + 3)),
          cycleGraph_degree_three_le, card_neighborFinset_eq_degree]
        exact hdeg (f' i)
    have hwalk_range : ∀ {x y : V}, G.Walk x y → x ∈ Set.range f' → y ∈ Set.range f' := by
      intro x y q; induction q with
      | nil => exact id
      | @cons a b c hab q ih =>
        rintro ⟨i, rfl⟩
        rcases Finset.mem_image.mp (hnbhd i ▸ (mem_neighborFinset G (f' i) b).mpr hab) with
          ⟨j, _, rfl⟩
        exact ih ⟨j, rfl⟩
    have hf'_bij : Function.Bijective f' :=
      ⟨hf'_inj, fun y ↦ hwalk_range ((hG.preconnected (f' 0) y).some) ⟨0, rfl⟩⟩
    have hcard_eq : k + 3 = Fintype.card V := by simpa using Fintype.card_of_bijective hf'_bij
    let iso : cycleGraph (k + 3) ≃g G :=
      { Equiv.ofBijective f' hf'_bij with
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (f' i) (f' j) ↔ (cycleGraph (k + 3)).Adj i j
          rw [← mem_neighborFinset G (f' i) (f' j), ← hnbhd i]; simp [hf'_inj.eq_iff] }
    exact Or.inr ⟨by omega, ⟨hcard_eq ▸ iso.symm⟩⟩

/-- For a connected finite graph `G` of order at least `2`, `sabotageNumber G = 2` if and only if
`G.maxDegree ≤ 2`. -/
theorem sabotageNumber_eq_two_iff_maxDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    sabotageNumber G = 2 ↔ G.maxDegree ≤ 2 := by
  constructor
  · intro hsab; by_contra hgt
    have : Nonempty V := hG.nonempty
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have := three_le_sabotageNumber_of_three_le_degree (G := G) (v := v) (by omega)
    omega
  · intro hdeg
    apply le_antisymm (sabotageNumber_le_two_of_maxDegree_le_two hdeg)
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hG.preconnected u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact two_le_sabotageNumber_of_adj hadj

/-- The connected finite graphs `G` of order at least `2` with `sabotageNumber G = 2` are
precisely the paths `pathGraph n` ($n \ge 2$) and cycles `cycleGraph n` ($n \ge 3$). -/
theorem sabotageNumber_eq_two_iff_iso_pathGraph_or_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    sabotageNumber G = 2 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  classical
  refine ⟨fun hsab ↦ ?_, fun h ↦ ?_⟩
  · have hmax : G.maxDegree ≤ 2 := (sabotageNumber_eq_two_iff_maxDegree_le_two hG hcard).mp hsab
    exact nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hG
      fun v ↦ (G.degree_le_maxDegree v).trans hmax
  · rcases h with he | ⟨h3, he⟩
    · obtain ⟨e⟩ := he; exact (iso_sabotageNumber_eq e).trans (sabotageNumber_pathGraph hcard)
    · obtain ⟨e⟩ := he; exact (iso_sabotageNumber_eq e).trans (sabotageNumber_cycleGraph h3)

end BasicGraphClasses

/-! ### Lower Sabotage Number -/

section LowerSabotageNumber

/-- The lower sabotage number `lowerSabotageNumber G` ($\mathrm{sab}^-(G)$) of a finite simple
graph `G`: the supremum of `sabotageNumber T` over all spanning trees `T ≤ G` (`T.IsTree`), or `0`
if `G` admits no spanning tree. -/
noncomputable def lowerSabotageNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup (sabotageNumber '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree})

theorem lowerSabotageNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lowerSabotageNumber G = sSup (sabotageNumber '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree}) :=
  rfl

private lemma bddAbove_spanningTree_sabotageNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (sabotageNumber '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree}) :=
  ⟨Fintype.card V, by rintro _ ⟨T, -, rfl⟩; exact sabotageNumber_le_card T⟩

/-- Every spanning tree `T ≤ G` satisfies `sabotageNumber T ≤ lowerSabotageNumber G`. -/
theorem le_lowerSabotageNumber_of_isTree {V : Type*} [Fintype V] {T G : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) :
    sabotageNumber T ≤ lowerSabotageNumber G :=
  le_csSup (bddAbove_spanningTree_sabotageNumber G) ⟨T, ⟨hTG, hT⟩, rfl⟩

/-- Upper-bound characterization of `lowerSabotageNumber G` over all spanning trees `T ≤ G`. -/
theorem lowerSabotageNumber_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {B : ℕ} :
    lowerSabotageNumber G ≤ B ↔ ∀ T ≤ G, T.IsTree → sabotageNumber T ≤ B := by
  refine ⟨fun h T hTG hT ↦ (le_lowerSabotageNumber_of_isTree hTG hT).trans h, fun h ↦ ?_⟩
  rcases ({T : SimpleGraph V | T ≤ G ∧ T.IsTree}).eq_empty_or_nonempty with hempty | hne
  · simp [lowerSabotageNumber, hempty]
  · refine csSup_le (hne.image sabotageNumber) ?_
    rintro _ ⟨T, ⟨hTG, hT⟩, rfl⟩
    exact h T hTG hT

/-- Every connected finite graph `G` possesses a spanning tree `T ≤ G` attaining
`sabotageNumber T = lowerSabotageNumber G`. -/
theorem exists_spanning_tree_sabotageNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ sabotageNumber T = lowerSabotageNumber G := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_spanning_tree
  have hne : (sabotageNumber '' {T : SimpleGraph V | T ≤ G ∧ T.IsTree}).Nonempty :=
    ⟨sabotageNumber T₀, T₀, ⟨hT₀G, hT₀⟩, rfl⟩
  obtain ⟨T, ⟨hTG, hT⟩, heq⟩ := Nat.sSup_mem hne (bddAbove_spanningTree_sabotageNumber G)
  exact ⟨T, hTG, hT, heq⟩

/-- For any connected finite graph `G`, `lowerSabotageNumber G ≤ sabotageNumber G`. -/
theorem lowerSabotageNumber_le_sabotageNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    lowerSabotageNumber G ≤ sabotageNumber G := by
  obtain ⟨T, hTG, _, hTsab⟩ := exists_spanning_tree_sabotageNumber_eq hG
  exact hTsab ▸ sabotageNumber_mono hTG

/-- On any finite tree `T`, the lower sabotage number equals the sabotage number. -/
theorem lowerSabotageNumber_eq_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    lowerSabotageNumber T = sabotageNumber T :=
  le_antisymm (lowerSabotageNumber_le_sabotageNumber hT.connected)
    (le_lowerSabotageNumber_of_isTree le_rfl hT)

private lemma iso_lowerSabotageNumber_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    lowerSabotageNumber H ≤ lowerSabotageNumber G := by
  rw [lowerSabotageNumber_le_iff]; intro T₁ hT₁H hT₁
  let T₂ : SimpleGraph V := T₁.map e.toEmbedding
  have hiso : T₁ ≃g T₂ := Iso.map e.toEquiv T₁
  have hT₂G : T₂ ≤ G := by
    intro a b hab; obtain ⟨-, x, y, hxy, rfl, rfl⟩ := hab; exact e.map_adj_iff.mpr (hT₁H hxy)
  rw [iso_sabotageNumber_eq hiso]
  exact le_lowerSabotageNumber_of_isTree hT₂G (hiso.isTree_iff.mp hT₁)

/-- Graph isomorphisms preserve the lower sabotage number. -/
theorem iso_lowerSabotageNumber_eq {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    lowerSabotageNumber H = lowerSabotageNumber G :=
  le_antisymm (iso_lowerSabotageNumber_le e) (iso_lowerSabotageNumber_le e.symm)

end LowerSabotageNumber

end Papers.arxiv_2606_27120
