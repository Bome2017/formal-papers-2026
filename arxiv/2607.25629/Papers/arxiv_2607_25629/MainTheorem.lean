module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.BaseCases
public import Papers.arxiv_2607_25629.Chaining

/-!
# Characterization of Realizable Edge-Girth Sequences

This module formalizes the characterization of appendable multiplicities (`rem:D-known`,
`prop:d_low_diam`, `eq:mbar`, `prop:d_high_diam`) and the complete recursive characterization of
realizable edge-girth sequences (`thm:main`) from *On the Realizability of Edge-Girth Sequences*
(`arXiv:2607.25629`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.mem_appendableMult_self`,
  `Papers.arxiv_2607_25629.mem_appendableMult_of_ge_ceil`,
  `Papers.arxiv_2607_25629.appendableMult_decomp`: known appendable multiplicities and four-part
  decomposition of `appendableMult S g` (`rem:D-known`).
* `Papers.arxiv_2607_25629.lowerMult`, `Papers.arxiv_2607_25629.upperMult`: lower and upper
  multiplicity thresholds governing appendable multiplicities (`eq:mbar`).
* `Papers.arxiv_2607_25629.appendableMultLt_eq`,
  `Papers.arxiv_2607_25629.finiteRealizable_add_replicate_of_mem_Icc`: characterization of low
  appendable multiplicities (`prop:d_low_diam`).
* `Papers.arxiv_2607_25629.upperMult_le_ceil_sub_one`,
  `Papers.arxiv_2607_25629.appendableMultGt_eq`,
  `Papers.arxiv_2607_25629.appendableMultGt_nonempty`,
  `Papers.arxiv_2607_25629.appendableMult_eq`: characterization of high and full appendable
  multiplicities (`prop:d_high_diam`).
* `Papers.arxiv_2607_25629.realizable_replicate_admissible_iff`,
  `Papers.arxiv_2607_25629.realizable_add_replicate_top_iff`,
  `Papers.arxiv_2607_25629.realizable_add_replicate_nat_iff`,
  `Papers.arxiv_2607_25629.realizable_intermediate_of_mem_Icc`,
  `Papers.arxiv_2607_25629.realizable_iff_characterization`,
  `Papers.arxiv_2607_25629.realizable_iff`: main recursive characterization of realizable
  edge-girth sequences (`thm:main`).

## Source correspondence

Corresponds to `main.tex` `sec:reduction` (`rem:D-known`),
`sec:characterize-D` (`prop:d_low_diam`, `eq:mbar`, `prop:d_high_diam`), and `sec:main`
(`thm:main`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### Known appendable multiplicities (`rem:D-known`) -/

section KnownMultiplicities

/-- For any finitely realizable sequence `S` and `g ≥ 3`, the multiplicity `g` belongs to
`appendableMult S g` (`rem:D-known`). -/
theorem mem_appendableMult_self {S : Multiset ℕ∞} (hS : FiniteRealizable S) {g : ℕ}
    (hg : 3 ≤ g) : g ∈ appendableMult S g := by
  rw [mem_appendableMult_iff]
  exact ⟨by omega, hS.add (finiteRealizable_replicate_self hg)⟩

/-- For any finitely realizable sequence `S`, `g ≥ 3`, and `m ≥ ⌈3g/2⌉`, the multiplicity `m`
belongs to `appendableMult S g` (`rem:D-known`). -/
theorem mem_appendableMult_of_ge_ceil {S : Multiset ℕ∞} (hS : FiniteRealizable S) {g m : ℕ}
    (hg : 3 ≤ g) (hm : (3 * g + 1) / 2 ≤ m) : m ∈ appendableMult S g := by
  rw [mem_appendableMult_iff]
  exact ⟨by omega, hS.add ((finiteRealizable_replicate_iff hg).mpr (.inr (.inr hm)))⟩

/-- Decomposition of `appendableMult S g` into `appendableMultLt S g`, `{g}`,
`appendableMultGt S g`, and `{m | ⌈3g/2⌉ ≤ m}` (`rem:D-known`). -/
theorem appendableMult_decomp {S : Multiset ℕ∞} (hS : FiniteRealizable S) {g : ℕ}
    (hg : 3 ≤ g) :
    appendableMult S g =
      appendableMultLt S g ∪ {g} ∪ appendableMultGt S g ∪
        {m : ℕ | (3 * g + 1) / 2 ≤ m} := by
  ext m
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    mem_appendableMultLt_inter, mem_appendableMultGt_inter]
  constructor
  · intro hm
    have hm_pos : 0 < m := (mem_appendableMult_iff.mp hm).1
    by_cases hlt : m ≤ g - 1
    · exact .inl (.inl (.inl ⟨⟨by omega, hlt⟩, hm⟩))
    · by_cases heq : m = g
      · exact .inl (.inl (.inr heq))
      · by_cases hgt : m ≤ (3 * g + 1) / 2 - 1
        · exact .inl (.inr ⟨⟨by omega, hgt⟩, hm⟩)
        · exact .inr (by omega)
  · rintro (((⟨_, hm⟩ | rfl) | ⟨_, hm⟩) | hm_ge)
    · exact hm
    · exact mem_appendableMult_self hS hg
    · exact hm
    · exact mem_appendableMult_of_ge_ceil hS hg hm_ge

end KnownMultiplicities

/-! ### Multiplicity thresholds (`eq:mbar`) -/

section Thresholds

/-- Lower multiplicity threshold `m̲_S^(g) = max(1, g - d*_S)` (`prop:d_low_diam`, `eq:mbar`). -/
noncomputable def lowerMult (S : Multiset ℕ∞) (g : ℕ) : ℕ :=
  max 1 (g - maxDiam S)

/-- Definitional formula `lowerMult S g = max 1 (g - maxDiam S)` (`eq:mbar`). -/
lemma lowerMult_def (S : Multiset ℕ∞) (g : ℕ) :
    lowerMult S g = max 1 (g - maxDiam S) := by
  rfl

/-- `lowerMult S g` is always at least `1` (`eq:mbar`). -/
@[simp]
lemma one_le_lowerMult (S : Multiset ℕ∞) (g : ℕ) : 1 ≤ lowerMult S g := by
  rw [lowerMult_def]
  exact le_max_left 1 (g - maxDiam S)

/-- `lowerMult S g` is at least `g - maxDiam S` (`eq:mbar`). -/
lemma sub_maxDiam_le_lowerMult (S : Multiset ℕ∞) (g : ℕ) :
    g - maxDiam S ≤ lowerMult S g := by
  rw [lowerMult_def]
  exact le_max_right 1 (g - maxDiam S)

/-- `lowerMult S g ≤ m` holds iff `1 ≤ m` and `g - maxDiam S ≤ m` (`eq:mbar`). -/
@[simp]
lemma lowerMult_le_iff {S : Multiset ℕ∞} {g m : ℕ} :
    lowerMult S g ≤ m ↔ 1 ≤ m ∧ g - maxDiam S ≤ m := by
  rw [lowerMult_def]
  exact max_le_iff

/-- For any non-empty realizable sequence `S` and `g ≥ 2`, `lowerMult S g ≤ g - 1` (`eq:mbar`). -/
lemma lowerMult_le_pred {S : Multiset ℕ∞} (hS : Realizable S) (hne : S ≠ 0) {g : ℕ}
    (hg : 2 ≤ g) : lowerMult S g ≤ g - 1 := by
  have hd : 1 ≤ maxDiam S := one_le_maxDiam hS hne
  rw [lowerMult_def, max_le_iff]
  omega

private lemma four_le_of_maxSeq_lt {S : Multiset ℕ∞} (hS : IsAdmissibleSeq S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) : 4 ≤ g := by
  have h3 : (3 : ℕ∞) < (g : ℕ∞) := (three_le_maxSeq hS hne).trans_lt hg
  exact_mod_cast h3

/-- Corollary of `lowerMult_le_pred` when `maxSeq S < g`. -/
lemma lowerMult_le_pred_of_maxSeq_lt {S : Multiset ℕ∞} (hS : Realizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) : lowerMult S g ≤ g - 1 :=
  lowerMult_le_pred hS hne (by have := four_le_of_maxSeq_lt hS.isAdmissibleSeq hne hg; omega)

/-- Upper multiplicity threshold `m̅_S^(g)` governing high appendable multiplicities
(`eq:mbar`). -/
noncomputable def upperMult (S : Multiset ℕ∞) (g : ℕ) : ℕ :=
  max (g + 1)
    (sInf ((fun k : ℕ => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))) ''
      Set.Icc (lowerMult S g) (g - 1)))

/-- Definitional formula for `upperMult S g` (`eq:mbar`). -/
lemma upperMult_def (S : Multiset ℕ∞) (g : ℕ) :
    upperMult S g =
      max (g + 1)
        (sInf ((fun k : ℕ => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))) ''
          Set.Icc (lowerMult S g) (g - 1))) := by
  rfl

/-- `upperMult S g` is always at least `g + 1` (`eq:mbar`). -/
lemma add_one_le_upperMult (S : Multiset ℕ∞) (g : ℕ) : g + 1 ≤ upperMult S g := by
  rw [upperMult_def]
  exact le_max_left (g + 1) _

/-- `upperMult S g` is strictly greater than `g` (`eq:mbar`). -/
@[simp]
lemma lt_upperMult (S : Multiset ℕ∞) (g : ℕ) : g < upperMult S g :=
  Nat.lt_of_add_one_le (add_one_le_upperMult S g)

/-- When `lowerMult S g ≤ g - 1`, the minimum in `upperMult S g` is attained at some
`k ∈ Set.Icc (lowerMult S g) (g - 1)` (`eq:mbar`). -/
lemma exists_mem_Icc_upperMult_le {S : Multiset ℕ∞} {g : ℕ}
    (hle : lowerMult S g ≤ g - 1) :
    ∃ k ∈ Set.Icc (lowerMult S g) (g - 1),
      upperMult S g =
        max (g + 1) (k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))) := by
  let f : ℕ → ℕ := fun k => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))
  have hne : (f '' Set.Icc (lowerMult S g) (g - 1)).Nonempty :=
    (Set.nonempty_Icc.mpr hle).image f
  obtain ⟨k, hk, hfk⟩ := Nat.sInf_mem hne
  exact ⟨k, hk, by rw [upperMult_def, ← hfk]⟩

/-- Characterization of `upperMult S g ≤ m` when the index interval `Icc (lowerMult S g) (g - 1)`
is non-empty (`eq:mbar`). -/
lemma upperMult_le_iff {S : Multiset ℕ∞} {g m : ℕ} (hle : lowerMult S g ≤ g - 1) :
    upperMult S g ≤ m ↔
      g + 1 ≤ m ∧
        ∃ k ∈ Set.Icc (lowerMult S g) (g - 1),
          k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞)) ≤ m := by
  let f : ℕ → ℕ := fun k => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))
  rw [upperMult_def, max_le_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hinf
    obtain ⟨k, hk, hfk⟩ := Nat.sInf_mem ((Set.nonempty_Icc.mpr hle).image f)
    exact ⟨k, hk, hfk.trans_le hinf⟩
  · rintro ⟨k, hk, hkm⟩
    exact (Nat.sInf_le (Set.mem_image_of_mem f hk)).trans hkm

/-- Dual characterization `m ≤ upperMult S g` when `lowerMult S g ≤ g - 1` (`eq:mbar`). -/
lemma le_upperMult_iff {S : Multiset ℕ∞} {g m : ℕ} (hle : lowerMult S g ≤ g - 1) :
    m ≤ upperMult S g ↔
      m ≤ g + 1 ∨
        ∀ k ∈ Set.Icc (lowerMult S g) (g - 1),
          m ≤ k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞)) := by
  let f : ℕ → ℕ := fun k => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))
  rw [upperMult_def, le_max_iff]
  refine or_congr_right ?_
  constructor
  · intro hm k hk
    exact hm.trans (Nat.sInf_le (Set.mem_image_of_mem f hk))
  · intro hall
    obtain ⟨k, hk, hfk⟩ := Nat.sInf_mem ((Set.nonempty_Icc.mpr hle).image f)
    exact (hall k hk).trans_eq hfk

end Thresholds

/-! ### Private graph and multiset helpers for `prop:d_low_diam` and `prop:d_high_diam` -/

section PrivateHelpers

/-- In any connected simple graph `G`, for every `d ≤ G.diam`, there exist vertices
`v, v'` at distance `d` along a diameter-realizing shortest path. -/
private lemma exists_verts_dist_eq_of_le_diam {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hd : d ≤ G.diam) :
    ∃ v v' : V, G.dist v v' = d := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, w, huw⟩ := G.exists_dist_eq_diam
  obtain ⟨p, _, hplen⟩ := hconn.exists_path_of_dist u w
  have hd_len : d ≤ p.length := by omega
  refine ⟨u, p.getVert d, le_antisymm ?_ ?_⟩
  · have htake_len : (p.take d).length = d := by
      rw [Walk.take_length]
      omega
    exact (dist_le (p.take d)).trans_eq htake_len
  · obtain ⟨q, _, hqlen⟩ := hconn.exists_path_of_dist u (p.getVert d)
    have hdrop_len : (p.drop d).length = p.length - d := Walk.drop_length p d
    have htot := dist_le (q.append (p.drop d))
    rw [Walk.length_append, hqlen, hdrop_len, huw] at htot
    omega

/-- Decomposition of the edge set of a realization `G` of `S + replicate m g` (`maxSeq S < g`,
`1 ≤ m`) into `F := {e ∈ E(G) | edgeGirth G e = g}` and `E(G) \ F`. -/
private lemma max_edges_filter_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Multiset ℕ∞} {g m : ℕ}
    (hseq : edgeGirthSeq G = S + Multiset.replicate m (g : ℕ∞))
    (hg : maxSeq S < (g : ℕ∞)) (hm : 1 ≤ m) :
    let F := G.edgeFinset.filter (fun e => edgeGirth G e = (g : ℕ∞))
    F.card = m ∧
      (G.edgeFinset \ F).val.map (edgeGirth G) = S ∧
      (∀ e ∈ F, edgeGirth G e = (g : ℕ∞)) ∧
      (∀ e ∈ G.edgeFinset \ F, ∃ (u : V) (C : G.Walk u u),
        C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth G e ∧
          ∀ f ∈ C.edges, f ∉ F) := by
  intro F
  have hF_sub : F ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞) :=
    fun e he => (Finset.mem_filter.mp he).2
  have hdisj : Disjoint (G.edgeFinset \ F) F := Finset.sdiff_disjoint
  have hunion : (G.edgeFinset \ F) ∪ F = G.edgeFinset := Finset.sdiff_union_of_subset hF_sub
  have hmap_F : F.val.map (edgeGirth G) = Multiset.replicate F.card (g : ℕ∞) := by
    have hcongr : F.val.map (edgeGirth G) = F.val.map (fun _ => (g : ℕ∞)) :=
      Multiset.map_congr rfl fun e he => hF_girth e he
    rw [hcongr, Multiset.map_const', Finset.card_val]
  have hsplit :
      (G.edgeFinset \ F).val.map (edgeGirth G) + Multiset.replicate F.card (g : ℕ∞) =
        S + Multiset.replicate m (g : ℕ∞) := by
    rw [← hmap_F, ← Multiset.map_add, ← Finset.disjUnion_val _ _ hdisj,
      Finset.disjUnion_eq_union _ _ hdisj, hunion, ← edgeGirthSeq_eq_map G, hseq]
  have hnot_S : (g : ℕ∞) ∉ S := fun hmem => (lt_of_le_of_lt (le_maxSeq hmem) hg).ne rfl
  have hnot_rem : (g : ℕ∞) ∉ (G.edgeFinset \ F).val.map (edgeGirth G) := by
    intro hmem
    obtain ⟨e, he, heg⟩ := Multiset.mem_map.mp hmem
    have he' : e ∈ G.edgeFinset ∧ e ∉ F := Finset.mem_sdiff.mp he
    exact he'.2 (Finset.mem_filter.mpr ⟨he'.1, heg⟩)
  have hcard_F : F.card = m := by
    have hcnt := congrArg (Multiset.count (g : ℕ∞)) hsplit
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_zero.mpr hnot_rem, Multiset.count_eq_zero.mpr hnot_S,
      Multiset.count_replicate_self, Multiset.count_replicate_self, zero_add, zero_add] at hcnt
    exact hcnt
  have hrem_eq : (G.edgeFinset \ F).val.map (edgeGirth G) = S := by
    rw [hcard_F] at hsplit
    exact add_right_cancel hsplit
  have hmax_G : maxSeq (edgeGirthSeq G) = (g : ℕ∞) := by
    rw [hseq, maxSeq_add, maxSeq_replicate (by omega : 0 < m) (g : ℕ∞)]
    exact max_eq_right hg.le
  refine ⟨hcard_F, hrem_eq, hF_girth, ?_⟩
  intro e he
  obtain ⟨he_in, he_notF⟩ := Finset.mem_sdiff.mp he
  have he_set : e ∈ G.edgeSet := mem_edgeFinset.mp he_in
  have he_ne_g : edgeGirth G e ≠ (g : ℕ∞) :=
    fun h => he_notF (Finset.mem_filter.mpr ⟨he_in, h⟩)
  have he_le_g : edgeGirth G e ≤ (g : ℕ∞) := hmax_G ▸ edgeGirth_le_maxSeq he_set
  have he_lt_g : edgeGirth G e < (g : ℕ∞) := lt_of_le_of_ne he_le_g he_ne_g
  obtain ⟨u, C, hC, heC, hlen⟩ := exists_isCycle_edgeGirth_eq he_lt_g.ne_top
  refine ⟨u, C, hC, heC, hlen, ?_⟩
  have hdisj_max := realizing_cycle_disjoint_max_edges he_set
    (fun hm_set => he_ne_g (hm_set.2.trans hmax_G)) hC hlen
  intro f hf hfF
  apply hdisj_max f hf
  exact ⟨mem_edgeFinset.mp (hF_sub hfF), (hF_girth f hfF).trans hmax_G.symm⟩

/-- Lifting a cycle of `G` avoiding `S_del` to a cycle in `G.deleteEdges S_del` with the same
length and edge list. -/
private lemma lift_cycle_to_deleteEdges {V : Type*} {G : SimpleGraph V}
    (S_del : Set (Sym2 V)) {u : V} {C : G.Walk u u} (hC : C.IsCycle)
    (hdisj : ∀ f ∈ C.edges, f ∉ S_del) :
    ∃ C' : (G.deleteEdges S_del).Walk u u,
      C'.IsCycle ∧ C'.length = C.length ∧ C'.edges = C.edges := by
  let C' : (G.deleteEdges S_del).Walk u u := C.toDeleteEdges S_del hdisj
  have hmap : C'.mapLe (G.deleteEdges_le S_del) = C := Walk.mapLe_toDeleteEdges_eq S_del hdisj
  refine ⟨C', Walk.IsCycle.toDeleteEdges G S_del hC hdisj, ?_, ?_⟩
  · rw [← Walk.length_mapLe (G.deleteEdges_le S_del), hmap]
  · rw [← Walk.edges_mapLe_eq_edges (G.deleteEdges_le S_del), hmap]

/-- For a nodup list `L` and finset `F`, the length of `L.filter (· ∈ F)` equals
`(F ∩ L.toFinset).card`. -/
private lemma filter_mem_length_eq_card_inter {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (F : Finset α) :
    (L.filter (· ∈ F)).length = (F ∩ L.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp [and_comm]

/-- If every element of `L` fails to be excluded by `(L.filter p).length < L.length`, then all
elements of `L` satisfy `p`. -/
private lemma mem_of_filter_length_ge {α : Type*} {L : List α} (p : α → Bool)
    (hlen : L.length ≤ (L.filter p).length) : ∀ x ∈ L, p x = true := by
  have heq : L.filter p = L := by
    rw [List.filter_eq_self]
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hx, hpx⟩ := hnot
    have hlt : (L.filter p).length < L.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simpa using hpx⟩
    omega
  intro x hx
  rw [← heq, List.mem_filter] at hx
  exact hx.2

end PrivateHelpers

/-! ### Low appendable multiplicities (`prop:d_low_diam`) -/

section LowMultiplicities

/-- Characterization of `appendableMultLt S g` (`prop:d_low_diam`): for a non-empty finitely
realizable sequence `S` and `g > maxSeq S`,
`appendableMultLt S g = Set.Icc (lowerMult S g) (g - 1)`. -/
theorem appendableMultLt_eq {S : Multiset ℕ∞} (hS : FiniteRealizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) :
    appendableMultLt S g = Set.Icc (lowerMult S g) (g - 1) := by
  have hg4 : 4 ≤ g := four_le_of_maxSeq_lt hS.isFiniteAdmissibleSeq.isAdmissibleSeq hne hg
  ext m
  rw [mem_appendableMultLt_iff, Set.mem_Icc, lowerMult_le_iff]
  constructor
  · rintro ⟨hm1, hmg, hFR⟩
    refine ⟨⟨hm1, ?_⟩, hmg⟩
    classical
    obtain ⟨n, G, _, hseq⟩ := hFR.realizable
    have : Fintype G.edgeSet := Fintype.ofFinite _
    set F := G.edgeFinset.filter (fun e => edgeGirth G e = (g : ℕ∞))
    obtain ⟨hcard_F, hrem_eq, hF_girth, havoid⟩ := max_edges_filter_props hseq hg hm1
    change F.card = m at hcard_F
    change (G.edgeFinset \ F).val.map (edgeGirth G) = S at hrem_eq
    change ∀ e ∈ F, edgeGirth G e = (g : ℕ∞) at hF_girth
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hcard_F]; exact hm1 : 0 < F.card)
    have he₀_g : edgeGirth G e₀ = (g : ℕ∞) := hF_girth e₀ he₀
    obtain ⟨u₀, C, hC, he₀C, hlen⟩ :=
      exists_isCycle_edgeGirth_eq (by rw [he₀_g]; exact ENat.natCast_ne_top g)
    have hClen : C.length = g := Nat.cast_injective (hlen.trans he₀_g)
    have ha1 : 1 ≤ (C.edges.filter (· ∈ F)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he₀C, decide_eq_true he₀⟩)
    have ha_le_m : (C.edges.filter (· ∈ F)).length ≤ m := by
      rw [filter_mem_length_eq_card_inter hC.edges_nodup F, ← hcard_F]
      exact Finset.card_le_card Finset.inter_subset_left
    have hchain := chaining_maxDiam (F := F) hF_girth havoid hC hClen ha1 (ha_le_m.trans hmg)
    rw [hrem_eq] at hchain
    omega
  · rintro ⟨⟨hm1, hdiam_le⟩, hmg⟩
    refine ⟨hm1, hmg, ?_⟩
    obtain ⟨n, G, hconn, hseq, hdiam⟩ := maxDiam_attained hS.realizable
    have hdist_le : g - m ≤ G.diam := by omega
    obtain ⟨v, v', hdist⟩ := exists_verts_dist_eq_of_le_diam hconn hdist_le
    exact finiteRealizable_add_replicate_of_dist hconn hseq hne hS.isFiniteAdmissibleSeq
      hg.le hm1 (by omega) hdist

/-- Intermediate sequences `S + replicate k g` for `lowerMult S g ≤ k ≤ g - 1` are finitely
realizable (`prop:d_low_diam`). -/
theorem finiteRealizable_add_replicate_of_mem_Icc {S : Multiset ℕ∞} (hS : FiniteRealizable S)
    (hne : S ≠ 0) {g k : ℕ} (hg : maxSeq S < (g : ℕ∞))
    (hk : k ∈ Set.Icc (lowerMult S g) (g - 1)) :
    FiniteRealizable (S + Multiset.replicate k (g : ℕ∞)) := by
  rw [← appendableMultLt_eq hS hne hg, mem_appendableMultLt_iff] at hk
  exact hk.2.2

end LowMultiplicities

/-! ### High appendable multiplicities (`prop:d_high_diam`) -/

section HighMultiplicities

/-- The upper threshold `upperMult S g` never exceeds `⌈3g/2⌉ - 1`, ensuring that the high
multiplicity interval is non-empty (`prop:d_high_diam`). -/
theorem upperMult_le_ceil_sub_one {S : Multiset ℕ∞} (hS : FiniteRealizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) :
    upperMult S g ≤ (3 * g + 1) / 2 - 1 := by
  have hg4 : 4 ≤ g := four_le_of_maxSeq_lt hS.isFiniteAdmissibleSeq.isAdmissibleSeq hne hg
  have hlow_le : lowerMult S g ≤ g - 1 := lowerMult_le_pred_of_maxSeq_lt hS.realizable hne hg
  rw [upperMult_def, max_le_iff]
  refine ⟨by omega, ?_⟩
  let k₀ := lowerMult S g
  have hk₀_mem : k₀ ∈ Set.Icc (lowerMult S g) (g - 1) := ⟨le_rfl, hlow_le⟩
  have hFR₀ : FiniteRealizable (S + Multiset.replicate k₀ (g : ℕ∞)) :=
    finiteRealizable_add_replicate_of_mem_Icc hS hne hg hk₀_mem
  classical
  obtain ⟨n, G, hconn, hseq⟩ := hFR₀.realizable
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Nonempty (Fin n) := hconn.nonempty
  have hk₀_pos : 1 ≤ k₀ := one_le_lowerMult S g
  have hg_mem : (g : ℕ∞) ∈ edgeGirthSeq G := by
    rw [hseq, Multiset.mem_add]
    exact .inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  rw [edgeGirthSeq_eq_map G, Multiset.mem_map] at hg_mem
  obtain ⟨e, _, heg⟩ := hg_mem
  obtain ⟨u, C, hC, heC, hlen⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [heg]; exact ENat.natCast_ne_top g)
  have hClen : C.length = g := Nat.cast_injective (hlen.trans heg)
  obtain ⟨v₁, _, v₂, _, _, hdist⟩ :=
    exists_dist_eq_of_realizing_cycle hC heC hlen (k := g / 2) (by omega) (by rw [hClen])
  have hhalf_le_diam : g / 2 ≤ maxDiam (S + Multiset.replicate k₀ (g : ℕ∞)) := by
    calc g / 2 = G.dist v₁ v₂ := hdist.symm
      _ ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
      _ ≤ maxDiam (S + Multiset.replicate k₀ (g : ℕ∞)) := diam_le_maxDiam hconn hseq
  have hinf_le :
      sInf ((fun k : ℕ => k + g - maxDiam (S + Multiset.replicate k (g : ℕ∞))) ''
        Set.Icc (lowerMult S g) (g - 1)) ≤
        k₀ + g - maxDiam (S + Multiset.replicate k₀ (g : ℕ∞)) :=
    Nat.sInf_le ⟨k₀, hk₀_mem, rfl⟩
  omega

private lemma finset_sdiff_rem_sdiff_eq {α : Type*} [DecidableEq α] {A F E₁ E₂ : Finset α}
    (hFA : F ⊆ A) :
    (A \ (F \ (E₁ ∪ E₂))) \ ((F ∩ E₂) \ E₁) = (A \ F) ∪ (F ∩ E₁) := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  by_cases heF : e ∈ F
  · have heA : e ∈ A := hFA heF
    by_cases he1 : e ∈ E₁
    · simp [heF, heA, he1]
    · by_cases he2 : e ∈ E₂ <;> simp [heF, heA, he1, he2]
  · simp [heF]

/-- Step 1 (`A first cycle`) of `prop:d_high_diam`: when `g + 1 ≤ m ≤ ⌈3g/2⌉ - 1`, some realizing
`g`-cycle of an edge in `F` uses at most `g - 1` edges of `F`. -/
private lemma exists_first_cycle_le_pred {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} {g m : ℕ} (hg4 : 4 ≤ g)
    (hmg1 : g + 1 ≤ m) (hm_ceil : m ≤ (3 * g + 1) / 2 - 1)
    (hcard_F : F.card = m) (hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞)) :
    ∃ (u₁ : V) (C₁ : G.Walk u₁ u₁),
      C₁.IsCycle ∧ C₁.length = g ∧
        1 ≤ (C₁.edges.filter (· ∈ F)).length ∧
        (C₁.edges.filter (· ∈ F)).length ≤ g - 1 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have he₁_g : edgeGirth G e₁ = (g : ℕ∞) := hF_girth e₁ he₁
  obtain ⟨u₁, C₁, hC₁, he₁C₁, hlen₁⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [he₁_g]; exact ENat.natCast_ne_top g)
  have hC₁_len : C₁.length = g := Nat.cast_injective (hlen₁.trans he₁_g)
  have ha₁_pos : 1 ≤ (C₁.edges.filter (· ∈ F)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨he₁C₁, decide_eq_true he₁⟩)
  have ha₁_gt : g - 1 < (C₁.edges.filter (· ∈ F)).length := hnone u₁ C₁ hC₁ hC₁_len ha₁_pos
  have hC₁_all : C₁.edges.toFinset ⊆ F := by
    intro x hx
    exact of_decide_eq_true (mem_of_filter_length_ge (fun e => decide (e ∈ F))
      (by rw [Walk.length_edges, hC₁_len]; omega) x (List.mem_toFinset.mp hx))
  have hC₁_card : C₁.edges.toFinset.card = g := by
    rw [List.toFinset_card_of_nodup hC₁.edges_nodup, Walk.length_edges, hC₁_len]
  have hex_f₂ : ∃ f₂ ∈ F, f₂ ∉ C₁.edges.toFinset := by
    by_contra hsub
    push Not at hsub
    have hle := Finset.card_le_card hsub
    rw [hcard_F, hC₁_card] at hle
    omega
  obtain ⟨f₂, hf₂F, hf₂_not⟩ := hex_f₂
  have hf₂_not_edges : f₂ ∉ C₁.edges := fun h => hf₂_not (List.mem_toFinset.mpr h)
  have hf₂_g : edgeGirth G f₂ = (g : ℕ∞) := hF_girth f₂ hf₂F
  obtain ⟨u₂, C₂, hC₂, hf₂C₂, hlen₂⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [hf₂_g]; exact ENat.natCast_ne_top g)
  have hC₂_len : C₂.length = g := Nat.cast_injective (hlen₂.trans hf₂_g)
  have ha₂_pos : 1 ≤ (C₂.edges.filter (· ∈ F)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₂C₂, decide_eq_true hf₂F⟩)
  have ha₂_gt : g - 1 < (C₂.edges.filter (· ∈ F)).length := hnone u₂ C₂ hC₂ hC₂_len ha₂_pos
  have hC₂_all : C₂.edges.toFinset ⊆ F := by
    intro x hx
    exact of_decide_eq_true (mem_of_filter_length_ge (fun e => decide (e ∈ F))
      (by rw [Walk.length_edges, hC₂_len]; omega) x (List.mem_toFinset.mp hx))
  have hC₂_card : C₂.edges.toFinset.card = g := by
    rw [List.toFinset_card_of_nodup hC₂.edges_nodup, Walk.length_edges, hC₂_len]
  have hoverlap : (C₁.edges.toFinset ∩ C₂.edges.toFinset).card ≤ g / 2 :=
    card_inter_edges_le_half_of_realizing hC₁ hC₂ hC₁_len hC₂_len hf₂C₂ hf₂_not_edges hf₂_g
  have hunion_le : (C₁.edges.toFinset ∪ C₂.edges.toFinset).card ≤ m := by
    rw [← hcard_F]
    exact Finset.card_le_card (Finset.union_subset hC₁_all hC₂_all)
  have hinc_exc := Finset.card_union_add_card_inter C₁.edges.toFinset C₂.edges.toFinset
  rw [hC₁_card, hC₂_card] at hinc_exc
  omega

/-- Necessity (`⊆`) of `prop:d_high_diam`: any `m ∈ appendableMultGt S g` is at least
`upperMult S g`. -/
private lemma upperMult_le_of_mem_appendableMultGt {S : Multiset ℕ∞} (hS : FiniteRealizable S)
    (hne : S ≠ 0) {g m : ℕ} (hg : maxSeq S < (g : ℕ∞)) (hmg1 : g + 1 ≤ m)
    (hm_ceil : m ≤ (3 * g + 1) / 2 - 1)
    (hFR : FiniteRealizable (S + Multiset.replicate m (g : ℕ∞))) :
    upperMult S g ≤ m := by
  have hg4 : 4 ≤ g := four_le_of_maxSeq_lt hS.isFiniteAdmissibleSeq.isAdmissibleSeq hne hg
  have hlow_le : lowerMult S g ≤ g - 1 := lowerMult_le_pred_of_maxSeq_lt hS.realizable hne hg
  rw [upperMult_le_iff hlow_le]
  refine ⟨hmg1, ?_⟩
  classical
  obtain ⟨n, G, hconn, hseq⟩ := hFR.realizable
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Nonempty (Fin n) := hconn.nonempty
  set F := G.edgeFinset.filter (fun e => edgeGirth G e = (g : ℕ∞))
  obtain ⟨hcard_F, hrem_eq, hF_girth, havoid⟩ :=
    max_edges_filter_props hseq hg (by omega : 1 ≤ m)
  change F.card = m at hcard_F
  change (G.edgeFinset \ F).val.map (edgeGirth G) = S at hrem_eq
  change ∀ e ∈ F, edgeGirth G e = (g : ℕ∞) at hF_girth
  have hF_sub : F ⊆ G.edgeFinset := Finset.filter_subset _ _
  obtain ⟨u₁, C₁, hC₁, hC₁_len, ha1, hag⟩ :=
    exists_first_cycle_le_pred hg4 hmg1 hm_ceil hcard_F hF_girth
  set a := (C₁.edges.filter (· ∈ F)).length
  have hchain₁ := chaining_maxDiam (F := F) hF_girth havoid hC₁ hC₁_len ha1 hag
  rw [hrem_eq] at hchain₁
  change g - a ≤ maxDiam S at hchain₁
  have ha_Icc : a ∈ Set.Icc (lowerMult S g) (g - 1) := by
    rw [Set.mem_Icc, lowerMult_le_iff]
    exact ⟨⟨ha1, by omega⟩, hag⟩
  let E₁ : Finset (Sym2 (Fin n)) := C₁.edges.toFinset
  have hFE₁_card : (F ∩ E₁).card = a :=
    (filter_mem_length_eq_card_inter hC₁.edges_nodup F).symm
  have hex_f₂ : ∃ f₂ ∈ F, f₂ ∉ E₁ := by
    by_contra hsub
    push Not at hsub
    have hle := Finset.card_le_card (fun x hx => Finset.mem_inter.mpr ⟨hx, hsub x hx⟩)
    rw [hcard_F, hFE₁_card] at hle
    omega
  obtain ⟨f₂, hf₂F, hf₂_notE₁⟩ := hex_f₂
  have hf₂_g : edgeGirth G f₂ = (g : ℕ∞) := hF_girth f₂ hf₂F
  obtain ⟨u₂, C₂, hC₂, hf₂C₂, hlen₂⟩ :=
    exists_isCycle_edgeGirth_eq (by rw [hf₂_g]; exact ENat.natCast_ne_top g)
  have hC₂_len : C₂.length = g := Nat.cast_injective (hlen₂.trans hf₂_g)
  let E₂ : Finset (Sym2 (Fin n)) := C₂.edges.toFinset
  have hE₂_card : E₂.card = g := by
    rw [List.toFinset_card_of_nodup hC₂.edges_nodup, Walk.length_edges, hC₂_len]
  let F' : Finset (Sym2 (Fin n)) := (F ∩ E₂) \ E₁
  set b := F'.card
  have hb1 : 1 ≤ b := Finset.card_pos.mpr
    ⟨f₂, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hf₂F, List.mem_toFinset.mpr hf₂C₂⟩,
      hf₂_notE₁⟩⟩
  have hb_le_g : b ≤ g := by
    rw [← hE₂_card]
    exact Finset.card_le_card (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have hdisj_2 : Disjoint (F ∩ E₁) F' := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he2).2 (Finset.mem_inter.mp he1).2
  have hab_le_m : a + b ≤ m := by
    have hsub_F : (F ∩ E₁) ∪ F' ⊆ F :=
      Finset.union_subset Finset.inter_subset_left
        (Finset.sdiff_subset.trans Finset.inter_subset_left)
    have hle := Finset.card_le_card hsub_F
    rw [Finset.card_union_of_disjoint hdisj_2, hFE₁_card, hcard_F] at hle
    exact hle
  let F_rem : Finset (Sym2 (Fin n)) := F \ (E₁ ∪ E₂)
  let H₀ : SimpleGraph (Fin n) := G.deleteEdges (F_rem : Set (Sym2 (Fin n)))
  have : Fintype H₀.edgeSet := Fintype.ofFinite _
  have hC₁_disj_rem : ∀ f ∈ C₁.edges, f ∉ (F_rem : Set (Sym2 (Fin n))) := fun f hf hf_rem =>
    (Finset.mem_sdiff.mp hf_rem).2 (Finset.mem_union_left E₂ (List.mem_toFinset.mpr hf))
  have hC₂_disj_rem : ∀ f ∈ C₂.edges, f ∉ (F_rem : Set (Sym2 (Fin n))) := fun f hf hf_rem =>
    (Finset.mem_sdiff.mp hf_rem).2 (Finset.mem_union_right E₁ (List.mem_toFinset.mpr hf))
  have hpres_H₀ : ∀ e ∈ G.edgeFinset \ F_rem, edgeGirth H₀ e = edgeGirth G e := by
    intro e he
    obtain ⟨he_G, he_not_rem⟩ := Finset.mem_sdiff.mp he
    by_cases heF : e ∈ F
    · have he_union : e ∈ E₁ ∪ E₂ := by
        by_contra hnot_u
        exact he_not_rem (Finset.mem_sdiff.mpr ⟨heF, hnot_u⟩)
      rcases Finset.mem_union.mp he_union with he₁ | he₂
      · exact edgeGirth_deleteEdges_eq_of_disjoint
          ⟨u₁, C₁, hC₁, List.mem_toFinset.mp he₁, by rw [hC₁_len, hF_girth e heF], hC₁_disj_rem⟩
      · exact edgeGirth_deleteEdges_eq_of_disjoint
          ⟨u₂, C₂, hC₂, List.mem_toFinset.mp he₂, by rw [hC₂_len, hF_girth e heF], hC₂_disj_rem⟩
    · obtain ⟨u, C, hC, heC, hlen, hdisj_F⟩ := havoid e (Finset.mem_sdiff.mpr ⟨he_G, heF⟩)
      exact edgeGirth_deleteEdges_eq_of_disjoint
        ⟨u, C, hC, heC, hlen, fun f hf hf_rem => hdisj_F f hf (Finset.sdiff_subset hf_rem)⟩
  have hgb_le : g - b ≤ maxDiam (S + Multiset.replicate a (g : ℕ∞)) := by
    rcases eq_or_lt_of_le hb_le_g with hb_eq | hb_lt
    · simp [hb_eq]
    · obtain ⟨C₁', hC₁', hC₁'_len, hC₁'_edges⟩ :=
        lift_cycle_to_deleteEdges (F_rem : Set (Sym2 (Fin n))) hC₁ hC₁_disj_rem
      obtain ⟨C₂', hC₂', hC₂'_len, hC₂'_edges⟩ :=
        lift_cycle_to_deleteEdges (F_rem : Set (Sym2 (Fin n))) hC₂ hC₂_disj_rem
      have hF'_girth : ∀ e ∈ F', edgeGirth H₀ e = (g : ℕ∞) := by
        intro e he
        have heF : e ∈ F := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).1
        have heE₂ : e ∈ E₂ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).2
        have he_not_rem : e ∉ F_rem := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right E₁ heE₂)
        rw [hpres_H₀ e (Finset.mem_sdiff.mpr ⟨hF_sub heF, he_not_rem⟩), hF_girth e heF]
      have havoid' : ∀ e ∈ H₀.edgeFinset \ F', ∃ (u : Fin n) (C : H₀.Walk u u),
          C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth H₀ e ∧
            ∀ f ∈ C.edges, f ∉ F' := by
        intro e he
        rw [edgeFinset_deleteEdges] at he
        obtain ⟨he_H₀, he_notF'⟩ := Finset.mem_sdiff.mp he
        obtain ⟨he_G, he_not_rem⟩ := Finset.mem_sdiff.mp he_H₀
        have heg_eq : edgeGirth H₀ e = edgeGirth G e := hpres_H₀ e he_H₀
        by_cases heF : e ∈ F
        · have heE₁ : e ∈ E₁ := by
            by_cases h1 : e ∈ E₁
            · exact h1
            · have he_union : e ∈ E₁ ∪ E₂ := by
                by_contra hnu
                exact he_not_rem (Finset.mem_sdiff.mpr ⟨heF, hnu⟩)
              rcases Finset.mem_union.mp he_union with h1' | h2
              · exact h1'
              · exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨heF, h2⟩, h1⟩) he_notF'
          refine ⟨u₁, C₁', hC₁', hC₁'_edges ▸ List.mem_toFinset.mp heE₁, ?_, ?_⟩
          · rw [hC₁'_len, hC₁_len, heg_eq, hF_girth e heF]
          · intro f hf hfF'
            rw [hC₁'_edges] at hf
            exact (Finset.mem_sdiff.mp hfF').2 (List.mem_toFinset.mpr hf)
        · obtain ⟨u, C, hC, heC, hlen, hdisj_F⟩ := havoid e (Finset.mem_sdiff.mpr ⟨he_G, heF⟩)
          obtain ⟨C', hC', hC'_len, hC'_edges⟩ :=
            lift_cycle_to_deleteEdges (F_rem : Set (Sym2 (Fin n))) hC
              (fun f hf hrem => hdisj_F f hf (Finset.sdiff_subset hrem))
          refine ⟨u, C', hC', hC'_edges ▸ heC, ?_, ?_⟩
          · rw [hC'_len, hlen, heg_eq]
          · intro f hf hfF'
            rw [hC'_edges] at hf
            exact hdisj_F f hf (Finset.mem_inter.mp (Finset.mem_sdiff.mp hfF').1).1
      have hC₂'_filter : (C₂'.edges.filter (· ∈ F')).length = b := by
        rw [hC₂'_edges, filter_mem_length_eq_card_inter hC₂.edges_nodup F']
        exact congrArg Finset.card
          (Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans Finset.inter_subset_right))
      have hrem_H₀ :
          (H₀.edgeFinset \ F').val.map (edgeGirth H₀) =
            S + Multiset.replicate a (g : ℕ∞) := by
        have hsdiff_eq : H₀.edgeFinset \ F' = (G.edgeFinset \ F) ∪ (F ∩ E₁) := by
          rw [edgeFinset_deleteEdges]
          exact finset_sdiff_rem_sdiff_eq hF_sub
        have hdisj_s : Disjoint (G.edgeFinset \ F) (F ∩ E₁) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_inter.mp he2).1
        have hcongr_H₀ :
            (H₀.edgeFinset \ F').val.map (edgeGirth H₀) =
              (H₀.edgeFinset \ F').val.map (edgeGirth G) := by
          refine Multiset.map_congr rfl fun e he => hpres_H₀ e ?_
          rw [← edgeFinset_deleteEdges]
          exact (Finset.mem_sdiff.mp he).1
        have hmap_FE₁ :
            (F ∩ E₁).val.map (edgeGirth G) = Multiset.replicate a (g : ℕ∞) := by
          have hc : (F ∩ E₁).val.map (edgeGirth G) = (F ∩ E₁).val.map (fun _ => (g : ℕ∞)) :=
            Multiset.map_congr rfl fun e he => hF_girth e (Finset.mem_inter.mp he).1
          rw [hc, Multiset.map_const', Finset.card_val, hFE₁_card]
        rw [hcongr_H₀, hsdiff_eq, ← Finset.disjUnion_eq_union _ _ hdisj_s,
          Finset.disjUnion_val, Multiset.map_add, hrem_eq, hmap_FE₁]
      have hchain₂ := chaining_maxDiam hF'_girth havoid' hC₂' (hC₂'_len.trans hC₂_len)
        (by rw [hC₂'_filter]; exact hb1) (by rw [hC₂'_filter]; omega)
      rwa [hC₂'_filter, hrem_H₀] at hchain₂
  exact ⟨a, ha_Icc, by omega⟩

/-- Sufficiency (`⊇`) of `prop:d_high_diam`: every `m ∈ Set.Icc (upperMult S g) (⌈3g/2⌉ - 1)`
belongs to `appendableMultGt S g`. -/
private lemma mem_appendableMultGt_of_mem_Icc {S : Multiset ℕ∞} (hS : FiniteRealizable S)
    (hne : S ≠ 0) {g m : ℕ} (hg : maxSeq S < (g : ℕ∞))
    (hm_up : upperMult S g ≤ m) (hm_ceil : m ≤ (3 * g + 1) / 2 - 1) :
    g + 1 ≤ m ∧ m ≤ (3 * g + 1) / 2 - 1 ∧
      FiniteRealizable (S + Multiset.replicate m (g : ℕ∞)) := by
  have hg4 : 4 ≤ g := four_le_of_maxSeq_lt hS.isFiniteAdmissibleSeq.isAdmissibleSeq hne hg
  have hlow_le : lowerMult S g ≤ g - 1 := lowerMult_le_pred_of_maxSeq_lt hS.realizable hne hg
  rw [upperMult_le_iff hlow_le] at hm_up
  obtain ⟨hmg1, k, hk_Icc, hkm⟩ := hm_up
  refine ⟨hmg1, hm_ceil, ?_⟩
  obtain ⟨hk_lo, hk_hi⟩ := Set.mem_Icc.mp hk_Icc
  let m' := m - k
  have hm'_ge2 : 2 ≤ m' := by omega
  have hkm_sum : k + m' = m := by omega
  rcases le_or_gt m' g with hm'_le | hm'_gt
  · set S_k := S + Multiset.replicate k (g : ℕ∞)
    have hFR_k : FiniteRealizable S_k :=
      finiteRealizable_add_replicate_of_mem_Icc hS hne hg hk_Icc
    have hSk_ne : S_k ≠ 0 := fun h0 => hne (add_eq_zero.mp h0).1
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (one_le_lowerMult S g |>.trans hk_lo)
    have hmax_Sk : maxSeq S_k ≤ (g : ℕ∞) := by
      rw [maxSeq_add, maxSeq_replicate hk_pos (g : ℕ∞), max_le_iff]
      exact ⟨hg.le, le_rfl⟩
    obtain ⟨n, G, hconn, hseq, hdiam⟩ := maxDiam_attained hFR_k.realizable
    change k + g - maxDiam S_k ≤ m at hkm
    have hdist_le : g - m' ≤ G.diam := by omega
    obtain ⟨v, v', hdist⟩ := exists_verts_dist_eq_of_le_diam hconn hdist_le
    have hFR_add := finiteRealizable_add_replicate_of_dist hconn hseq hSk_ne
      hFR_k.isFiniteAdmissibleSeq hmax_Sk (by omega : 1 ≤ m') hm'_le hdist
    have hsum_eq : S_k + Multiset.replicate m' (g : ℕ∞) = S + Multiset.replicate m (g : ℕ∞) := by
      rw [add_assoc, ← Multiset.replicate_add, hkm_sum]
    rwa [hsum_eq] at hFR_add
  · have hmg_Icc : m - g ∈ Set.Icc (lowerMult S g) (g - 1) := ⟨by omega, by omega⟩
    have hFR_sub : FiniteRealizable (S + Multiset.replicate (m - g) (g : ℕ∞)) :=
      finiteRealizable_add_replicate_of_mem_Icc hS hne hg hmg_Icc
    have hFR_tot := hFR_sub.add (finiteRealizable_replicate_self (by omega : 3 ≤ g))
    have hsum_eq :
        (S + Multiset.replicate (m - g) (g : ℕ∞)) + Multiset.replicate g (g : ℕ∞) =
          S + Multiset.replicate m (g : ℕ∞) := by
      rw [add_assoc, ← Multiset.replicate_add, Nat.sub_add_cancel (by omega : g ≤ m)]
    rwa [hsum_eq] at hFR_tot

/-- Characterization of `appendableMultGt S g` (`prop:d_high_diam`): for a non-empty finitely
realizable sequence `S` and `g > maxSeq S`,
`appendableMultGt S g = Set.Icc (upperMult S g) ((3 * g + 1) / 2 - 1)`. -/
theorem appendableMultGt_eq {S : Multiset ℕ∞} (hS : FiniteRealizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) :
    appendableMultGt S g = Set.Icc (upperMult S g) ((3 * g + 1) / 2 - 1) := by
  ext m
  rw [mem_appendableMultGt_iff, Set.mem_Icc]
  exact ⟨fun ⟨hmg1, hm_ceil, hFR⟩ =>
      ⟨upperMult_le_of_mem_appendableMultGt hS hne hg hmg1 hm_ceil hFR, hm_ceil⟩,
    fun ⟨hm_up, hm_ceil⟩ => mem_appendableMultGt_of_mem_Icc hS hne hg hm_up hm_ceil⟩

/-- For any non-empty finitely realizable `S` and `g > maxSeq S`, `appendableMultGt S g` is
non-empty (`prop:d_high_diam`). -/
theorem appendableMultGt_nonempty {S : Multiset ℕ∞} (hS : FiniteRealizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) :
    (appendableMultGt S g).Nonempty := by
  rw [appendableMultGt_eq hS hne hg, Set.nonempty_Icc]
  exact upperMult_le_ceil_sub_one hS hne hg

/-- Full characterization of `appendableMult S g` (`rem:D-known`, `prop:d_low_diam`,
`prop:d_high_diam`, `thm:main`):
`appendableMult S g = Set.Icc (lowerMult S g) g ∪ {m | upperMult S g ≤ m}`. -/
theorem appendableMult_eq {S : Multiset ℕ∞} (hS : FiniteRealizable S) (hne : S ≠ 0)
    {g : ℕ} (hg : maxSeq S < (g : ℕ∞)) :
    appendableMult S g = Set.Icc (lowerMult S g) g ∪ {m : ℕ | upperMult S g ≤ m} := by
  have hg4 : 4 ≤ g := four_le_of_maxSeq_lt hS.isFiniteAdmissibleSeq.isAdmissibleSeq hne hg
  have hlow_le : lowerMult S g ≤ g - 1 := lowerMult_le_pred_of_maxSeq_lt hS.realizable hne hg
  have hup_le : upperMult S g ≤ (3 * g + 1) / 2 - 1 := upperMult_le_ceil_sub_one hS hne hg
  rw [appendableMult_decomp hS (by omega), appendableMultLt_eq hS hne hg,
    appendableMultGt_eq hS hne hg]
  ext m
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  omega

end HighMultiplicities

/-! ### Main characterization theorem (`thm:main`) -/

section MainTheorem

/-- Constant finite sequence realizability (`thm:main`(i), finite case): for `g ≥ 3` and
`m ≥ 1`, `replicate m g` is realizable iff `m = g` or `⌈3g/2⌉ ≤ m`. -/
theorem realizable_constant_nat_iff {g m : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m) :
    Realizable (Multiset.replicate m (g : ℕ∞)) ↔ m = g ∨ (3 * g + 1) / 2 ≤ m := by
  have hfin_seq : IsFiniteAdmissibleSeq (Multiset.replicate m (g : ℕ∞)) := by
    intro x hx
    rw [Multiset.mem_replicate] at hx
    rw [hx.2]
    exact ⟨Nat.cast_le.mpr hg, ENat.natCast_lt_top g⟩
  have hiff :
      Realizable (Multiset.replicate m (g : ℕ∞)) ↔
        FiniteRealizable (Multiset.replicate m (g : ℕ∞)) :=
    ⟨fun h => ⟨h, hfin_seq⟩, FiniteRealizable.realizable⟩
  rw [hiff, finiteRealizable_replicate_iff hg]
  omega

/-- Constant admissible sequence realizability (`thm:main`(i)): for `IsAdmissible g` and `m ≥ 1`,
`replicate m g` is realizable iff `g = ⊤` or `g = g₀ < ⊤` with `m = g₀` or `⌈3g₀/2⌉ ≤ m`. -/
theorem realizable_replicate_admissible_iff {g : ℕ∞} (hg : IsAdmissible g) {m : ℕ}
    (hm : 1 ≤ m) :
    Realizable (Multiset.replicate m g) ↔
      g = ⊤ ∨ ∃ g₀ : ℕ, g = (g₀ : ℕ∞) ∧ (m = g₀ ∨ (3 * g₀ + 1) / 2 ≤ m) := by
  rcases eq_or_ne g ⊤ with rfl | hne_top
  · simp [realizable_replicate_top m]
  · lift g to ℕ using hne_top
    have hg3 : 3 ≤ g := Nat.cast_le.mp hg
    rw [realizable_constant_nat_iff hg3 hm]
    constructor
    · intro h
      exact .inr ⟨g, rfl, h⟩
    · rintro (htop | ⟨g₀, heq, h⟩)
      · exact absurd htop (ENat.natCast_ne_top g)
      · obtain rfl : g = g₀ := Nat.cast_injective heq
        exact h

/-- Appending copies of `⊤` preserves realizability (`thm:main`(ii), `g = ⊤` case). -/
theorem realizable_add_replicate_top_iff {S₀ : Multiset ℕ∞} (m : ℕ) :
    Realizable (S₀ + Multiset.replicate m ⊤) ↔ Realizable S₀ := by
  rw [realizable_iff_finiteRealizable_filter,
    realizable_iff_finiteRealizable_filter (S := S₀), Multiset.filter_add]
  have hrep_zero : (Multiset.replicate m (⊤ : ℕ∞)).filter (· < ⊤) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_replicate] at hx
    rw [hx.2]
    exact lt_irrefl ⊤
  rw [hrep_zero, add_zero]

/-- When `S₀` is finite admissible, `S₀ + replicate m ⊤` is realizable iff `S₀` is finitely
realizable (`thm:main`(ii), `prop:decomposition`). -/
theorem realizable_add_replicate_top_iff_finiteRealizable {S₀ : Multiset ℕ∞}
    (hS₀ : IsFiniteAdmissibleSeq S₀) (m : ℕ) :
    Realizable (S₀ + Multiset.replicate m ⊤) ↔ FiniteRealizable S₀ := by
  rw [realizable_add_replicate_top_iff, realizable_iff_finiteRealizable_filter,
    Multiset.filter_eq_self.mpr (fun g hg => hS₀.lt_top hg)]

private lemma finiteRealizable_of_realizable_of_maxSeq_lt_top {T : Multiset ℕ∞}
    (hT : Realizable T) (hmax : maxSeq T < ⊤) : FiniteRealizable T :=
  ⟨hT, fun x hx => ⟨hT.isAdmissibleSeq x hx, (le_maxSeq hx).trans_lt hmax⟩⟩

/-- Recursive step for finite maximum `g` (`thm:main`(ii), `g < ⊤` case): for `S₀ ≠ 0`,
`maxSeq S₀ < g`, and `m ≥ 1`, `S₀ + replicate m g` is realizable iff `S₀` is realizable and
either `lowerMult S₀ g ≤ m ≤ g` or `upperMult S₀ g ≤ m`. -/
theorem realizable_add_replicate_nat_iff {S₀ : Multiset ℕ∞} (hS₀_ne : S₀ ≠ 0) {g m : ℕ}
    (hmax : maxSeq S₀ < (g : ℕ∞)) (hm : 1 ≤ m) :
    Realizable (S₀ + Multiset.replicate m (g : ℕ∞)) ↔
      Realizable S₀ ∧ ((lowerMult S₀ g ≤ m ∧ m ≤ g) ∨ upperMult S₀ g ≤ m) := by
  have hmax_S₀_top : maxSeq S₀ < ⊤ := hmax.trans (ENat.natCast_lt_top g)
  have hmax_add_top : maxSeq (S₀ + Multiset.replicate m (g : ℕ∞)) < ⊤ := by
    rw [maxSeq_add, maxSeq_replicate hm (g : ℕ∞), max_eq_right hmax.le]
    exact ENat.natCast_lt_top g
  constructor
  · intro hR
    have hFR_add : FiniteRealizable (S₀ + Multiset.replicate m (g : ℕ∞)) :=
      finiteRealizable_of_realizable_of_maxSeq_lt_top hR hmax_add_top
    have hS₀_fin : IsFiniteAdmissibleSeq S₀ :=
      (isFiniteAdmissibleSeq_add.mp hFR_add.isFiniteAdmissibleSeq).1
    obtain ⟨hFR₀, hm_mem⟩ := (finiteRealizable_add_replicate_iff hS₀_fin hmax hm).mp hFR_add
    rw [appendableMult_eq hFR₀ hS₀_ne hmax, Set.mem_union, Set.mem_Icc,
      Set.mem_ofPred_eq] at hm_mem
    exact ⟨hFR₀.realizable, hm_mem⟩
  · rintro ⟨hR₀, hm_cond⟩
    have hFR₀ : FiniteRealizable S₀ :=
      finiteRealizable_of_realizable_of_maxSeq_lt_top hR₀ hmax_S₀_top
    have hm_mem : m ∈ appendableMult S₀ g := by
      rw [appendableMult_eq hFR₀ hS₀_ne hmax, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq]
      exact hm_cond
    exact ((finiteRealizable_add_replicate_iff hFR₀.isFiniteAdmissibleSeq hmax hm).mpr
      ⟨hFR₀, hm_mem⟩).realizable

/-- Realizability of the intermediate sequences `S₀ + replicate k g`
(`lowerMult S₀ g ≤ k ≤ g - 1`) whenever `S₀` is realizable (`thm:main`(ii)). -/
theorem realizable_intermediate_of_mem_Icc {S₀ : Multiset ℕ∞} (hS₀ : Realizable S₀)
    (hS₀_ne : S₀ ≠ 0) {g k : ℕ} (hmax : maxSeq S₀ < (g : ℕ∞))
    (hk : k ∈ Set.Icc (lowerMult S₀ g) (g - 1)) :
    Realizable (S₀ + Multiset.replicate k (g : ℕ∞)) := by
  have hFR₀ : FiniteRealizable S₀ :=
    finiteRealizable_of_realizable_of_maxSeq_lt_top hS₀ (hmax.trans (ENat.natCast_lt_top g))
  exact (finiteRealizable_add_replicate_of_mem_Icc hFR₀ hS₀_ne hmax hk).realizable

/-- Canonical decomposition of any multiset `S : Multiset ℕ∞` into entries strictly below
`maxSeq S` and `S.count (maxSeq S)` copies of `maxSeq S` (`thm:main`). -/
theorem decomp_maxSeq_eq (S : Multiset ℕ∞) :
    S = S.filter (· < maxSeq S) + Multiset.replicate (S.count (maxSeq S)) (maxSeq S) := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = maxSeq S
  · subst hx
    simp
  · by_cases hmem : x ∈ S
    · have hlt : x < maxSeq S := lt_of_le_of_ne (le_maxSeq hmem) hx
      simp [hlt, Ne.symm hx]
    · simp [Multiset.count_eq_zero.mpr hmem, Ne.symm hx]

/-- When `S.filter (· < maxSeq S)` is non-empty, its maximum is strictly less than `maxSeq S`. -/
lemma maxSeq_filter_lt_maxSeq {S : Multiset ℕ∞} (hne : S.filter (· < maxSeq S) ≠ 0) :
    maxSeq (S.filter (· < maxSeq S)) < maxSeq S :=
  (Multiset.mem_filter.mp (maxSeq_mem hne)).2

/-- Complete recursive characterization of realizable edge-girth sequences (`thm:main`): for any
non-empty admissible sequence `S`, setting `g := maxSeq S`, `m := S.count g`, and
`S₀ := S.filter (· < g)` decomposes `S = S₀ + replicate m g` with `m ≥ 1` and characterizes
`Realizable S` across constant sequences (`S₀ = 0`), infinite maximum (`g = ⊤`), and finite
maximum (`g = g₀ : ℕ`). -/
theorem realizable_iff_characterization {S : Multiset ℕ∞} (hS_adm : IsAdmissibleSeq S)
    (hS_ne : S ≠ 0) :
    let g := maxSeq S
    let m := S.count g
    let S₀ := S.filter (· < g)
    (S = S₀ + Multiset.replicate m g ∧ 1 ≤ m) ∧
      (S₀ = 0 →
        (Realizable S ↔
          g = ⊤ ∨ ∃ g₀ : ℕ, g = (g₀ : ℕ∞) ∧ (m = g₀ ∨ (3 * g₀ + 1) / 2 ≤ m))) ∧
      (S₀ ≠ 0 → g = ⊤ → (Realizable S ↔ Realizable S₀)) ∧
      (∀ g₀ : ℕ, S₀ ≠ 0 → g = (g₀ : ℕ∞) →
        (Realizable S ↔
          Realizable S₀ ∧ ((lowerMult S₀ g₀ ≤ m ∧ m ≤ g₀) ∨ upperMult S₀ g₀ ≤ m))) := by
  dsimp only
  set g := maxSeq S
  set m := S.count g
  set S₀ := S.filter (· < g)
  have hdecomp : S = S₀ + Multiset.replicate m g := decomp_maxSeq_eq S
  have hm1 : 1 ≤ m := Multiset.count_pos.mpr (maxSeq_mem hS_ne)
  have hg_adm : IsAdmissible g := hS_adm g (maxSeq_mem hS_ne)
  refine ⟨⟨hdecomp, hm1⟩, ?_, ?_, ?_⟩
  · intro hS₀_zero
    have hS_rep : S = Multiset.replicate m g := by rw [hdecomp, hS₀_zero, zero_add]
    rw [hS_rep]
    exact realizable_replicate_admissible_iff hg_adm hm1
  · intro _ hg_top
    conv_lhs => rw [hdecomp, hg_top]
    exact realizable_add_replicate_top_iff m
  · intro g₀ hS₀_ne hg_nat
    have hmax_lt : maxSeq S₀ < (g₀ : ℕ∞) := hg_nat ▸ maxSeq_filter_lt_maxSeq hS₀_ne
    conv_lhs => rw [hdecomp, hg_nat]
    exact realizable_add_replicate_nat_iff hS₀_ne hmax_lt hm1

/-- Unified single-equivalence characterization of `Realizable S` for any non-empty admissible
sequence `S` (`thm:main`). -/
theorem realizable_iff {S : Multiset ℕ∞} (hS_adm : IsAdmissibleSeq S) (hS_ne : S ≠ 0) :
    let g := maxSeq S
    let m := S.count g
    let S₀ := S.filter (· < g)
    Realizable S ↔
      (S₀ = 0 ∧ (g = ⊤ ∨ ∃ g₀ : ℕ, g = (g₀ : ℕ∞) ∧ (m = g₀ ∨ (3 * g₀ + 1) / 2 ≤ m))) ∨
      (S₀ ≠ 0 ∧
        ((g = ⊤ ∧ Realizable S₀) ∨
          ∃ g₀ : ℕ, g = (g₀ : ℕ∞) ∧ Realizable S₀ ∧
            ((lowerMult S₀ g₀ ≤ m ∧ m ≤ g₀) ∨ upperMult S₀ g₀ ≤ m))) := by
  obtain ⟨_, hconst, htop, hnat⟩ := realizable_iff_characterization hS_adm hS_ne
  dsimp only at hconst htop hnat ⊢
  set g := maxSeq S
  set m := S.count g
  set S₀ := S.filter (· < g)
  by_cases hS₀ : S₀ = 0
  · simp [hS₀, hconst hS₀]
  · rcases eq_or_ne g ⊤ with hg_top | hg_ne_top
    · simp [hS₀, hg_top, htop hS₀ hg_top]
    · obtain ⟨g₀, hg_eq⟩ := ENat.ne_top_iff_exists.mp hg_ne_top
      have hg_eq' : g = (g₀ : ℕ∞) := hg_eq.symm
      rw [hnat g₀ hS₀ hg_eq']
      simp only [hS₀, false_and, ne_eq, not_false_eq_true, true_and, false_or, hg_eq',
        ENat.natCast_ne_top, Nat.cast_inj, exists_eq_left']

end MainTheorem

end Papers.arxiv_2607_25629
