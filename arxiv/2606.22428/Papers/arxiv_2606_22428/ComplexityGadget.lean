module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22428.ComplexityGadgetForward

/-!
# Correctness of Tepeh's Edge-Gadget Reduction

Converse iterative local modification argument (`Papers.arxiv_2606_22428.tepehReduction_backward`)
and full equivalence (`Papers.arxiv_2606_22428.proposition_kLimited_reduction`) for Tepeh's
edge-subdivision gadget reduction, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_22428.tepehReduction_backward`.
- `Papers.arxiv_2606_22428.proposition_kLimited_reduction`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 3):
- `\label{NP:k>1}` and Figure `\label{Sir}` (lines 391–610):
  `Papers.arxiv_2606_22428.tepehReduction_backward`,
  `Papers.arxiv_2606_22428.proposition_kLimited_reduction`.
-/

public section

namespace Papers.arxiv_2606_22428

open Computability

/-- Converse direction of Tepeh's gadget reduction: for every `k ≥ 2`, if `tepehGraph k G` admits
a `k`-limited dominating set of size at most `l + (k + 2) * edgeCount G`, then `G` admits a
dominating set of size at most `l`. -/
theorem tepehReduction_backward {k l : ℕ} (hk : 2 ≤ k) (G : SimpleGraph.FinGraph)
    (h : ∃ D' : Finset (Fin (tepehGraph k G).1),
      (tepehGraph k G).2.IsKLimitedDominatingSet k (D' : Set (Fin (tepehGraph k G).1)) ∧
      D'.card ≤ l + (k + 2) * edgeCount G) :
    ∃ D : Finset (Fin G.1), G.2.IsDominatingSet (D : Set (Fin G.1)) ∧ D.card ≤ l := by
  classical
  rcases h with ⟨D', hD', hD'_card⟩
  let origOf (D1 : Finset (Fin (tepehGraph k G).1)) : Finset (Fin G.1) :=
    Finset.univ.filter fun v ↦ origVert k G v ∈ D1
  let undom (D0 : Finset (Fin G.1)) : Finset (Fin G.1) :=
    Finset.univ.filter fun v ↦ v ∉ D0 ∧ ∀ w ∈ D0, ¬ G.2.Adj v w
  have hcard_orig : ∀ D1 : Finset (Fin (tepehGraph k G).1),
      (tepehGraph k G).2.IsKLimitedDominatingSet k (D1 : Set (Fin (tepehGraph k G).1)) →
      (origOf D1).card ≤ D1.card - (k + 2) * edgeCount G := by
    intro D1 hD1
    let D_gads := (Finset.univ : Finset (Fin (edgeCount G))).biUnion fun e ↦ D1 ∩ gadSet G e
    have hdisj_g : ((Finset.univ : Finset (Fin (edgeCount G))) :
        Set (Fin (edgeCount G))).PairwiseDisjoint (fun e ↦ D1 ∩ gadSet G e) :=
      fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Finset.disjoint_left.mp
        (gadSet_pairwiseDisjoint k G (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne)
        (Finset.inter_subset_right hu1) (Finset.inter_subset_right hu2)
    have hsum_g : (k + 2) * edgeCount G ≤ D_gads.card := by
      rw [Finset.card_biUnion hdisj_g]
      calc
        (k + 2) * edgeCount G = ∑ _e : Fin (edgeCount G), (k + 2) := by simp [mul_comm]
        _ ≤ ∑ e : Fin (edgeCount G), (D1 ∩ gadSet G e).card :=
          Finset.sum_le_sum fun e _ ↦ tepeh_gadget_forcing hk hD1 e
    have hdisj_og : Disjoint ((origOf D1).image (origVert k G)) D_gads :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        rcases Finset.mem_image.mp hu1 with ⟨v, _, rfl⟩
        rcases Finset.mem_biUnion.mp hu2 with ⟨e, _, he⟩
        exact gadSet_disjoint_orig G e v (Finset.mem_inter.mp he).2
    have hsub_D1 : (origOf D1).image (origVert k G) ∪ D_gads ⊆ D1 := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · rcases Finset.mem_image.mp hu1 with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
      · rcases Finset.mem_biUnion.mp hu2 with ⟨e, _, he⟩; exact (Finset.mem_inter.mp he).1
    have htot := Finset.card_le_card hsub_D1
    rw [Finset.card_union_of_disjoint hdisj_og,
      Finset.card_image_of_injective _ origVert_inj] at htot
    omega
  have hstep : ∀ (n : ℕ) (D1 : Finset (Fin (tepehGraph k G).1)),
      (undom (origOf D1)).card ≤ n →
      (tepehGraph k G).2.IsKLimitedDominatingSet k (D1 : Set (Fin (tepehGraph k G).1)) →
      D1.card ≤ D'.card →
      ∃ Dhat : Finset (Fin (tepehGraph k G).1),
        (tepehGraph k G).2.IsKLimitedDominatingSet k (Dhat : Set (Fin (tepehGraph k G).1)) ∧
        Dhat.card ≤ D'.card ∧
        G.2.IsDominatingSet ((origOf Dhat : Finset (Fin G.1)) : Set (Fin G.1)) := by
    intro n
    induction n with
    | zero =>
      intro D1 hn hD1 hcard1
      have hemp : undom (origOf D1) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      refine ⟨D1, hD1, hcard1, (G.2.isDominatingSet_iff _).mpr fun v hv ↦ ?_⟩
      by_contra hno; push Not at hno
      have hmem : v ∈ undom (origOf D1) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hm ↦ hv (Finset.mem_coe.mp hm),
          fun w hw hadj ↦ hno w (Finset.mem_coe.mp hw) hadj⟩
      rw [hemp] at hmem; exact Finset.notMem_empty v hmem
    | succ n ih =>
      intro D1 hn hD1 hcard1
      by_cases hdom0 : G.2.IsDominatingSet ((origOf D1 : Finset (Fin G.1)) : Set (Fin G.1))
      · exact ⟨D1, hD1, hcard1, hdom0⟩
      · have hne_undom : (undom (origOf D1)).Nonempty := by
          rw [SimpleGraph.isDominatingSet_iff] at hdom0; push Not at hdom0
          rcases hdom0 with ⟨v, hv, hno⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ hv (Finset.mem_coe.mp hm),
            fun w hw hadj ↦ hno w (Finset.mem_coe.mpr hw) hadj⟩⟩
        obtain ⟨vi, hvi_mem⟩ := hne_undom
        have hvi_spec := Finset.mem_filter.mp hvi_mem
        have hvi_notD1 : origVert k G vi ∉ D1 := fun hm ↦
          hvi_spec.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        have hdom1 := (SimpleGraph.isDominatingSet_iff _
          (D1 : Set (Fin (tepehGraph k G).1))).mp hD1.1
        obtain ⟨w, hwD1, hadj_vi_w⟩ := hdom1 (origVert k G vi) hvi_notD1
        obtain ⟨ej, s_ej, hs_ej, rfl⟩ : ∃ (e : Fin (edgeCount G)) (s : ℕ) (hs : s < 3 * k + 2),
            w = gadVert k G e s hs := by
          rcases tepeh_classify w with ⟨v, rfl⟩ | hgad
          · exact (tepeh_adj_orig_orig vi v hadj_vi_w).elim
          · exact hgad
        obtain ⟨rfl, hvi_end⟩ := (tepeh_adj_orig_gad_iff vi ej s_ej hs_ej).mp hadj_vi_w
        have hfst_notD1 : origVert k G (edgeFst G ej) ∉ D1 := by
          rcases hvi_end with rfl | rfl
          · exact hvi_notD1
          · intro hm
            exact hvi_spec.2.2 (edgeFst G ej) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              (edgeFst_adj_edgeSnd G ej).symm
        have hsnd_notD1 : origVert k G (edgeSnd G ej) ∉ D1 := by
          rcases hvi_end with rfl | rfl
          · intro hm
            exact hvi_spec.2.2 (edgeSnd G ej) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              (edgeFst_adj_edgeSnd G ej)
          · exact hvi_notD1
        have hej_extra : k + 3 ≤ (D1 ∩ gadSet G ej).card :=
          tepeh_gadget_forcing_extra hk hD1 ej hwD1 hfst_notD1 hsnd_notD1
        let incEdges : Finset (Fin (edgeCount G)) :=
          Finset.univ.filter fun e ↦ vi = edgeFst G e ∨ vi = edgeSnd G e
        have hej_inc : ej ∈ incEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi_end⟩
        let z0 : Fin (3 * k + 2) := ⟨0, by omega⟩
        let modGads := incEdges.biUnion fun e ↦ gadSet (k := k) G e
        let repGads := incEdges.biUnion fun e ↦ gadChoice k G e z0
        let D2 : Finset (Fin (tepehGraph k G).1) :=
          insert (origVert k G vi) ((D1 \ modGads) ∪ repGads)
        have hdisj_inc_C : ((incEdges : Finset (Fin (edgeCount G))) :
            Set (Fin (edgeCount G))).PairwiseDisjoint (fun e ↦ gadChoice k G e z0) :=
          fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Finset.disjoint_left.mp
            (gadSet_pairwiseDisjoint k G (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne)
            (gadChoice_sub_gadSet G e₁ z0 hu1)
            (gadChoice_sub_gadSet G e₂ z0 hu2)
        have hdisj_inc_D : ((incEdges : Finset (Fin (edgeCount G))) :
            Set (Fin (edgeCount G))).PairwiseDisjoint (fun e ↦ D1 ∩ gadSet G e) :=
          fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Finset.disjoint_left.mp
            (gadSet_pairwiseDisjoint k G (Finset.mem_univ e₁) (Finset.mem_univ e₂) hne)
            (Finset.inter_subset_right hu1) (Finset.inter_subset_right hu2)
        have hD1_inter_mod : D1 ∩ modGads = incEdges.biUnion fun e ↦ D1 ∩ gadSet G e := by
          ext u
          simp only [modGads, Finset.mem_inter, Finset.mem_biUnion]
          exact ⟨fun ⟨h1, e, he, h2⟩ ↦ ⟨e, he, h1, h2⟩, fun ⟨e, he, h1, h2⟩ ↦ ⟨h1, e, he, h2⟩⟩
        have hrep_sub_mod : repGads ⊆ modGads := fun u hu ↦ by
          rcases Finset.mem_biUnion.mp hu with ⟨e, he, hue⟩
          exact Finset.mem_biUnion.mpr ⟨e, he, gadChoice_sub_gadSet G e z0 hue⟩
        have hdisj_diff_rep : Disjoint (D1 \ modGads) repGads :=
          Finset.disjoint_left.mpr fun u hu1 hu2 ↦ (Finset.mem_sdiff.mp hu1).2 (hrep_sub_mod hu2)
        have hvi_notin_rest : origVert k G vi ∉ (D1 \ modGads) ∪ repGads := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hvi_notD1 (Finset.mem_sdiff.mp h1).1
          · rcases Finset.mem_biUnion.mp h2 with ⟨e, _, he⟩
            exact gadSet_disjoint_orig G e vi (gadChoice_sub_gadSet G e z0 he)
        have hD2_card : D2.card ≤ D1.card := by
          rw [Finset.card_insert_of_notMem hvi_notin_rest,
            Finset.card_union_of_disjoint hdisj_diff_rep, Finset.card_biUnion hdisj_inc_C]
          have hdiff_card := Finset.card_sdiff_add_card_inter D1 modGads
          rw [hD1_inter_mod, Finset.card_biUnion hdisj_inc_D] at hdiff_card
          have hrep_eq : ∑ e ∈ incEdges, (gadChoice k G e z0).card =
              ∑ _e ∈ incEdges, (k + 2) :=
            Finset.sum_congr rfl fun e _ ↦ gadChoice_card hk G e (Or.inl rfl)
          have hsum_ge : (∑ _e ∈ incEdges, (k + 2)) + 1 ≤
              ∑ e ∈ incEdges, (D1 ∩ gadSet G e).card := by
            have h1 := Finset.add_sum_erase incEdges (fun e ↦ (D1 ∩ gadSet G e).card) hej_inc
            have h2 := Finset.add_sum_erase incEdges (fun _ ↦ k + 2) hej_inc
            have hr : ∑ e ∈ incEdges.erase ej, (k + 2) ≤
                ∑ e ∈ incEdges.erase ej, (D1 ∩ gadSet G e).card :=
              Finset.sum_le_sum fun e _ ↦ tepeh_gadget_forcing hk hD1 e
            omega
          omega
        have hinc_mem_C : ∀ {e} (he : e ∈ incEdges),
            gadVert k G e 0 (by omega) ∈ D2 ∧ gadVert k G e 1 (by omega) ∈ D2 ∧
            ∀ t : Fin k, gadVert k G e (k + 2 + t.1) (by omega) ∈ D2 := fun {e} he ↦
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e, he, gadVert_z_mem_gadChoice G e z0⟩)),
            Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e, he, gadVert_one_mem_gadChoice G e z0⟩)),
            fun t ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e, he, gadVert_x_mem_gadChoice G e z0 t⟩))⟩
        have hnotin_mod : ∀ u, u ∈ D1 → u ∉ modGads → u ∈ D2 := fun u hu hnm ↦
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hnm⟩))
        have hg_notin_mod : ∀ {e s hs}, e ∉ incEdges → gadVert k G e s hs ∉ modGads := by
          intro e s hs he hm
          rcases Finset.mem_biUnion.mp hm with ⟨e', he', hue'⟩
          rcases mem_gadSet_iff.mp hue' with ⟨s', hs'⟩
          obtain ⟨rfl, _⟩ := gadVert_inj hs'
          exact he he'
        have hD2_klim : (tepehGraph k G).2.IsKLimitedDominatingSet k
            (D2 : Set (Fin (tepehGraph k G).1)) := by
          rw [(tepehGraph k G).2.isKLimitedDominatingSet_coe_iff k D2]
          refine ⟨(SimpleGraph.isDominatingSet_iff _ _).mpr fun u huD2 ↦ ?_, fun u huD2 ↦ ?_⟩
          · have hu_notD2 : u ∉ D2 := fun hm ↦ huD2 (Finset.mem_coe.mpr hm)
            rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
            · by_cases hv_D1 : origVert k G v ∈ D1
              · exact (hu_notD2 (hnotin_mod _ hv_D1 fun hm ↦ by
                  rcases Finset.mem_biUnion.mp hm with ⟨e, _, he⟩
                  exact gadSet_disjoint_orig G e v he)).elim
              · obtain ⟨w, hwD1, hadj⟩ := hdom1 (origVert k G v) hv_D1
                rcases tepeh_classify w with ⟨v', rfl⟩ | ⟨e, s, hs, rfl⟩
                · exact (tepeh_adj_orig_orig v v' hadj).elim
                · obtain ⟨rfl, _⟩ := (tepeh_adj_orig_gad_iff v e s hs).mp hadj
                  by_cases he : e ∈ incEdges
                  · exact ⟨gadVert k G e 0 (by omega), (hinc_mem_C he).1, hadj⟩
                  · exact ⟨gadVert k G e 0 (by omega),
                      hnotin_mod _ hwD1 (hg_notin_mod he), hadj⟩
            · by_cases he : e ∈ incEdges
              · have hnotC : gadVert k G e s hs ∉ gadChoice k G e z0 := fun hm ↦
                  hu_notD2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨e, he, hm⟩)))
                obtain ⟨w, hwC, hadj⟩ := gadChoice_dom hk G e (Or.inl rfl) s hs hnotC
                exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨e, he, hwC⟩)), hadj⟩
              · have hu_notD1 : gadVert k G e s hs ∉ D1 :=
                  fun hm ↦ hu_notD2 (hnotin_mod _ hm (hg_notin_mod he))
                obtain ⟨w, hwD1, hadj⟩ := hdom1 (gadVert k G e s hs) hu_notD1
                rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
                · exact ⟨origVert k G v, hnotin_mod _ hwD1 fun hm ↦ by
                    rcases Finset.mem_biUnion.mp hm with ⟨e'', _, he''⟩
                    exact gadSet_disjoint_orig G e'' v he'', hadj⟩
                · obtain ⟨rfl, _⟩ := (tepeh_adj_gad_gad_iff e e' s s' hs hs').mp hadj
                  exact ⟨gadVert k G e s' hs', hnotin_mod _ hwD1 (hg_notin_mod he), hadj⟩
          · have hlim1 := ((tepehGraph k G).2.isKLimitedDominatingSet_coe_iff k D1).mp hD1 |>.2
            rcases tepeh_classify u with ⟨v, rfl⟩ | ⟨e, s, hs, rfl⟩
            · by_cases hveq : v = vi
              · subst hveq
                have hnil : (tepehGraph k G).2.neighborFinset (origVert k G v) \ D2 = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
                  rcases tepeh_classify w with ⟨v', rfl⟩ | ⟨e, s, hs, rfl⟩
                  · exact tepeh_adj_orig_orig v v' hw.1
                  · obtain ⟨rfl, hve⟩ := (tepeh_adj_orig_gad_iff v e s hs).mp hw.1
                    exact hw.2 (hinc_mem_C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩)).1
                simp only [hnil, Finset.card_empty, Nat.zero_le]
              · have hvD1 : origVert k G v ∈ D1 := by
                  rcases Finset.mem_insert.mp huD2 with h | h
                  · exact absurd (origVert_inj h) hveq
                  · rcases Finset.mem_union.mp h with h1 | h2
                    · exact (Finset.mem_sdiff.mp h1).1
                    · rcases Finset.mem_biUnion.mp h2 with ⟨e, _, he⟩
                      exact (gadSet_disjoint_orig G e v
                        (gadChoice_sub_gadSet G e z0 he)).elim
                have hsub : (tepehGraph k G).2.neighborFinset (origVert k G v) \ D2 ⊆
                    (tepehGraph k G).2.neighborFinset (origVert k G v) \ D1 := by
                  intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw ⊢
                  refine ⟨hw.1, fun hwD1 ↦ hw.2 ?_⟩
                  rcases tepeh_classify w with ⟨v', rfl⟩ | ⟨e, s, hs, rfl⟩
                  · exact absurd hw.1 (tepeh_adj_orig_orig v v')
                  · by_cases he : e ∈ incEdges
                    · obtain ⟨rfl, _⟩ := (tepeh_adj_orig_gad_iff v e s hs).mp hw.1
                      exact (hinc_mem_C he).1
                    · exact hnotin_mod _ hwD1 (hg_notin_mod he)
                exact (Finset.card_le_card hsub).trans (hlim1 _ hvD1)
            · by_cases he : e ∈ incEdges
              · have hmemC : gadVert k G e s hs ∈ gadChoice k G e z0 := by
                  rcases Finset.mem_insert.mp huD2 with h | h
                  · exact (origVert_ne_gadVert vi e s hs h.symm).elim
                  · rcases Finset.mem_union.mp h with h1 | h2
                    · exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_biUnion.mpr
                        ⟨e, he, gadVert_mem_gadSet G e s hs⟩)).elim
                    · rcases Finset.mem_biUnion.mp h2 with ⟨e', _, he'⟩
                      by_cases heq : e = e'
                      · subst heq; exact he'
                      · exact (Finset.disjoint_left.mp
                          (gadSet_pairwiseDisjoint k G (Finset.mem_univ e)
                            (Finset.mem_univ e') heq)
                          (gadVert_mem_gadSet G e s hs)
                          (gadChoice_sub_gadSet G e' z0 he')).elim
                by_cases hs0 : s = 0
                · subst hs0
                  exact gadChoice_kLimited_zero hk e (hinc_mem_C he).2.1
                    (v₀ := if vi = edgeFst G e then edgeSnd G e else edgeFst G e)
                    fun v hve hvD2 ↦ by
                      have hne_vi : v ≠ vi :=
                        fun h ↦ hvD2 (h ▸ Finset.mem_insert_self _ _)
                      by_cases hf : vi = edgeFst G e
                      · rw [ite_eq_left_iff.mpr fun hno ↦ (hno hf).elim]
                        rcases hve with rfl | rfl <;> [exact (hne_vi hf.symm).elim; rfl]
                      · rw [ite_eq_right_iff.mpr fun hyes ↦ (hf hyes).elim]
                        rcases hve with rfl | rfl
                        · rfl
                        · exact (hne_vi
                            ((Finset.mem_filter.mp he).2.resolve_left hf).symm).elim
                · by_cases hs1 : s = 1
                  · subst hs1
                    exact gadChoice_kLimited_one hk e (hinc_mem_C he).1 (hinc_mem_C he).2.2
                  · have hsx : k + 2 ≤ s ∧ s < 2 * k + 2 := by
                      have hslot := slot_of_gadVert_mem_gadChoice hmemC
                      change s = 0 ∨ s = 1 ∨ (k + 2 ≤ s ∧ s < 2 * k + 2) at hslot
                      omega
                    let t : Fin k := ⟨s - (k + 2), by omega⟩
                    have heq : gadVert k G e s hs = gadVert k G e (k + 2 + t.1) (by omega) :=
                      Fin.ext (by simp only [gadVert_val, t]; omega)
                    rw [heq]
                    exact gadChoice_kLimited_x hk e t (hinc_mem_C he).2.1
              · have huD1 : gadVert k G e s hs ∈ D1 := by
                  rcases Finset.mem_insert.mp huD2 with h | h
                  · exact (origVert_ne_gadVert vi e s hs h.symm).elim
                  · rcases Finset.mem_union.mp h with h1 | h2
                    · exact (Finset.mem_sdiff.mp h1).1
                    · rcases Finset.mem_biUnion.mp h2 with ⟨e', he', he''⟩
                      rcases mem_gadSet_iff.mp (gadChoice_sub_gadSet G e' z0 he'') with ⟨s', hs'⟩
                      obtain ⟨rfl, _⟩ := gadVert_inj hs'; exact (he he').elim
                have hsub : (tepehGraph k G).2.neighborFinset (gadVert k G e s hs) \ D2 ⊆
                    (tepehGraph k G).2.neighborFinset (gadVert k G e s hs) \ D1 := by
                  intro w hw; rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw ⊢
                  refine ⟨hw.1, fun hwD1 ↦ hw.2 ?_⟩
                  rcases tepeh_classify w with ⟨v, rfl⟩ | ⟨e', s', hs', rfl⟩
                  · exact hnotin_mod _ hwD1 fun hm ↦ by
                      rcases Finset.mem_biUnion.mp hm with ⟨e', _, he'⟩
                      exact gadSet_disjoint_orig G e' v he'
                  · obtain ⟨rfl, _⟩ := (tepeh_adj_gad_gad_iff e e' s s' hs hs').mp hw.1
                    exact hnotin_mod _ hwD1 (hg_notin_mod he)
                exact (Finset.card_le_card hsub).trans (hlim1 _ huD1)
        have hundom_sub : undom (origOf D2) ⊆ (undom (origOf D1)).erase vi := by
          intro v hv; rw [Finset.mem_erase]
          have hv_spec := Finset.mem_filter.mp hv
          have hne : v ≠ vi := fun h ↦ hv_spec.2.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ Finset.mem_insert_self _ _⟩)
          have lift_mem : ∀ u, u ∈ origOf D1 → u ∈ origOf D2 := fun u hu ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotin_mod _ (Finset.mem_filter.mp hu).2
              fun hm ↦ by
                rcases Finset.mem_biUnion.mp hm with ⟨e, _, he⟩
                exact gadSet_disjoint_orig G e u he⟩
          refine ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hv1 ↦ hv_spec.2.1 (lift_mem v hv1),
            fun w hw hadj ↦ hv_spec.2.2 w (lift_mem w hw) hadj⟩⟩
        have hundom_le : (undom (origOf D2)).card ≤ n := by
          have := (Finset.card_le_card hundom_sub).trans_lt (Finset.card_erase_lt_of_mem hvi_mem)
          omega
        exact ih D2 hundom_le hD2_klim (hD2_card.trans hcard1)
  obtain ⟨Dhat, hDhat_klim, hDhat_card, hDhat_dom⟩ :=
    hstep (undom (origOf D')).card D' le_rfl hD' le_rfl
  have hcard_le :=
    (hcard_orig Dhat hDhat_klim).trans (Nat.sub_le_sub_right (hDhat_card.trans hD'_card) _)
  rw [Nat.add_sub_cancel] at hcard_le
  exact ⟨origOf Dhat, hDhat_dom, hcard_le⟩

/-- **Tepeh's Gadget Reduction Equivalence**: for every `k ≥ 2` and every instance `I = (G, ℓ)`,
`G` has a dominating set of size at most `ℓ` if and only if `tepehGraph k G` has a `k`-limited
dominating set of size at most `ℓ + (k + 2) * edgeCount G`. -/
theorem proposition_kLimited_reduction {k : ℕ} (hk : 2 ≤ k) (I : DominatingSetInstance) :
    (∃ D : Finset (Fin I.1.1), I.1.2.IsDominatingSet (D : Set (Fin I.1.1)) ∧ D.card ≤ I.2) ↔
      (∃ D' : Finset (Fin (tepehReduction k I).1.1),
        (tepehReduction k I).1.2.IsKLimitedDominatingSet k
          (D' : Set (Fin (tepehReduction k I).1.1)) ∧
        D'.card ≤ (tepehReduction k I).2) := by
  rcases I with ⟨G, l⟩
  exact ⟨tepehReduction_forward hk G, tepehReduction_backward hk G⟩

end Papers.arxiv_2606_22428
