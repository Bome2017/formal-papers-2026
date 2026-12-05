module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08882.OneCarbonMetabolism

import Mathlib.Tactic.FinCases

/-!
# Hepatic One-Carbon Metabolism `MTHFR`-Input Classifications (Figure 15)

Formalizes the `MTHFR`-augmented input-output structural classifications in Subsection 4.4
(`\label{sec:sexdiff}`, Figure 15) of Xinni Lin, Fernando Antoneli, and Yangyang Wang,
*Automated Classification of Homeostasis Structure in Input-Output Networks*
(`arXiv:2603.08882v1`), under standard Lean axioms:

- **`MTHFR → cho` (Figure 15A)**: `oneCarbon_mthfr_cho_classification` (`A₁ = {bet-ald}`,
  structural blocks `L'(MTHFR, mthf)`, `L'(mthf, pc)`, and `L'(pc, cho)`).
- **`MTHFR → hcy` (Figure 15B)**: `oneCarbon_mthfr_hcy_classification` (0 no-cycle appendages,
  structural blocks `L'(MTHFR, mthf)` and `L'(mthf, hcy)`).
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation

section MthfrClassifications

private def mthfrTrapSet : Set (Option (Fin 17)) :=
  {none, some 4, some 5, some 6, some 7, some 8}

private def mthfrInnerSet : Set (Option (Fin 17)) :=
  {some 4, some 5, some 6, some 7}

private lemma mthfrTrapSet_out {u v : Option (Fin 17)} (hu : u ∈ mthfrTrapSet)
    (hadj : oneCarbonMthfrAugDigraph.Adj u v) : v ∈ mthfrTrapSet ∨ v = some 9 := by
  rw [oneCarbonMthfrAugDigraph_def] at hadj
  simp only [mthfrTrapSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [augmentedDigraph_adj_none_iff] at hadj
    rcases hadj with rfl | ⟨m, rfl⟩
    · exact .inl (.inl rfl)
    · rw [oneCarbonMthfrInputs_def]
      fin_cases m
      · exact .inl (by decide)
      · exact .inr (by decide)
  all_goals
    rcases v with _ | j
    · exact absurd hadj ((augmentedDigraph_adj_some_none _ _ _).mp)
    · rw [augmentedDigraph_adj_some_some] at hadj
      revert hadj; fin_cases j <;> decide

private lemma mthfrInnerSet_out {u v : Option (Fin 17)} (hu : u ∈ mthfrInnerSet)
    (hadj : oneCarbonMthfrAugDigraph.Adj u v) : v ∈ mthfrInnerSet ∨ v = some 8 := by
  rw [oneCarbonMthfrAugDigraph_def] at hadj
  simp only [mthfrInnerSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases v with _ | j
  · rcases hu with rfl | rfl | rfl | rfl <;>
      exact absurd hadj ((augmentedDigraph_adj_some_none _ _ _).mp)
  · rcases hu with rfl | rfl | rfl | rfl <;> rw [augmentedDigraph_adj_some_some] at hadj <;>
      (revert hadj; fin_cases j <;> decide)

private lemma mthfr_some9_mem_isIOPath {o : Fin 17} (ho_not : some o ∉ mthfrTrapSet)
    {P : List (Option (Fin 17))}
    (hP : IsIOPath oneCarbonMthfrAugDigraph none (some o) P) : some oc_mthf ∈ P := by
  have hgo : ∀ {a : Option (Fin 17)} {t : List (Option (Fin 17))},
      (a :: t).IsChain oneCarbonMthfrAugDigraph.Adj → (a :: t).getLast? = some (some o) →
      a ∈ mthfrTrapSet → some oc_mthf ∈ t := by
    intro a t; induction t generalizing a with
    | nil => intro _ hl ha; exact absurd (Option.some.inj hl ▸ ha) ho_not
    | cons b rest ih =>
      intro hch hl ha
      rcases mthfrTrapSet_out ha (List.isChain_cons_cons.mp hch).1 with hb | rfl
      · exact List.mem_cons_of_mem b (ih (List.isChain_cons_cons.mp hch).2
          (by simpa [List.getLast?_cons_cons] using hl) hb)
      · exact List.mem_cons_self
  rcases P with _ | ⟨a, t⟩
  · exact absurd rfl hP.1.1.ne_nil
  · obtain rfl : a = none := Option.some.inj hP.1.2.1
    exact List.mem_cons_of_mem none (hgo hP.1.1.isChain hP.1.2.2 (.inl rfl))

private lemma mthfr_trap_avoids_inner {o : Fin 17} (ho_not : some o ∉ mthfrTrapSet)
    {P : List (Option (Fin 17))} (hP : IsIOPath oneCarbonMthfrAugDigraph none (some o) P)
    {z : Option (Fin 17)} (hz : z ∈ mthfrInnerSet) : z ∉ P := by
  intro hzP
  have hz' : z = some 4 ∨ z = some 5 ∨ z = some 6 ∨ z = some 7 := by
    simpa [mthfrInnerSet] using hz
  have h9P : some oc_mthf ∈ P := mthfr_some9_mem_isIOPath ho_not hP
  obtain ⟨L1, R1, hEq1⟩ := List.mem_iff_append.mp hzP
  have h8_after : ∀ {a : Option (Fin 17)} {T : List (Option (Fin 17))},
      (a :: T).IsChain oneCarbonMthfrAugDigraph.Adj → (a :: T).getLast? = some (some o) →
      a ∈ mthfrInnerSet → some 8 ∈ T := by
    intro a T; induction T generalizing a with
    | nil =>
      intro _ hl ha
      have hao : a = some o := Option.some.inj hl
      have hmo : some o = some 4 ∨ some o = some 5 ∨ some o = some 6 ∨ some o = some 7 := by
        simpa [mthfrInnerSet, hao] using ha
      rcases hmo with h | h | h | h <;> exact absurd (by simp [mthfrTrapSet, h]) ho_not
    | cons b rest ih =>
      intro hch hl ha
      rcases mthfrInnerSet_out ha (List.isChain_cons_cons.mp hch).1 with hb | rfl
      · exact List.mem_cons_of_mem b (ih (List.isChain_cons_cons.mp hch).2
          (by simpa [List.getLast?_cons_cons] using hl) hb)
      · exact List.mem_cons_self
  have h8R1 : some 8 ∈ R1 :=
    h8_after (List.isChain_append.mp (hEq1 ▸ hP.1.1.isChain)).2.1
      (by rw [← hP.1.2.2, hEq1]
          exact (List.getLast?_append_of_ne_nil L1 (List.cons_ne_nil _ _)).symm)
      hz
  have h9_loc : some 9 ∈ L1 ∨ some 9 ∈ R1 := by
    rcases List.mem_append.mp (hEq1 ▸ h9P) with h | h
    · exact .inl h
    · exact .inr ((List.mem_cons.mp h).resolve_left fun h9z ↦ by
        rcases hz' with rfl | rfl | rfl | rfl <;> exact absurd h9z (by decide))
  rcases h9_loc with h9L | h9R
  · have hno9R1 : ∀ w ∈ R1, w ≠ some 9 := fun w hw heq ↦
      (List.nodup_append.mp (hEq1 ▸ hP.1.1.nodup)).2.2 (some 9) h9L (some 9)
        (List.mem_cons_of_mem z (heq ▸ hw)) rfl
    have htrapR : ∀ {a : Option (Fin 17)} {T : List (Option (Fin 17))},
        (a :: T).IsChain oneCarbonMthfrAugDigraph.Adj → (∀ w ∈ T, w ≠ some 9) →
        (a :: T).getLast? = some (some o) → a ∈ mthfrTrapSet → False := by
      intro a T; induction T generalizing a with
      | nil => intro _ _ hl ha; exact ho_not (Option.some.inj hl ▸ ha)
      | cons b rest ih =>
        intro hch hT9 hl ha
        rcases mthfrTrapSet_out ha (List.isChain_cons_cons.mp hch).1 with hb | rfl
        · exact ih (List.isChain_cons_cons.mp hch).2 (fun w hw ↦ hT9 w (List.mem_cons_of_mem b hw))
            (by simpa [List.getLast?_cons_cons] using hl) hb
        · exact hT9 (some 9) List.mem_cons_self rfl
    exact htrapR (List.isChain_append.mp (hEq1 ▸ hP.1.1.isChain)).2.1 hno9R1
      (by rw [← hP.1.2.2, hEq1]
          exact (List.getLast?_append_of_ne_nil L1 (List.cons_ne_nil _ _)).symm)
      (by rcases hz' with rfl | rfl | rfl | rfl <;> simp [mthfrTrapSet])
  · have h9_not_L1 : ∀ w ∈ L1, w ≠ some 9 := fun w hw heq ↦
      (List.nodup_append.mp (hEq1 ▸ hP.1.1.nodup)).2.2 (some 9) (heq ▸ hw) (some 9)
        (List.mem_cons_of_mem z h9R) rfl
    have hL_ne : L1 ≠ [] := fun hnil ↦ by
      have hh : z = none := Option.some.inj ((by rw [hEq1, hnil]; rfl : P.head? = some z).symm.trans
        hP.1.2.1)
      rcases hz' with rfl | rfl | rfl | rfl <;> simp at hh
    have hL_hd : L1.head? = some none := by
      rw [← hP.1.2.1, hEq1]; exact (List.head?_append_of_ne_nil L1 hL_ne).symm
    have h8L1 : some 8 ∈ L1 := by
      rcases L1 with _ | ⟨a, Lrest⟩
      · exact absurd rfl hL_ne
      · obtain rfl : a = none := Option.some.inj hL_hd
        rcases Lrest with _ | ⟨b, _⟩
        · have hadj := (List.isChain_append.mp (hEq1 ▸ hP.1.1.isChain)).2.2 none (by simp) z rfl
          rw [oneCarbonMthfrAugDigraph_def, augmentedDigraph_adj_none_iff] at hadj
          rcases hadj with hz0 | ⟨m, hm⟩
          · rcases hz' with rfl | rfl | rfl | rfl <;> simp at hz0
          · rw [oneCarbonMthfrInputs_def] at hm
            fin_cases m <;> rcases hz' with rfl | rfl | rfl | rfl <;> exact absurd hm (by decide)
        · have hnb := (List.isChain_cons_cons.mp (List.isChain_append.mp
            (hEq1 ▸ hP.1.1.isChain)).1).1
          rw [oneCarbonMthfrAugDigraph_def, augmentedDigraph_adj_none_iff] at hnb
          rcases hnb with rfl | ⟨m, hm⟩
          · exact absurd List.mem_cons_self (List.nodup_cons.mp (List.nodup_append.mp
              (hEq1 ▸ hP.1.1.nodup)).1).1
          · rw [oneCarbonMthfrInputs_def] at hm
            fin_cases m
            · have hm8 : b = some oc_ch2 := by simpa using hm
              exact List.mem_cons_of_mem none (hm8 ▸ List.mem_cons_self)
            · have hm9 : b = some oc_mthf := by simpa using hm
              exact absurd (List.mem_cons_of_mem none (hm9 ▸ List.mem_cons_self))
                (fun h ↦ h9_not_L1 _ h rfl)
    exact (List.nodup_append.mp (hEq1 ▸ hP.1.1.nodup)).2.2 (some 8) h8L1 (some 8)
      (List.mem_cons_of_mem z h8R1) rfl

private lemma mthfr_isIOPath_of_list {o : Fin 17} {P : List (Option (Fin 17))}
    (hnd : P.Nodup) (hhd : P.head? = some none) (hlt : P.getLast? = some (some o))
    (hch : P.IsChain oneCarbonMthfrAugDigraph.Adj) (hlen : 2 ≤ P.length) :
    IsIOPath oneCarbonMthfrAugDigraph none (some o) P :=
  ⟨⟨⟨List.ne_nil_of_length_pos (by omega), hnd, hch⟩, hhd, hlt⟩, hlen⟩

private lemma mthfr_appendage_SCCs {o : Fin 17}
    (hApp : ∀ v : Option (Fin 17), IsAppendageNode oneCarbonMthfrAugDigraph none (some o) v →
      v = some 4 ∨ v = some 5 ∨ v = some 6 ∨ v = some 7 ∨ v = some 14)
    (h4 : IsAppendageNode oneCarbonMthfrAugDigraph none (some o) (some 4))
    (h5 : IsAppendageNode oneCarbonMthfrAugDigraph none (some o) (some 5))
    (h6 : IsAppendageNode oneCarbonMthfrAugDigraph none (some o) (some 6))
    (h7 : IsAppendageNode oneCarbonMthfrAugDigraph none (some o) (some 7)) :
    let G := oneCarbonMthfrAugDigraph
    let K_dhf : AppendageComponent G none (some o) :=
      (appendageSubnetwork G none (some o)).toSCC ⟨some 4, h4⟩
    let K_thf : AppendageComponent G none (some o) :=
      (appendageSubnetwork G none (some o)).toSCC ⟨some 5, h5⟩
    K_dhf.vertexSet = {some 4} ∧ K_thf.vertexSet = {some 5, some 6, some 7} ∧
      ∀ K : AppendageComponent G none (some o), K = K_dhf ∨ K = K_thf ∨
        ∃ h14 : IsAppendageNode G none (some o) (some 14),
          K = (appendageSubnetwork G none (some o)).toSCC ⟨some 14, h14⟩ := by
  intro G K_dhf K_thf
  have hno4 : ∀ u : appendageVertexSet G none (some o), u.1 ≠ some 4 →
      ¬ (appendageSubnetwork G none (some o)).Adj u ⟨some 4, h4⟩ := fun u hu h ↦ by
    have h4u : G.Adj u.1 (some 4) := Digraph.induce_adj.mp h
    rcases hApp u.1 u.2 with h' | h' | h' | h' | h' <;> rw [h'] at hu h4u
    exacts [hu rfl, absurd h4u (by decide), absurd h4u (by decide),
      absurd h4u (by decide), absurd h4u (by decide)]
  have h4_unique : ∀ {x : appendageVertexSet G none (some o)},
      ReflTransGen (appendageSubnetwork G none (some o)).Adj x ⟨some 4, h4⟩ → x.1 = some 4 := by
    intro x hx; rcases ReflTransGen.cases_tail hx with rfl | ⟨w, _, hw4⟩
    · rfl
    · by_cases hw : w.1 = some 4
      · exact absurd (by simpa [hw] using Digraph.induce_adj.mp hw4 :
          G.Adj (some 4) (some 4)) (by decide)
      · exact absurd hw4 (hno4 w hw)
  have h567_reach : ∀ {a b : appendageVertexSet G none (some o)},
      a.1 ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))) →
      b.1 ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))) →
      ReflTransGen (appendageSubnetwork G none (some o)).Adj a b := fun {a b} ha hb ↦ by
    have h56 : (appendageSubnetwork G none (some o)).Adj ⟨some 5, h5⟩ ⟨some 6, h6⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonMthfrAugDigraph.Adj (some 5) (some 6) by decide)
    have h65 : (appendageSubnetwork G none (some o)).Adj ⟨some 6, h6⟩ ⟨some 5, h5⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonMthfrAugDigraph.Adj (some 6) (some 5) by decide)
    have h67 : (appendageSubnetwork G none (some o)).Adj ⟨some 6, h6⟩ ⟨some 7, h7⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonMthfrAugDigraph.Adj (some 6) (some 7) by decide)
    have h76 : (appendageSubnetwork G none (some o)).Adj ⟨some 7, h7⟩ ⟨some 6, h6⟩ :=
      Digraph.induce_adj.mpr (show oneCarbonMthfrAugDigraph.Adj (some 7) (some 6) by decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [Subtype.ext (ha.trans hb.symm)]
    · obtain rfl : a = ⟨some 5, h5⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 6, h6⟩ := Subtype.ext hb; exact .single h56
    · obtain rfl : a = ⟨some 5, h5⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 7, h7⟩ := Subtype.ext hb; exact (ReflTransGen.single h56).tail h67
    · obtain rfl : a = ⟨some 6, h6⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 5, h5⟩ := Subtype.ext hb; exact .single h65
    · rw [Subtype.ext (ha.trans hb.symm)]
    · obtain rfl : a = ⟨some 6, h6⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 7, h7⟩ := Subtype.ext hb; exact .single h67
    · obtain rfl : a = ⟨some 7, h7⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 5, h5⟩ := Subtype.ext hb; exact (ReflTransGen.single h76).tail h65
    · obtain rfl : a = ⟨some 7, h7⟩ := Subtype.ext ha
      obtain rfl : b = ⟨some 6, h6⟩ := Subtype.ext hb; exact .single h76
    · rw [Subtype.ext (ha.trans hb.symm)]
  have hKdhf_set : K_dhf.vertexSet = {some 4} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ h4_unique (Digraph.SCC.reflTransGen_of_mem_carrier hc rfl),
      fun hv ↦ hv ▸ ⟨h4, rfl⟩⟩
  have hKthf_set : K_thf.vertexSet = {some 5, some 6, some 7} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rcases hApp v hv with rfl | rfl | rfl | rfl | rfl
      · have h54 : (some 5 : Option (Fin 17)) = some 4 :=
          h4_unique (Digraph.SCC.reflTransGen_of_mem_carrier rfl hc)
        exact absurd h54 (by decide)
      · simp
      · simp
      · simp
      · have hw : ReflTransGen (appendageSubnetwork G none (some o)).Adj ⟨some 5, h5⟩
            ⟨some 14, hv⟩ := Digraph.SCC.reflTransGen_of_mem_carrier rfl hc
        rcases ReflTransGen.cases_tail hw with hEq | ⟨w, _, hw14⟩
        · have h145 : (some 14 : Option (Fin 17)) = some 5 := congrArg Subtype.val hEq
          exact absurd h145 (by decide)
        · have hw14G : G.Adj w.1 (some 14) := Digraph.induce_adj.mp hw14
          rcases hApp w.1 w.2 with h' | h' | h' | h' | h' <;> rw [h'] at hw14G <;>
            exact absurd hw14G (by decide)
    · have hv_app : IsAppendageNode G none (some o) v := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      exact ⟨hv_app, Digraph.toSCC_eq_iff.mpr ⟨h567_reach hv (by simp), h567_reach (by simp) hv⟩⟩
  refine ⟨hKdhf_set, hKthf_set, fun K ↦ ?_⟩
  obtain ⟨x, hx⟩ := K.carrier_nonempty
  rcases hApp x.1 x.2 with hx4 | hx5 | hx6 | hx7 | hx14
  · exact .inl (hx.symm.trans (congrArg _ (Subtype.ext hx4)))
  · exact .inr (.inl (hx.symm.trans (congrArg _ (Subtype.ext hx5))))
  · exact .inr (.inl (hx.symm.trans (Digraph.toSCC_eq_iff.mpr ⟨h567_reach (by simp [hx6]) (by simp),
      h567_reach (by simp) (by simp [hx6])⟩)))
  · exact .inr (.inl (hx.symm.trans (Digraph.toSCC_eq_iff.mpr ⟨h567_reach (by simp [hx7]) (by simp),
      h567_reach (by simp) (by simp [hx7])⟩)))
  · exact .inr (.inr ⟨hx14 ▸ x.2, hx.symm.trans (congrArg _ (Subtype.ext hx14))⟩)

private lemma mthfr_cho_penultimate_pc :
    ∀ {L : List (Option (Fin 17))}, L.IsChain oneCarbonMthfrAugDigraph.Adj →
      L.getLast? = some (some oc_cho) → 2 ≤ L.length → some oc_pc ∈ L
  | [], _, _, hlen => by simp at hlen
  | [_], _, _, hlen => by simp at hlen
  | [a, b], hch, hlast, _ => by
    obtain rfl : b = some oc_cho := Option.some.inj hlast
    have hadj := (List.isChain_cons_cons.mp hch).1
    have ha : a = some oc_pc := by
      rcases a with _ | j
      · exact absurd hadj (by decide)
      · revert hadj; fin_cases j <;> decide
    simp [ha]
  | _ :: b :: c :: rest, hch, hlast, _ =>
    List.mem_cons_of_mem _ (mthfr_cho_penultimate_pc (List.isChain_cons_cons.mp hch).2
      (by simpa [List.getLast?_cons_cons] using hlast) (by simp))

private lemma mthfr_cho_avoids_betald {P : List (Option (Fin 17))}
    (hP : IsIOPath oneCarbonMthfrAugDigraph none (some oc_cho) P) : some oc_betald ∉ P := by
  intro h14; obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp h14
  have hL_ne : L ≠ [] := fun hnil ↦ by
    have := Option.some.inj ((by rw [hEq, hnil]; rfl : P.head? = some (some 14)).symm.trans
      hP.1.2.1)
    simp at this
  have hadj : oneCarbonMthfrAugDigraph.Adj (L.getLast hL_ne) (some 14) :=
    (List.isChain_append.mp (hEq ▸ hP.1.1.isChain)).2.2 _ (List.getLast?_eq_some_getLast hL_ne)
      (some 14) rfl
  have hL15 : L.getLast hL_ne = some 15 := by
    rcases hx : L.getLast hL_ne with _ | j
    · rw [hx] at hadj; exact absurd hadj (by decide)
    · rw [hx] at hadj; revert hadj; fin_cases j <;> decide
  have h15L : some 15 ∈ L := hL15 ▸ List.getLast_mem hL_ne
  have h15R : some 15 ∈ some (14 : Fin 17) :: R := by
    have hlast : some (15 : Fin 17) ∈ P := List.mem_of_getLast? hP.1.2.2
    rw [hEq] at hlast
    exact (List.mem_append.mp hlast).resolve_left fun h ↦
      (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 (some 15) h (some 15)
        (List.mem_cons_of_mem _ (by
          have hlast_R : (some (14 : Fin 17) :: R).getLast? = some (some 15) :=
            (List.getLast?_append_of_ne_nil L (List.cons_ne_nil _ _)).symm.trans
              (hEq ▸ hP.1.2.2)
          rcases R with _ | ⟨r0, rs⟩
          · simp at hlast_R
          · exact List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlast_R))) rfl
  exact (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 (some 15) h15L (some 15) h15R rfl

/-- **Classification for `MTHFR → cho` (Fig. 15A)**: `superSimpleOrderCount = 3`
(`MTHFR < mthf < pc < cho`), 9 simple non-super-simple nodes (`met, sam, sah, hcy, ch2, gnmt,
gnmtf, fgnmtf, bet`), appendage `{dhf, thf, fthf, ch, bet-ald}` with `A₁ = {bet-ald}` no-cycle and
`{dhf}`, `{thf, fthf, ch}` cycle-attached to `L'(MTHFR, mthf)` (7 nodes), `L'(mthf, pc)` (10
nodes), and `L'(pc, cho)` (2 nodes). -/
theorem oneCarbon_mthfr_cho_classification :
    let G := oneCarbonMthfrAugDigraph
    superSimpleOrderCount G none (some oc_cho) = 3 ∧
      (∀ v, IsSuperSimpleNode G none (some oc_cho) v ↔
        v = none ∨ v = some oc_mthf ∨ v = some oc_pc ∨ v = some oc_cho) ∧
      (∀ v, IsSimpleNode G none (some oc_cho) v ↔
        v ≠ some oc_dhf ∧ v ≠ some oc_thf ∧ v ≠ some oc_fthf ∧ v ≠ some oc_ch ∧
          v ≠ some oc_betald) ∧
      (∀ v, IsAppendageNode G none (some oc_cho) v ↔
        v = some oc_dhf ∨ v = some oc_thf ∨ v = some oc_fthf ∨ v = some oc_ch ∨
          v = some oc_betald) ∧
      ∃ (j₀ j₁ j₂ : Fin (superSimpleOrderCount G none (some oc_cho)))
        (K_bet K_dhf K_thf : AppendageComponent G none (some oc_cho)),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧ j₂.1 = 2 ∧
        K_bet.vertexSet = {some oc_betald} ∧
        SatisfiesNoCycleCondition G none (some oc_cho) K_bet ∧
        K_dhf.vertexSet = {some oc_dhf} ∧
        ¬ SatisfiesNoCycleCondition G none (some oc_cho) K_dhf ∧
        K_thf.vertexSet = {some oc_thf, some oc_fthf, some oc_ch} ∧
        ¬ SatisfiesNoCycleCondition G none (some oc_cho) K_thf ∧
        (∀ K : AppendageComponent G none (some oc_cho), K = K_bet ∨ K = K_dhf ∨ K = K_thf) ∧
        attachedStructuralIdx G none (some oc_cho) K_bet = none ∧
        attachedStructuralIdx G none (some oc_cho) K_dhf = some j₀ ∧
        attachedStructuralIdx G none (some oc_cho) K_thf = some j₀ ∧
        superSimpleStructuralVertexSet G none (some oc_cho) j₀ =
          {none, some oc_dhf, some oc_thf, some oc_fthf, some oc_ch, some oc_ch2,
           some oc_mthf} ∧
        superSimpleStructuralVertexSet G none (some oc_cho) j₁ =
          {some oc_met, some oc_sam, some oc_sah, some oc_hcy, some oc_mthf, some oc_gnmt,
           some oc_gnmtf, some oc_fgnmtf, some oc_bet, some oc_pc} ∧
        superSimpleStructuralVertexSet G none (some oc_cho) j₂ = {some oc_pc, some oc_cho} := by
  intro G
  let P_fast : List (Option (Fin 17)) := [none, some 9, some 1, some 16, some 15]
  let P_avoid1 : List (Option (Fin 17)) := [none, some 9, some 3, some 2, some 16, some 15]
  let P_all1 : List (Option (Fin 17)) :=
    [none, some 8, some 9, some 0, some 1, some 2, some 16, some 15]
  let P_all2 : List (Option (Fin 17)) :=
    [none, some 9, some 10, some 11, some 1, some 16, some 15]
  let P_all3 : List (Option (Fin 17)) :=
    [none, some 9, some 12, some 11, some 1, some 16, some 15]
  let P_all4 : List (Option (Fin 17)) :=
    [none, some 9, some 1, some 13, some 3, some 2, some 16, some 15]
  have hP_fast := mthfr_isIOPath_of_list (o := oc_cho) (P := P_fast) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_av1 := mthfr_isIOPath_of_list (o := oc_cho) (P := P_avoid1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_1 := mthfr_isIOPath_of_list (o := oc_cho) (P := P_all1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_2 := mthfr_isIOPath_of_list (o := oc_cho) (P := P_all2) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_3 := mthfr_isIOPath_of_list (o := oc_cho) (P := P_all3) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_4 := mthfr_isIOPath_of_list (o := oc_cho) (P := P_all4) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  classical
  have hne : (none : Option (Fin 17)) ≠ some oc_cho := Option.some_ne_none _ |>.symm
  have hdown : IsDownstream G none (some oc_cho) :=
    (oneCarbon_coreVertexSet_all.2.2.1.1 (some oc_cho)).1
  have hTrap : some oc_cho ∉ mthfrTrapSet := by
    simp only [mthfrTrapSet, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hSimp : ∀ v, IsSimpleNode G none (some oc_cho) v ↔
      v ≠ some oc_dhf ∧ v ≠ some oc_thf ∧ v ≠ some oc_fthf ∧ v ≠ some oc_ch ∧
        v ≠ some oc_betald := fun v ↦ by
    rcases v with _ | j
    · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
    · fin_cases j
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_avoid1, hP_av1, by simp [P_avoid1]⟩ (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
      · exact iff_of_true ⟨P_all2, hP_2, by simp [P_all2]⟩ (by decide)
      · exact iff_of_true ⟨P_all2, hP_2, by simp [P_all2]⟩ (by decide)
      · exact iff_of_true ⟨P_all3, hP_3, by simp [P_all3]⟩ (by decide)
      · exact iff_of_true ⟨P_all4, hP_4, by simp [P_all4]⟩ (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_cho_avoids_betald hP hm) (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
  have hSS : ∀ v, IsSuperSimpleNode G none (some oc_cho) v ↔
      v = none ∨ v = some oc_mthf ∨ v = some oc_pc ∨ v = some oc_cho := fun v ↦ by
    rcases v with _ | j
    · exact iff_of_true (isSuperSimpleNode_input hne hdown) (by simp)
    · by_cases h9 : j = oc_mthf
      · subst h9
        exact iff_of_true ⟨(hSimp (some 9)).mpr (by decide),
          fun _ hP ↦ mthfr_some9_mem_isIOPath hTrap hP⟩ (by decide)
      · by_cases h16 : j = oc_pc
        · subst h16
          exact iff_of_true ⟨(hSimp (some 16)).mpr (by decide),
            fun _ hP ↦ mthfr_cho_penultimate_pc hP.1.1.isChain hP.1.2.2 hP.2⟩ (by decide)
        · by_cases h15 : j = oc_cho
          · subst h15; exact iff_of_true (isSuperSimpleNode_output hne hdown) (by simp)
          · by_cases h1 : j = oc_sam
            · subst h1
              exact iff_of_false (fun h ↦ by
                have hm := h.2 P_avoid1 hP_av1
                exact absurd hm (by decide)) (by decide)
            · refine iff_of_false (fun h ↦ ?_) (by simp [h9, h16, h15])
              have hm := h.2 P_fast hP_fast
              simp [P_fast, h9, h1, h16, h15] at hm
  have hApp : ∀ v, IsAppendageNode G none (some oc_cho) v ↔
      v = some oc_dhf ∨ v = some oc_thf ∨ v = some oc_fthf ∨ v = some oc_ch ∨
        v = some oc_betald := fun v ↦ by
    rw [isAppendageNode_iff, hSimp]; rcases v with _ | j
    · decide
    · fin_cases j <;> decide
  obtain ⟨hq, hcast, hseq⟩ := superSimpleSeq_eq_of_list hne hdown 3 [none, some 9, some 16, some 15]
    (by decide) rfl
    (fun v ↦ by rw [hSS v]; rcases v with _ | j <;> [decide; fin_cases j <;> decide])
    P_fast hP_fast (by
      intro u hu v hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        revert huv <;> decide)
  let j₀ : Fin (superSimpleOrderCount G none (some oc_cho)) := ⟨0, by rw [hq]; omega⟩
  let j₁ : Fin (superSimpleOrderCount G none (some oc_cho)) := ⟨1, by rw [hq]; omega⟩
  let j₂ : Fin (superSimpleOrderCount G none (some oc_cho)) := ⟨2, by rw [hq]; omega⟩
  have hj0_int : some oc_ch2 ∈ simpleInterval G none (some oc_cho) j₀ :=
    mem_simpleInterval_of_isIOPath_between hne hdown j₀ hP_1 (L := []) (M := [some 8])
      (R := [some 0, some 1, some 2, some 16, some 15]) (by rw [hseq, hseq]; rfl) (by simp)
  have hj1_int : ∀ v : Option (Fin 17),
      v ∈ ({some 0, some 1, some 2, some 3, some 10, some 11, some 12, some 13} :
        Set (Option (Fin 17))) → v ∈ simpleInterval G none (some oc_cho) j₁ := by
    have hmem (P : List (Option (Fin 17))) (hP : IsIOPath G none (some oc_cho) P)
        (L M R : List (Option (Fin 17)))
        (hEq : P = L ++ (some 9 : Option (Fin 17)) :: (M ++ (some 16 : Option (Fin 17)) :: R))
        {v : Option (Fin 17)} (hv : v ∈ M) : v ∈ simpleInterval G none (some oc_cho) j₁ :=
      mem_simpleInterval_of_isIOPath_between hne hdown j₁ hP (by rw [hseq, hseq]; exact hEq) hv
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem P_all1 hP_1 [none, some 8] [some 0, some 1, some 2] [some 15] rfl (by simp)
    · exact hmem P_fast hP_fast [none] [some 1] [some 15] rfl (by simp)
    · exact hmem P_avoid1 hP_av1 [none] [some 3, some 2] [some 15] rfl (by simp)
    · exact hmem P_avoid1 hP_av1 [none] [some 3, some 2] [some 15] rfl (by simp)
    · exact hmem P_all2 hP_2 [none] [some 10, some 11, some 1] [some 15] rfl (by simp)
    · exact hmem P_all2 hP_2 [none] [some 10, some 11, some 1] [some 15] rfl (by simp)
    · exact hmem P_all3 hP_3 [none] [some 12, some 11, some 1] [some 15] rfl (by simp)
    · exact hmem P_all4 hP_4 [none] [some 1, some 13, some 3, some 2] [some 15] rfl (by simp)
  have h4_app : IsAppendageNode G none (some oc_cho) (some 4) := (hApp _).mpr (.inl rfl)
  have h5_app : IsAppendageNode G none (some oc_cho) (some 5) := (hApp _).mpr (.inr (.inl rfl))
  have h6_app : IsAppendageNode G none (some oc_cho) (some 6) :=
    (hApp _).mpr (.inr (.inr (.inl rfl)))
  have h7_app : IsAppendageNode G none (some oc_cho) (some 7) :=
    (hApp _).mpr (.inr (.inr (.inr (.inl rfl))))
  have h14_app : IsAppendageNode G none (some oc_cho) (some 14) :=
    (hApp _).mpr (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨hKdhf_set, hKthf_set, hK_cases⟩ :=
    mthfr_appendage_SCCs (fun v hv ↦ (hApp v).mp hv) h4_app h5_app h6_app h7_app
  let K_dhf : AppendageComponent G none (some oc_cho) :=
    (appendageSubnetwork G none (some oc_cho)).toSCC ⟨some 4, h4_app⟩
  let K_thf : AppendageComponent G none (some oc_cho) :=
    (appendageSubnetwork G none (some oc_cho)).toSCC ⟨some 5, h5_app⟩
  let K_bet : AppendageComponent G none (some oc_cho) :=
    (appendageSubnetwork G none (some oc_cho)).toSCC ⟨some 14, h14_app⟩
  change K_dhf.vertexSet = {some 4} at hKdhf_set
  change K_thf.vertexSet = {some 5, some 6, some 7} at hKthf_set
  have hK_all : ∀ K : AppendageComponent G none (some oc_cho),
      K = K_bet ∨ K = K_dhf ∨ K = K_thf := fun K ↦ by
    rcases hK_cases K with rfl | rfl | ⟨_, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl rfl
  have hKbet_set : K_bet.vertexSet = {some 14} := by
    ext v; refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨h14_app, rfl⟩⟩
    have hw : ReflTransGen (appendageSubnetwork G none (some oc_cho)).Adj ⟨some 14, h14_app⟩
        ⟨v, hv⟩ := (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hc)).2
    rcases ReflTransGen.cases_head hw with hEq | ⟨w, h14w, _⟩
    · exact (congrArg Subtype.val hEq).symm
    · have h14wG : G.Adj (some 14) w.1 := Digraph.induce_adj.mp h14w
      rcases (hApp w.1).mp w.2 with h' | h' | h' | h' | h' <;> rw [h'] at h14wG <;>
        exact absurd h14wG (by decide)
  have hSat_bet : SatisfiesNoCycleCondition G none (some oc_cho) K_bet :=
    noCycle_of_in_superSimple hne hdown K_bet fun x hx u hu ↦ by
      have hx14 : x.1 = some 14 := by simpa [hKbet_set] using hx
      rw [hx14] at hu
      have hu15 : u = some 15 := by
        rcases u with _ | j
        · exact absurd hu (by decide)
        · revert hu; fin_cases j <;> decide
      exact (hSS u).mpr (by simp [hu15])
  have hAtt_bet : attachedStructuralIdx G none (some oc_cho) K_bet = none :=
    attachedStructuralIdx_eq_none_of_satisfies hSat_bet
  let S_nss : Set (Option (Fin 17)) := {x | ¬ IsSuperSimpleNode G none (some oc_cho) x}
  have h4_nss : (some 4 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  have h5_nss : (some 5 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  have h8_nss : (some 8 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  let cyc4 : List {x : Option (Fin 17) // x ∈ S_nss} :=
    [⟨some 8, h8_nss⟩, ⟨some 4, h4_nss⟩, ⟨some 5, h5_nss⟩]
  have hCyc4 : (G.induce S_nss).IsDirectedCycle cyc4 :=
    isDirectedCycle_of_walk_triple ⟨some 8, h8_nss⟩ ⟨some 4, h4_nss⟩ ⟨some 5, h5_nss⟩
      (fun h ↦ by cases h)
      (fun h ↦ by cases h)
      (fun h ↦ by cases h)
      (show oneCarbonMthfrAugDigraph.Adj (some 8) (some 4) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 4) (some 5) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 5) (some 8) by decide)
  let cyc5 : List {x : Option (Fin 17) // x ∈ S_nss} := [⟨some 8, h8_nss⟩, ⟨some 5, h5_nss⟩]
  have hCyc5 : (G.induce S_nss).IsDirectedCycle cyc5 :=
    isDirectedCycle_of_walk_pair ⟨some 8, h8_nss⟩ ⟨some 5, h5_nss⟩
      (fun h ↦ by cases h)
      (show oneCarbonMthfrAugDigraph.Adj (some 8) (some 5) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 5) (some 8) by decide)
  have hNot_dhf : ¬ SatisfiesNoCycleCondition G none (some oc_cho) K_dhf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_dhf).mpr
      ⟨cyc4, hCyc4, ⟨⟨some 4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩⟩
  have hNot_thf : ¬ SatisfiesNoCycleCondition G none (some oc_cho) K_thf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_thf).mpr
      ⟨cyc5, hCyc5, ⟨⟨some 5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩⟩
  have hAtt_dhf : attachedStructuralIdx G none (some oc_cho) K_dhf = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_dhf j₀).mpr
      ⟨hNot_dhf, cyc4, hCyc4, ⟨⟨some 4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc4], hj0_int⟩⟩
  have hAtt_thf : attachedStructuralIdx G none (some oc_cho) K_thf = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_thf j₀).mpr
      ⟨hNot_thf, cyc5, hCyc5, ⟨⟨some 5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc5], hj0_int⟩⟩
  have hmem_st (j : Fin (superSimpleOrderCount G none (some oc_cho))) (v : Option (Fin 17)) :
      v ∈ superSimpleStructuralVertexSet G none (some oc_cho) j ↔
        v = superSimpleSeq G none (some oc_cho) j.castSucc ∨
        v = superSimpleSeq G none (some oc_cho) j.succ ∨
        (j = j₀ ∧ (v = some 8 ∨ v = some 4 ∨
          v ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))))) ∨
        (j = j₁ ∧ v ∈ ({some 0, some 1, some 2, some 3, some 10, some 11, some 12, some 13} :
          Set (Option (Fin 17)))) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro (hv | ⟨K, hK, hvK⟩)
      · have h1 := (hSimp v).mp (isSimpleNode_of_mem_simpleInterval hv)
        have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv; rw [hSS] at h2
        by_cases hv8 : v = some oc_ch2
        · subst hv8; exact .inl ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
            (pairwise_disjoint_simpleInterval hne hdown hne') hv hj0_int, .inl rfl⟩
        · have hvs : v ∈ ({some 0, some 1, some 2, some 3, some 10, some 11, some 12, some 13} :
              Set (Option (Fin 17))) := by
            rcases v with _ | k
            · exact absurd (.inl rfl) h2
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq,
                reduceCtorEq, false_or, ne_eq, Fin.ext_iff] at h1 h2 hv8 ⊢
              change k.1 ≠ 4 ∧ k.1 ≠ 5 ∧ k.1 ≠ 6 ∧ k.1 ≠ 7 ∧ k.1 ≠ 14 at h1
              change ¬(k.1 = 9 ∨ k.1 = 16 ∨ k.1 = 15) at h2
              change k.1 ≠ 8 at hv8
              omega
          exact .inr ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
            (pairwise_disjoint_simpleInterval hne hdown hne') hv (hj1_int v hvs), hvs⟩
      · rcases hK_all K with rfl | rfl | rfl
        · rw [hAtt_bet] at hK; cases hK
        · rw [hAtt_dhf] at hK
          exact .inl ⟨(Option.some.inj hK).symm, .inr (.inl (by simpa [hKdhf_set] using hvK))⟩
        · rw [hAtt_thf] at hK
          exact .inl ⟨(Option.some.inj hK).symm, .inr (.inr (by simpa [hKthf_set] using hvK))⟩
    · rintro (⟨rfl, rfl | rfl | hv5⟩ | ⟨rfl, hvs⟩)
      · exact .inl hj0_int
      · exact .inr ⟨K_dhf, hAtt_dhf, by simp [hKdhf_set]⟩
      · exact .inr ⟨K_thf, hAtt_thf, by simp [hKthf_set, hv5]⟩
      · exact .inl (hj1_int v hvs)
  have hV (k : Fin 3) (S : Set (Option (Fin 17)))
      (hdec : ∀ v : Option (Fin 17), (v = ([none, some 9, some 16, some 15] :
          List (Option (Fin 17)))[k.1]'(by simp; omega) ∨
        v = ([none, some 9, some 16, some 15] :
          List (Option (Fin 17)))[k.1 + 1]'(by simp; omega) ∨
        (k.1 = 0 ∧ (v = some 8 ∨ v = some 4 ∨
          v ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))))) ∨
        (k.1 = 1 ∧ v ∈ ({some 0, some 1, some 2, some 3, some 10, some 11, some 12, some 13} :
          Set (Option (Fin 17))))) ↔ v ∈ S) :
      superSimpleStructuralVertexSet G none (some oc_cho) (k.cast hq.symm) = S := by
    ext v; rw [hmem_st, hseq, hseq, show (k.cast hq.symm = j₀) ↔ k.1 = 0 from Fin.ext_iff,
      show (k.cast hq.symm = j₁) ↔ k.1 = 1 from Fin.ext_iff]
    exact hdec v
  refine ⟨hq, hSS, hSimp, hApp, j₀, j₁, j₂, K_bet, K_dhf, K_thf, rfl, rfl, rfl,
    hKbet_set, hSat_bet, hKdhf_set, hNot_dhf, hKthf_set, hNot_thf, hK_all,
    hAtt_bet, hAtt_dhf, hAtt_thf,
    hV 0 _ (fun v ↦ by rcases v with _ | m <;> [decide; fin_cases m <;> decide]),
    hV 1 _ (fun v ↦ by rcases v with _ | m <;> [decide; fin_cases m <;> decide]),
    hV 2 _ (fun v ↦ by rcases v with _ | m <;> [decide; fin_cases m <;> decide])⟩

/-- **Classification for `MTHFR → hcy` (Fig. 15B)**: `superSimpleOrderCount = 2`
(`MTHFR < mthf < hcy`), 11 simple non-super-simple nodes, appendage `{dhf, thf, fthf, ch}`
split into `{dhf}` and `{thf, fthf, ch}` (both cycle-attached to `L'(MTHFR, mthf)`), 0 no-cycle
appendage blocks, and structural blocks `L'(MTHFR, mthf)` (7 nodes) and `L'(mthf, hcy)` (12 nodes:
`{met, sam, sah, hcy, mthf, gnmt, gnmtf, fgnmtf, bet, bet-ald, cho, pc}`). -/
theorem oneCarbon_mthfr_hcy_classification :
    let G := oneCarbonMthfrAugDigraph
    superSimpleOrderCount G none (some oc_hcy) = 2 ∧
      (∀ v, IsSuperSimpleNode G none (some oc_hcy) v ↔
        v = none ∨ v = some oc_mthf ∨ v = some oc_hcy) ∧
      (∀ v, IsSimpleNode G none (some oc_hcy) v ↔
        v ≠ some oc_dhf ∧ v ≠ some oc_thf ∧ v ≠ some oc_fthf ∧ v ≠ some oc_ch) ∧
      (∀ v, IsAppendageNode G none (some oc_hcy) v ↔
        v = some oc_dhf ∨ v = some oc_thf ∨ v = some oc_fthf ∨ v = some oc_ch) ∧
      (∀ K : AppendageComponent G none (some oc_hcy),
        ¬ SatisfiesNoCycleCondition G none (some oc_hcy) K) ∧
      ∃ (j₀ j₁ : Fin (superSimpleOrderCount G none (some oc_hcy)))
        (K_dhf K_thf : AppendageComponent G none (some oc_hcy)),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧
        K_dhf.vertexSet = {some oc_dhf} ∧
        K_thf.vertexSet = {some oc_thf, some oc_fthf, some oc_ch} ∧
        (∀ K : AppendageComponent G none (some oc_hcy), K = K_dhf ∨ K = K_thf) ∧
        attachedStructuralIdx G none (some oc_hcy) K_dhf = some j₀ ∧
        attachedStructuralIdx G none (some oc_hcy) K_thf = some j₀ ∧
        superSimpleStructuralVertexSet G none (some oc_hcy) j₀ =
          {none, some oc_dhf, some oc_thf, some oc_fthf, some oc_ch, some oc_ch2,
           some oc_mthf} ∧
        superSimpleStructuralVertexSet G none (some oc_hcy) j₁ =
          {some oc_met, some oc_sam, some oc_sah, some oc_hcy, some oc_mthf, some oc_gnmt,
           some oc_gnmtf, some oc_fgnmtf, some oc_bet, some oc_betald, some oc_cho,
           some oc_pc} := by
  intro G
  let P_fast : List (Option (Fin 17)) := [none, some 9, some 3]
  let P_all1 : List (Option (Fin 17)) := [none, some 8, some 9, some 0, some 1, some 2, some 3]
  let P_all2 : List (Option (Fin 17)) := [none, some 9, some 10, some 11, some 2, some 3]
  let P_all3 : List (Option (Fin 17)) := [none, some 9, some 12, some 11, some 2, some 3]
  let P_all4 : List (Option (Fin 17)) :=
    [none, some 9, some 1, some 16, some 15, some 14, some 13, some 3]
  have hP_fast := mthfr_isIOPath_of_list (o := oc_hcy) (P := P_fast) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_1 := mthfr_isIOPath_of_list (o := oc_hcy) (P := P_all1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_2 := mthfr_isIOPath_of_list (o := oc_hcy) (P := P_all2) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_3 := mthfr_isIOPath_of_list (o := oc_hcy) (P := P_all3) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hP_4 := mthfr_isIOPath_of_list (o := oc_hcy) (P := P_all4) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  classical
  have hne : (none : Option (Fin 17)) ≠ some oc_hcy := Option.some_ne_none _ |>.symm
  have hdown : IsDownstream G none (some oc_hcy) :=
    (oneCarbon_coreVertexSet_all.2.2.2.1.1 (some oc_hcy)).1
  have hTrap : some oc_hcy ∉ mthfrTrapSet := by
    simp only [mthfrTrapSet, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hSimp : ∀ v, IsSimpleNode G none (some oc_hcy) v ↔
      v ≠ some oc_dhf ∧ v ≠ some oc_thf ∧ v ≠ some oc_fthf ∧ v ≠ some oc_ch := fun v ↦ by
    rcases v with _ | j
    · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
    · fin_cases j
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_false (fun ⟨_, hP, hm⟩ ↦ mthfr_trap_avoids_inner hTrap hP
          (by simp [mthfrInnerSet]) hm) (by decide)
      · exact iff_of_true ⟨P_all1, hP_1, by simp [P_all1]⟩ (by decide)
      · exact iff_of_true ⟨P_fast, hP_fast, by simp [P_fast]⟩ (by decide)
      · exact iff_of_true ⟨P_all2, hP_2, by simp [P_all2]⟩ (by decide)
      · exact iff_of_true ⟨P_all2, hP_2, by simp [P_all2]⟩ (by decide)
      · exact iff_of_true ⟨P_all3, hP_3, by simp [P_all3]⟩ (by decide)
      · exact iff_of_true ⟨P_all4, hP_4, by simp [P_all4]⟩ (by decide)
      · exact iff_of_true ⟨P_all4, hP_4, by simp [P_all4]⟩ (by decide)
      · exact iff_of_true ⟨P_all4, hP_4, by simp [P_all4]⟩ (by decide)
      · exact iff_of_true ⟨P_all4, hP_4, by simp [P_all4]⟩ (by decide)
  have hSS : ∀ v, IsSuperSimpleNode G none (some oc_hcy) v ↔
      v = none ∨ v = some oc_mthf ∨ v = some oc_hcy := fun v ↦ by
    rcases v with _ | j
    · exact iff_of_true (isSuperSimpleNode_input hne hdown) (by simp)
    · by_cases h9 : j = oc_mthf
      · subst h9
        exact iff_of_true ⟨(hSimp (some 9)).mpr (by decide),
          fun _ hP ↦ mthfr_some9_mem_isIOPath hTrap hP⟩ (by decide)
      · by_cases h3 : j = oc_hcy
        · subst h3; exact iff_of_true (isSuperSimpleNode_output hne hdown) (by simp)
        · refine iff_of_false (fun h ↦ ?_) (by simp [h9, h3])
          have hm := h.2 P_fast hP_fast
          simp [P_fast, h9, h3] at hm
  have hApp : ∀ v, IsAppendageNode G none (some oc_hcy) v ↔
      v = some oc_dhf ∨ v = some oc_thf ∨ v = some oc_fthf ∨ v = some oc_ch := fun v ↦ by
    rw [isAppendageNode_iff, hSimp]; rcases v with _ | j
    · decide
    · fin_cases j <;> decide
  obtain ⟨hq, hcast, hseq⟩ := superSimpleSeq_eq_of_list hne hdown 2 [none, some 9, some 3]
    (by decide) rfl
    (fun v ↦ by rw [hSS v]; rcases v with _ | j <;> [decide; fin_cases j <;> decide])
    P_fast hP_fast (by
      intro u hu v hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        revert huv <;> decide)
  let j₀ : Fin (superSimpleOrderCount G none (some oc_hcy)) := ⟨0, by rw [hq]; omega⟩
  let j₁ : Fin (superSimpleOrderCount G none (some oc_hcy)) := ⟨1, by rw [hq]; omega⟩
  have hj0_int : some oc_ch2 ∈ simpleInterval G none (some oc_hcy) j₀ :=
    mem_simpleInterval_of_isIOPath_between hne hdown j₀ hP_1 (L := []) (M := [some 8])
      (R := [some 0, some 1, some 2, some 3]) (by rw [hseq, hseq]; rfl) (by simp)
  have hj1_int : ∀ v : Option (Fin 17),
      v ∈ ({some 0, some 1, some 2, some 10, some 11, some 12, some 13, some 14, some 15, some 16} :
        Set (Option (Fin 17))) → v ∈ simpleInterval G none (some oc_hcy) j₁ := by
    have hmem (P : List (Option (Fin 17))) (hP : IsIOPath G none (some oc_hcy) P)
        (L M R : List (Option (Fin 17)))
        (hEq : P = L ++ (some 9 : Option (Fin 17)) :: (M ++ (some 3 : Option (Fin 17)) :: R))
        {v : Option (Fin 17)} (hv : v ∈ M) : v ∈ simpleInterval G none (some oc_hcy) j₁ :=
      mem_simpleInterval_of_isIOPath_between hne hdown j₁ hP (by rw [hseq, hseq]; exact hEq) hv
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem P_all1 hP_1 [none, some 8] [some 0, some 1, some 2] [] rfl (by simp)
    · exact hmem P_all1 hP_1 [none, some 8] [some 0, some 1, some 2] [] rfl (by simp)
    · exact hmem P_all1 hP_1 [none, some 8] [some 0, some 1, some 2] [] rfl (by simp)
    · exact hmem P_all2 hP_2 [none] [some 10, some 11, some 2] [] rfl (by simp)
    · exact hmem P_all2 hP_2 [none] [some 10, some 11, some 2] [] rfl (by simp)
    · exact hmem P_all3 hP_3 [none] [some 12, some 11, some 2] [] rfl (by simp)
    · exact hmem P_all4 hP_4 [none] [some 1, some 16, some 15, some 14, some 13] [] rfl (by simp)
    · exact hmem P_all4 hP_4 [none] [some 1, some 16, some 15, some 14, some 13] [] rfl (by simp)
    · exact hmem P_all4 hP_4 [none] [some 1, some 16, some 15, some 14, some 13] [] rfl (by simp)
    · exact hmem P_all4 hP_4 [none] [some 1, some 16, some 15, some 14, some 13] [] rfl (by simp)
  have h4_app : IsAppendageNode G none (some oc_hcy) (some 4) := (hApp _).mpr (.inl rfl)
  have h5_app : IsAppendageNode G none (some oc_hcy) (some 5) := (hApp _).mpr (.inr (.inl rfl))
  have h6_app : IsAppendageNode G none (some oc_hcy) (some 6) :=
    (hApp _).mpr (.inr (.inr (.inl rfl)))
  have h7_app : IsAppendageNode G none (some oc_hcy) (some 7) :=
    (hApp _).mpr (.inr (.inr (.inr rfl)))
  obtain ⟨hKdhf_set, hKthf_set, hK_cases⟩ := mthfr_appendage_SCCs
    (fun v hv ↦ by rcases (hApp v).mp hv with h | h | h | h <;> simp [h])
    h4_app h5_app h6_app h7_app
  let K_dhf : AppendageComponent G none (some oc_hcy) :=
    (appendageSubnetwork G none (some oc_hcy)).toSCC ⟨some 4, h4_app⟩
  let K_thf : AppendageComponent G none (some oc_hcy) :=
    (appendageSubnetwork G none (some oc_hcy)).toSCC ⟨some 5, h5_app⟩
  change K_dhf.vertexSet = {some 4} at hKdhf_set
  change K_thf.vertexSet = {some 5, some 6, some 7} at hKthf_set
  have hK_all : ∀ K : AppendageComponent G none (some oc_hcy), K = K_dhf ∨ K = K_thf := fun K ↦ by
    rcases hK_cases K with rfl | rfl | ⟨h14, _⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd ((hApp _).mp h14) (by decide)
  let S_nss : Set (Option (Fin 17)) := {x | ¬ IsSuperSimpleNode G none (some oc_hcy) x}
  have h4_nss : (some 4 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  have h5_nss : (some 5 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  have h8_nss : (some 8 : Option (Fin 17)) ∈ S_nss := fun h ↦ absurd ((hSS _).mp h) (by decide)
  let cyc4 : List {x : Option (Fin 17) // x ∈ S_nss} :=
    [⟨some 8, h8_nss⟩, ⟨some 4, h4_nss⟩, ⟨some 5, h5_nss⟩]
  have hCyc4 : (G.induce S_nss).IsDirectedCycle cyc4 :=
    isDirectedCycle_of_walk_triple ⟨some 8, h8_nss⟩ ⟨some 4, h4_nss⟩ ⟨some 5, h5_nss⟩
      (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
      (show oneCarbonMthfrAugDigraph.Adj (some 8) (some 4) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 4) (some 5) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 5) (some 8) by decide)
  let cyc5 : List {x : Option (Fin 17) // x ∈ S_nss} := [⟨some 8, h8_nss⟩, ⟨some 5, h5_nss⟩]
  have hCyc5 : (G.induce S_nss).IsDirectedCycle cyc5 :=
    isDirectedCycle_of_walk_pair ⟨some 8, h8_nss⟩ ⟨some 5, h5_nss⟩
      (fun h ↦ by cases h)
      (show oneCarbonMthfrAugDigraph.Adj (some 8) (some 5) by decide)
      (show oneCarbonMthfrAugDigraph.Adj (some 5) (some 8) by decide)
  have hNot_dhf : ¬ SatisfiesNoCycleCondition G none (some oc_hcy) K_dhf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_dhf).mpr
      ⟨cyc4, hCyc4, ⟨⟨some 4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩⟩
  have hNot_thf : ¬ SatisfiesNoCycleCondition G none (some oc_hcy) K_thf :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_thf).mpr
      ⟨cyc5, hCyc5, ⟨⟨some 5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩⟩
  have hAtt_dhf : attachedStructuralIdx G none (some oc_hcy) K_dhf = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_dhf j₀).mpr
      ⟨hNot_dhf, cyc4, hCyc4, ⟨⟨some 4, h4_nss⟩, by simp [cyc4], by simp [hKdhf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc4], hj0_int⟩⟩
  have hAtt_thf : attachedStructuralIdx G none (some oc_hcy) K_thf = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_thf j₀).mpr
      ⟨hNot_thf, cyc5, hCyc5, ⟨⟨some 5, h5_nss⟩, by simp [cyc5], by simp [hKthf_set]⟩,
        ⟨⟨some 8, h8_nss⟩, by simp [cyc5], hj0_int⟩⟩
  have hmem_st (j : Fin (superSimpleOrderCount G none (some oc_hcy))) (v : Option (Fin 17)) :
      v ∈ superSimpleStructuralVertexSet G none (some oc_hcy) j ↔
        v = superSimpleSeq G none (some oc_hcy) j.castSucc ∨
        v = superSimpleSeq G none (some oc_hcy) j.succ ∨
        (j = j₀ ∧ (v = some 8 ∨ v = some 4 ∨
          v ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))))) ∨
        (j = j₁ ∧ v ∈ ({some 0, some 1, some 2, some 10, some 11, some 12, some 13, some 14,
          some 15, some 16} : Set (Option (Fin 17)))) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro (hv | ⟨K, hK, hvK⟩)
      · have h1 := (hSimp v).mp (isSimpleNode_of_mem_simpleInterval hv)
        have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv; rw [hSS] at h2
        by_cases hv8 : v = some oc_ch2
        · subst hv8; exact .inl ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
            (pairwise_disjoint_simpleInterval hne hdown hne') hv hj0_int, .inl rfl⟩
        · have hvs : v ∈ ({some 0, some 1, some 2, some 10, some 11, some 12, some 13, some 14,
              some 15, some 16} : Set (Option (Fin 17))) := by
            rcases v with _ | k
            · exact absurd (.inl rfl) h2
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 hv8 ⊢
              revert h1 h2 hv8; fin_cases k <;> decide
          exact .inr ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
            (pairwise_disjoint_simpleInterval hne hdown hne') hv (hj1_int v hvs), hvs⟩
      · rcases hK_all K with rfl | rfl
        · rw [hAtt_dhf] at hK
          exact .inl ⟨(Option.some.inj hK).symm, .inr (.inl (by simpa [hKdhf_set] using hvK))⟩
        · rw [hAtt_thf] at hK
          exact .inl ⟨(Option.some.inj hK).symm, .inr (.inr (by simpa [hKthf_set] using hvK))⟩
    · rintro (⟨rfl, rfl | rfl | hv5⟩ | ⟨rfl, hvs⟩)
      · exact .inl hj0_int
      · exact .inr ⟨K_dhf, hAtt_dhf, by simp [hKdhf_set]⟩
      · exact .inr ⟨K_thf, hAtt_thf, by simp [hKthf_set, hv5]⟩
      · exact .inl (hj1_int v hvs)
  have hV (k : Fin 2) (S : Set (Option (Fin 17)))
      (hdec : ∀ v : Option (Fin 17), (v = ([none, some 9, some 3] :
          List (Option (Fin 17)))[k.1]'(by simp; omega) ∨
        v = ([none, some 9, some 3] :
          List (Option (Fin 17)))[k.1 + 1]'(by simp; omega) ∨
        (k.1 = 0 ∧ (v = some 8 ∨ v = some 4 ∨
          v ∈ ({some 5, some 6, some 7} : Set (Option (Fin 17))))) ∨
        (k.1 = 1 ∧ v ∈ ({some 0, some 1, some 2, some 10, some 11, some 12, some 13, some 14,
          some 15, some 16} : Set (Option (Fin 17))))) ↔ v ∈ S) :
      superSimpleStructuralVertexSet G none (some oc_hcy) (k.cast hq.symm) = S := by
    ext v; rw [hmem_st, hseq, hseq, show (k.cast hq.symm = j₀) ↔ k.1 = 0 from Fin.ext_iff,
      show (k.cast hq.symm = j₁) ↔ k.1 = 1 from Fin.ext_iff]
    exact hdec v
  refine ⟨hq, hSS, hSimp, hApp, fun K ↦ (hK_all K).elim (· ▸ hNot_dhf) (· ▸ hNot_thf),
    j₀, j₁, K_dhf, K_thf, rfl, rfl, hKdhf_set, hKthf_set, hK_all, hAtt_dhf, hAtt_thf,
    hV 0 _ (fun v ↦ by rcases v with _ | m <;> [decide; fin_cases m <;> decide]),
    hV 1 _ (fun v ↦ by rcases v with _ | m <;> [decide; fin_cases m <;> decide])⟩

end MthfrClassifications

end Papers.arxiv_2603_08882
