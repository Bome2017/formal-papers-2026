module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.NegativeResolutionLower
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Positive Resolution Space Lower Bound, `Peb_G[⊕]` Lower Bound, and Sharpness of In-Degree `≤ 2`

This module formalizes:
- The positive Resolution space lower bound from the proof of Theorem `thm:tree-pcs`
  (`newversion-3.tex:1840-1869`): for every finite acyclic digraph `G` with in-degree `≤ 2` and
  sink `z`, `Black(G, z) ≤ P-CS(Peb_G) = N-CS(\widehat{Peb_G})`;
- **Theorem L1790** (`blackPebblingPrice_le_nClauseSpace_pebXor`): for every finite acyclic
  digraph `G` with in-degree `≤ 2` and sink `z`, `Black(G, z) ≤ N-CS(Peb_G[⊕])`, obtained by
  restricting `Peb_G[⊕]` via `(v, false) ↦ true` to an exact renaming of `\widehat{Peb_G}`;
- The compiling **`K_{3,1}` sharpness counterexample** showing that the in-degree `≤ 2` sDAG
  hypothesis is necessary for `Black(G, z) ≤ P-CS(Peb_G) = N-CS(\widehat{Peb_G})`: on the star
  digraph `K_{3,1}` (3 sources pointing to sink `3`), `Black(K_{3,1}, 3) = 4` whereas
  `P-CS(Peb_{K_{3,1}}) = N-CS(\widehat{Peb_{K_{3,1}}}) ≤ 3`.

## Main results

* `Papers.arxiv_2608_06443.blackPebblingPrice_le_pClauseSpace_pebFormula`:
  `Black(G, z) ≤ P-CS(Peb_G)` for in-degree `≤ 2` DAGs.
* `Papers.arxiv_2608_06443.blackPebblingPrice_le_nClauseSpace_pebFormulaNeg`:
  `Black(G, z) ≤ N-CS(\widehat{Peb_G})` for in-degree `≤ 2` DAGs.
* `Papers.arxiv_2608_06443.blackPebblingPrice_le_nClauseSpace_pebXor`: Theorem L1790,
  `Black(G, z) ≤ N-CS(Peb_G[⊕])` for in-degree `≤ 2` DAGs.
* `Papers.arxiv_2608_06443.k31_black_gt_pClauseSpace`: `Black(K_{3,1}, 3) = 4` while
  `P-CS(Peb_{K_{3,1}}) = N-CS(\widehat{Peb_{K_{3,1}}}) ≤ 3`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section PositiveResolutionLowerBound

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- Helper: removing black pebbles down to a subset in `blackPebbleGame G k`. -/
private theorem exists_blackPebbleGame_remove_sub {G : Digraph V} {k : ℕ}
    {A B : Finset V} (hBA : B ⊆ A) (hA : A.card ≤ k) :
    ∃ ms, (blackPebbleGame G k).MTr A ms B := by
  induction h : (A \ B).card generalizing A with
  | zero =>
    obtain rfl : A = B :=
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)).antisymm hBA
    exact ⟨[], .refl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ : (A \ B).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨_, hxB⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨ms, hms⟩ := ih (A := A.erase x)
      (fun u hu => Finset.mem_erase.2 ⟨fun hux => hxB (hux ▸ hu), hBA hu⟩)
      (Finset.card_erase_le.trans hA)
      (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hx, h]; rfl)
    exact ⟨.remove x :: ms, .stepL ⟨.remove, Finset.card_erase_le.trans hA⟩ hms⟩

/-- Stateless pebble map for positive Resolution configurations of `pebFormula G z` on an
in-degree `≤ 2` DAG `G`:
- a positive unit clause `{(v, true)}` carries a pebble on `v`;
- a binary clause `{(u, false), (v, true)}` where `v` has a second predecessor `w ≠ u` carries a
  pebble on `w`;
- all other clauses carry no pebble. -/
private noncomputable def posClausePebble (G : Digraph V) (c : SetClause V) : Option V := by
  classical
  exact if h1 : ∃ v : V, c = {(v, true)} then some h1.choose
  else if h2 : ∃ u v w : V, c = {(u, false), (v, true)} ∧ G.Adj u v ∧ G.Adj w v ∧ w ≠ u then
    some h2.choose_spec.choose_spec.choose
  else none

/-- The set of black pebbles associated to a positive Resolution memory configuration `M`. -/
private noncomputable def posConfigPebbles (G : Digraph V) (M : Finset (SetClause V)) : Finset V :=
  M.biUnion fun c => (posClausePebble G c).toFinset

private theorem card_posConfigPebbles_le (G : Digraph V) (M : Finset (SetClause V)) :
    (posConfigPebbles G M).card ≤ M.card := by
  refine Finset.card_biUnion_le.trans ?_
  have h1 : ∀ c ∈ M, (posClausePebble G c).toFinset.card ≤ 1 := fun c _ => by
    cases posClausePebble G c <;> simp
  exact (Finset.sum_le_sum h1).trans (by simp)

private theorem posClausePebble_unit (G : Digraph V) (v : V) :
    posClausePebble G {(v, true)} = some v := by
  classical
  have h1 : ∃ x : V, ({(v, true)} : SetClause V) = {(x, true)} := ⟨v, rfl⟩
  simp only [posClausePebble, h1, ↓reduceDIte]
  have heq := h1.choose_spec
  have hm : (v, true) ∈ ({(h1.choose, true)} : SetClause V) :=
    heq ▸ Finset.mem_singleton_self _
  simp only [Finset.mem_singleton, Prod.mk.injEq, and_true] at hm
  exact congrArg some hm.symm

private theorem posClausePebble_pair_two (G : Digraph V)
    (hdeg : ∀ v : V, (predList G v).length ≤ 2)
    {u v w : V} (huv : G.Adj u v) (hwv : G.Adj w v) (hwu : w ≠ u) :
    posClausePebble G {(u, false), (v, true)} = some w := by
  classical
  have hnot1 : ¬ ∃ x : V, ({(u, false), (v, true)} : SetClause V) = {(x, true)} := by
    rintro ⟨x, heq⟩
    have hm := congrArg (fun S => (u, false) ∈ S) heq
    simp at hm
  have h2 : ∃ u' v' w' : V, ({(u, false), (v, true)} : SetClause V) = {(u', false), (v', true)} ∧
      G.Adj u' v' ∧ G.Adj w' v' ∧ w' ≠ u' := ⟨u, v, w, rfl, huv, hwv, hwu⟩
  simp only [posClausePebble, hnot1, ↓reduceDIte, h2]
  obtain ⟨heq, hu'v', hw'v', hne'⟩ := h2.choose_spec.choose_spec.choose_spec
  set u' := h2.choose
  set v' := h2.choose_spec.choose
  set w' := h2.choose_spec.choose_spec.choose
  have hu_eq : u' = u := by
    have hm : (u', false) ∈ ({(u, false), (v, true)} : SetClause V) :=
      heq.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
      Bool.false_eq_true, and_false, or_false] at hm
    exact hm
  have hv_eq : v' = v := by
    have hm : (v', true) ∈ ({(u, false), (v, true)} : SetClause V) :=
      heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
      and_false, false_or, and_true] at hm
    exact hm
  change w' ≠ u' at hne'
  rw [hu_eq] at hne'
  change G.Adj w' v' at hw'v'
  rw [hv_eq] at hw'v'
  -- Since `|pred(v)| ≤ 2` and `u, w, w' ∈ pred(v)` with `w ≠ u` and `w' ≠ u`, we have `w' = w`!
  have hw_eq : w' = w := by
    by_contra hne_ww
    have hsub : ({u, w, w'} : Finset V) ⊆ (predList G v).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact List.mem_toFinset.2 ((mem_predList G).2 ‹_›)
    have h3 : ({u, w, w'} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨u, w, w', hwu.symm, hne'.symm, Ne.symm hne_ww, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (nodup_predList G v)] at hle
    have := hdeg v
    omega
  exact congrArg some hw_eq

private theorem posClausePebble_none_of_not_unit_not_two (G : Digraph V) {c : SetClause V}
    (h1 : ¬ ∃ v : V, c = {(v, true)})
    (h2 : ¬ ∃ u v w : V, c = {(u, false), (v, true)} ∧ G.Adj u v ∧ G.Adj w v ∧ w ≠ u) :
    posClausePebble G c = none := by
  classical
  simp only [posClausePebble, h1, h2, ↓reduceDIte]

/-- Valid clause invariant for every clause in a positive Resolution derivation from
`pebFormula G z` (on an in-degree `≤ 2` DAG `G`). -/
private def IsValidPosPebClause (G : Digraph V) (z : V) (c : SetClause V) : Prop :=
  c = ∅ ∨ c = {(z, false)} ∨
  ∃ v : V, ∃ S : Finset V, (∀ u ∈ S, G.Adj u v) ∧
    c = insert (v, true) (S.image fun u => (u, false))

/-- Extracting a black pebbling of `z` with `s` pebbles from a space-`s` positive Resolution
refutation of `pebFormula G z` on an in-degree `≤ 2` acyclic digraph `G`. -/
theorem blackPebblable_of_pRefutableInSpace_pebFormula {G : Digraph V}
    (hdeg : ∀ v : V, (predList G v).length ≤ 2)
    {z : V} {s : ℕ} (h : PRefutableInSpace (pebFormula G z) s) :
    BlackPebblable G s z := by
  classical
  have hdeg_card : ∀ v : V, (Finset.univ.filter fun u => G.Adj u v).card ≤ 2 := by
    intro v
    have heq : (Finset.univ.filter fun u => G.Adj u v) = (predList G v).toFinset := by
      ext u; simp [mem_predList]
    rw [heq, List.toFinset_card_of_nodup (nodup_predList G v)]
    exact hdeg v
  obtain ⟨ms, M_end, hm, hemp⟩ := h
  have hsim : ∀ {M₀ M₁ : Finset (SetClause V)} {ms : List _},
      (pConfigLTS (toSetCNF (pebFormula G z)) s).MTr M₀ ms M₁ →
      (∀ c ∈ M₀, IsValidPosPebClause G z c) →
      (∅ : SetClause V) ∉ M₀ →
      (∃ ms_p, (blackPebbleGame G s).MTr ∅ ms_p (posConfigPebbles G M₀)) →
      BlackPebblable G s z ∨
        ((∀ c ∈ M₁, IsValidPosPebClause G z c) ∧ (∅ : SetClause V) ∉ M₁ ∧
          ∃ ms_p, (blackPebbleGame G s).MTr ∅ ms_p (posConfigPebbles G M₁)) := by
    intro M₀ M₁ ms htr
    induction htr with
    | refl =>
      intro hval hno0 hreach
      exact Or.inr ⟨hval, hno0, hreach⟩
    | @stepL M₁ mv M₂ rest M₃ hst _ ih =>
      intro hval hno0 ⟨ms_p, hreach⟩
      have hcard_M₂ : (posConfigPebbles G M₂).card ≤ s :=
        (card_posConfigPebbles_le G M₂).trans hst.2
      cases hst.1 with
      | @download c hc =>
        have hc_val : IsValidPosPebClause G z c := by
          simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
            List.mem_cons] at hc
          obtain ⟨cl, rfl | hmap, rfl⟩ := hc
          · exact Or.inr (Or.inl (by ext l; simp))
          · rcases hmap with ⟨v, _, rfl⟩
            refine Or.inr (Or.inr ⟨v, Finset.univ.filter fun u => G.Adj u v,
              fun u hu => (Finset.mem_filter.1 hu).2, ?_⟩)
            ext l
            simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
              List.mem_singleton, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (⟨u, hu, rfl⟩ | rfl)
              · exact Or.inr ⟨u, (mem_predList G).1 hu, rfl⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨u, hu, rfl⟩)
              · exact Or.inr rfl
              · exact Or.inl ⟨u, (mem_predList G).2 hu, rfl⟩
        have hc_ne0 : c ≠ ∅ := by
          simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
            List.mem_cons] at hc
          obtain ⟨cl, rfl | hmap, rfl⟩ := hc
          · simp
          · rcases hmap with ⟨v, _, rfl⟩
            intro heq
            have : (v, true) ∈ (pebClause G v).toFinset := by simp [pebClause_eq_append]
            rw [heq] at this; exact Finset.notMem_empty _ this
        have hno0' : (∅ : SetClause V) ∉ insert c M₁ := fun hm =>
          (Finset.mem_insert.1 hm).elim (fun h => hc_ne0 h.symm) hno0
        have hval' : ∀ d ∈ insert c M₁, IsValidPosPebClause G z d := fun d hd =>
          (Finset.mem_insert.1 hd).elim (· ▸ hc_val) (hval d)
        -- Determine `posClausePebble G c` for an axiom `c`!
        have hpeb_step : ∃ ms', (blackPebbleGame G s).MTr ∅ ms'
            (posConfigPebbles G (insert c M₁)) := by
          simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
            List.mem_cons] at hc
          obtain ⟨cl, rfl | hmap, rfl⟩ := hc
          · have hnone : posClausePebble G [(z, false)].toFinset = none := by
              refine posClausePebble_none_of_not_unit_not_two G ?_ ?_
              · rintro ⟨v, heq⟩; have := congrArg (fun S => (v, true) ∈ S) heq; simp at this
              · rintro ⟨u, v, _, heq, _⟩
                have := congrArg (fun S => (v, true) ∈ S) heq; simp at this
            have heq : posConfigPebbles G (insert [(z, false)].toFinset M₁) =
                posConfigPebbles G M₁ := by
              simp only [posConfigPebbles, Finset.biUnion_insert, hnone, Option.toFinset_none,
                Finset.empty_union]
            exact ⟨ms_p, heq.symm ▸ hreach⟩
          · rcases hmap with ⟨v, _, rfl⟩
            by_cases hsrc : ∀ u, ¬ G.Adj u v
            · have hc_eq : (pebClause G v).toFinset = {(v, true)} := by
                ext l; simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append,
                  List.mem_map,
                  List.mem_singleton, Finset.mem_singleton]
                constructor
                · rintro (⟨u, hu, _⟩ | rfl)
                  · exact (hsrc u ((mem_predList G).1 hu)).elim
                  · rfl
                · rintro rfl; exact Or.inr rfl
              have hpeb_c : posClausePebble G (pebClause G v).toFinset = some v := by
                rw [hc_eq, posClausePebble_unit]
              have hins_eq : posConfigPebbles G (insert (pebClause G v).toFinset M₁) =
                  insert v (posConfigPebbles G M₁) := by
                simp [posConfigPebbles, hpeb_c]
              refine ⟨ms_p ++ [.place v], Cslib.LTS.MTr.stepR _ hreach
                ⟨hins_eq ▸ .place fun u huv => (hsrc u huv).elim, hcard_M₂⟩⟩
            · push Not at hsrc
              obtain ⟨u₀, hu₀v⟩ := hsrc
              have hnone : posClausePebble G (pebClause G v).toFinset = none := by
                refine posClausePebble_none_of_not_unit_not_two G ?_ ?_
                · rintro ⟨w, heq⟩
                  have hm : (u₀, false) ∈ (pebClause G v).toFinset := by
                    simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append,
                      List.mem_map]
                    exact Or.inl ⟨u₀, (mem_predList G).2 hu₀v, rfl⟩
                  rw [heq] at hm; simp at hm
                · rintro ⟨u, v', w, heq, huv', hwv', hwu⟩
                  have hv_eq : v' = v := by
                    have hm : (v', true) ∈ (pebClause G v).toFinset := by rw [heq]; simp
                    simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append,
                      List.mem_map,
                      List.mem_singleton, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, _, _, hfl⟩ | ⟨rfl, _⟩
                    · cases hfl
                    · rfl
                  rw [hv_eq] at hwv'
                  have hwm : (w, false) ∈ (pebClause G v).toFinset := by
                    simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append,
                      List.mem_map]
                    exact Or.inl ⟨w, (mem_predList G).2 hwv', rfl⟩
                  rw [heq] at hwm
                  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
                    Bool.false_eq_true, and_false, or_false] at hwm
                  exact hwu hwm
              have heq : posConfigPebbles G (insert (pebClause G v).toFinset M₁) =
                  posConfigPebbles G M₁ := by
                simp [posConfigPebbles, hnone]
              exact ⟨ms_p, heq.symm ▸ hreach⟩
        exact ih hval' hno0' hpeb_step
      | @erase c =>
        have hsub_p : posConfigPebbles G (M₁.erase c) ⊆ posConfigPebbles G M₁ :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
        have hM₁_card : (posConfigPebbles G M₁).card ≤ s := by
          -- Derive `(posConfigPebbles G M₁).card ≤ s` directly from `hreach`!
          have haux : ∀ {A B : Finset V} {ms : List _},
              (blackPebbleGame G s).MTr A ms B → A.card ≤ s → B.card ≤ s := by
            intro A B ms htr hA
            induction htr with | refl => exact hA | stepL hst' _ ih' => exact ih' hst'.2
          exact haux hreach (by simp)
        obtain ⟨ms_rem, hms_rem⟩ := exists_blackPebbleGame_remove_sub hsub_p hM₁_card
        exact ih (fun d hd => hval d (Finset.mem_of_mem_erase hd))
          (fun hm => hno0 (Finset.mem_of_mem_erase hm))
          ⟨ms_p ++ ms_rem, Cslib.LTS.MTr.comp _ hreach hms_rem⟩
      | @infer c₁ c₂ v h1 h2 hv1 hv2 hpos1 =>
        -- Since `c₁ ∈ M₁` is purely positive and contains `(v, true)` and satisfies
        -- `IsValidPosPebClause G z c₁`, we get `c₁ = {(v, true)}`, so `v ∈ posConfigPebbles G M₁`.
        have hc₁_eq : c₁ = {(v, true)} := by
          rcases hval c₁ h1 with rfl | rfl | ⟨w, S, _, rfl⟩
          · exact (Finset.notMem_empty _ hv1).elim
          · simp at hv1
          · have hSemp : S = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
              have := hpos1 (u, false) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
              simp at this
            subst hSemp
            simp only [Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false,
              Prod.mk.injEq, and_true] at hv1
            rw [hv1]
            simp
        have hv_peb : v ∈ posConfigPebbles G M₁ := by
          refine Finset.mem_biUnion.2 ⟨c₁, h1, ?_⟩
          rw [hc₁_eq, posClausePebble_unit]; simp
        -- Analyze `c₂ ∈ M₁` using `hval c₂ h2` and `(v, false) ∈ c₂`!
        set R := setResolvent c₁ c₂ v
        have hR_eq : R = c₂.erase (v, false) := by
          simp only [R, setResolvent_eq_union, hc₁_eq]
          ext l; simp
        rcases hval c₂ h2 with rfl | rfl | ⟨w, S, hS_adj, hc₂_eq⟩
        · exact (Finset.notMem_empty _ hv2).elim
        · -- `c₂ = {(z, false)}`, so `v = z`, and `z ∈ posConfigPebbles G M₁` ALREADY!
          have hvz : v = z := (Prod.mk.inj (Finset.mem_singleton.1 hv2)).1
          subst hvz
          exact Or.inl ⟨ms_p, posConfigPebbles G M₁, hreach, hv_peb⟩
        · -- `c₂ = insert (w, true) (S.image (·, false))` with `∀ u ∈ S, G.Adj u w`,
          -- `(v, false) ∈ c₂`.
          have hvS : v ∈ S := by
            rw [hc₂_eq] at hv2
            rcases Finset.mem_insert.1 hv2 with h | h
            · simp at h
            · rcases Finset.mem_image.1 h with ⟨u, huS, heq⟩
              exact (Prod.mk.inj heq).1 ▸ huS
          have hR_form : R = insert (w, true) ((S.erase v).image fun u => (u, false)) := by
            rw [hR_eq, hc₂_eq]
            ext ⟨x, b⟩
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hne, ⟨rfl, rfl⟩ | ⟨u, huS, rfl, rfl⟩⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨u, ⟨fun huv => hne (congrArg (·, false) huv), huS⟩, rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨u, ⟨huv, huS⟩, rfl, rfl⟩)
              · exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨fun h => huv (Prod.mk.inj h).1, Or.inr ⟨u, huS, rfl, rfl⟩⟩
          have hR_val : IsValidPosPebClause G z R :=
            Or.inr (Or.inr
              ⟨w, S.erase v, fun u hu => hS_adj u (Finset.mem_of_mem_erase hu), hR_form⟩)
          have hR_ne0 : R ≠ ∅ := fun heq => by
            have : (w, true) ∈ R := hR_form ▸ Finset.mem_insert_self _ _
            rw [heq] at this; exact Finset.notMem_empty _ this
          have hS_card : S.card ≤ 2 := by
            have hsub : S ⊆ Finset.univ.filter fun u => G.Adj u w :=
              fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hS_adj u hu⟩
            exact (Finset.card_le_card hsub).trans (hdeg_card w)
          have hstep_peb : ∃ ms', (blackPebbleGame G s).MTr ∅ ms'
              (posConfigPebbles G (insert R M₁)) := by
            by_cases hS1 : S.erase v = ∅
            · -- `R = {(w, true)}`, so `posClausePebble G R = some w`!
              have hR_unit : R = {(w, true)} := by rw [hR_form, hS1]; simp
              have hpeb_R : posClausePebble G R = some w := by rw [hR_unit, posClausePebble_unit]
              have hins_eq : posConfigPebbles G (insert R M₁) =
                  insert w (posConfigPebbles G M₁) := by
                simp [posConfigPebbles, hpeb_R]
              -- Verify ALL predecessors of `w` lie in `posConfigPebbles G M₁`!
              have hpreds_in : ∀ u, G.Adj u w → u ∈ posConfigPebbles G M₁ := by
                intro u huw
                by_cases huv : u = v
                · exact huv ▸ hv_peb
                · -- `u ≠ v` and `G.Adj u w`, `G.Adj v w`, so `c₂ = {(v, false), (w, true)}` had
                  -- `posClausePebble G c₂ = some u`!
                  have hc₂_pair : c₂ = {(v, false), (w, true)} := by
                    have hSeq : S = {v} := by
                      ext x; constructor
                      · intro hx; by_contra hne
                        have : x ∈ S.erase v := Finset.mem_erase.2 ⟨by simpa using hne, hx⟩
                        rw [hS1] at this; exact Finset.notMem_empty _ this
                      · intro hx; rw [Finset.mem_singleton.1 hx]; exact hvS
                    rw [hc₂_eq, hSeq]; ext l; simp [or_comm]
                  have hpeb_c2 : posClausePebble G c₂ = some u := by
                    rw [hc₂_pair]
                    exact posClausePebble_pair_two G hdeg (hS_adj v hvS) huw huv
                  exact Finset.mem_biUnion.2 ⟨c₂, h2, by rw [hpeb_c2]; simp⟩
              refine ⟨ms_p ++ [.place w], Cslib.LTS.MTr.stepR _ hreach
                ⟨hins_eq ▸ .place hpreds_in, hcard_M₂⟩⟩
            · -- `(S.erase v).Nonempty`, and since `S.card ≤ 2` and `v ∈ S`, `S.erase v = {u}` for
              -- a unique `u ≠ v` with `G.Adj u w` and `G.Adj v w`!
              obtain ⟨u, hu_er⟩ := Finset.nonempty_iff_ne_empty.2 hS1
              have huv : u ≠ v := (Finset.mem_erase.1 hu_er).1
              have huS : u ∈ S := (Finset.mem_erase.1 hu_er).2
              have hSer_eq : S.erase v = {u} := by
                have hcard_er : (S.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hvS]
                  have h2le : 2 ≤ S.card := by
                    have hsub : ({u, v} : Finset V) ⊆ S :=
                      Finset.insert_subset huS (Finset.singleton_subset_iff.2 hvS)
                    have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; exact this
                  omega
                obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard_er
                rw [ha] at hu_er ⊢
                rw [Finset.mem_singleton.1 hu_er]
              have hR_pair : R = {(u, false), (w, true)} := by
                rw [hR_form, hSer_eq]; ext l; simp [or_comm]
              have hpeb_R : posClausePebble G R = some v := by
                rw [hR_pair]
                exact posClausePebble_pair_two G hdeg (hS_adj u huS) (hS_adj v hvS) huv.symm
              have hins_eq : posConfigPebbles G (insert R M₁) = posConfigPebbles G M₁ := by
                simp only [posConfigPebbles, Finset.biUnion_insert, hpeb_R, Option.toFinset_some]
                exact Finset.insert_eq_of_mem hv_peb
              exact ⟨ms_p, hins_eq.symm ▸ hreach⟩
          exact ih (fun d hd => (Finset.mem_insert.1 hd).elim (· ▸ hR_val) (hval d))
            (fun hm => (Finset.mem_insert.1 hm).elim (fun h => hR_ne0 h.symm) hno0) hstep_peb
  rcases hsim hm (fun _ h => absurd h (Finset.notMem_empty _)) (Finset.notMem_empty _)
      ⟨[], by simp only [posConfigPebbles, Finset.biUnion_empty]; exact .refl⟩ with
      hbp | ⟨_, hno0, _⟩
  · exact hbp
  · exact (hno0 hemp).elim

/-- **Theorem `thm:tree-pcs` (positive Resolution lower bound)**: for every finite acyclic digraph
`G` with in-degree `≤ 2` and sink `z`, `Black(G, z) ≤ P-CS(Peb_G)`. -/
theorem blackPebblingPrice_le_pClauseSpace_pebFormula {G : Digraph V}
    (hG : WellFounded G.Adj)
    (hdeg : ∀ v : V, (predList G v).length ≤ 2) (z : V) :
    blackPebblingPrice G z ≤ pClauseSpace (pebFormula G z) := by
  classical
  -- Show `{s | PRefutableInSpace (pebFormula G z) s}` is nonempty via a simple black-pebbling
  -- simulation, or directly from `NRefutableInSpace (pebFormulaNeg G z)`!
  -- Actually, in positive Resolution of `pebFormula G z`, we can derive `{v}` for every `v` in
  -- topological order using space `≤ Fintype.card V + 3`!
  have hne : {s | PRefutableInSpace (pebFormula G z) s}.Nonempty := by
    have hderive_all : ∀ (S : Finset V),
        (∀ v ∈ S, ∀ u, G.Adj u v → u ∈ S) →
        ∃ (ms : List (SetConfigMove V)) (M : Finset (SetClause V)),
          (pConfigLTS (toSetCNF (pebFormula G z)) (Fintype.card V + 3)).MTr ∅ ms M ∧
          M.card ≤ S.card ∧ ∀ v ∈ S, ({(v, true)} : SetClause V) ∈ M := by
      intro S
      induction hcard : S.card generalizing S with
      | zero =>
        intro _
        have hS : S = ∅ := Finset.card_eq_zero.1 hcard
        subst hS
        exact ⟨[], ∅, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | succ n ih =>
        intro hdown
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        -- Pick a `G`-maximal vertex `v ∈ S`!
        let desc : V → ℕ := fun x => (Finset.univ.filter fun y => Relation.TransGen G.Adj x y).card
        obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S desc hSne
        have hvmax : ∀ y ∈ S, ¬ G.Adj v y := by
          intro y hyS hvy
          have hsub : (Finset.univ.filter fun w => Relation.TransGen G.Adj y w) ⊂
              (Finset.univ.filter fun w => Relation.TransGen G.Adj v w) := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw =>
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Relation.TransGen.head hvy (Finset.mem_filter.1 hw).2⟩, fun heq => ?_⟩
            have hy_in : y ∈ Finset.univ.filter fun w => Relation.TransGen G.Adj v w :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.TransGen.single hvy⟩
            rw [← heq] at hy_in
            exact not_transGen_self hG y (Finset.mem_filter.1 hy_in).2
          have hlt := Finset.card_lt_card hsub
          have hle := hvmin y hyS
          dsimp only [desc] at hle
          omega
        have hdown' : ∀ x ∈ S.erase v, ∀ u, G.Adj u x → u ∈ S.erase v := by
          intro x hx u hux
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx
          refine Finset.mem_erase.2 ⟨fun huv => hvmax x hxS (huv ▸ hux), hdown x hxS u hux⟩
        obtain ⟨ms₀, M₀, hm₀, hM₀_card, hM₀_cov⟩ := ih (S.erase v)
          (by rw [Finset.card_erase_of_mem hvS, hcard]; rfl) hdown'
        have hM₀_le : M₀.card ≤ Fintype.card V := by
          have := Finset.card_le_univ S; omega
        -- Download `pebClause G v`, resolve away all its negative literals one by one using
        -- `{(u, true)} ∈ M₀`, keeping only `insert {(v, true)} M₀`!
        have hax_v : (pebClause G v).toFinset ∈ toSetCNF (pebFormula G z) := by
          simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
            List.mem_cons]
          exact ⟨pebClause G v, Or.inr ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), rfl⟩, rfl⟩
        have hstrip_neg : ∀ (m : ℕ) (B : SetClause V),
            (B.filter fun l => l.2 = false).card ≤ m →
            (v, true) ∈ B →
            (∀ l ∈ B, l = (v, true) ∨ (l.2 = false ∧ l.1 ∈ S.erase v)) →
            ∃ ms_s, (pConfigLTS (toSetCNF (pebFormula G z)) (Fintype.card V + 3)).MTr
              (insert B M₀) ms_s (insert {(v, true)} M₀) := by
          intro m
          induction m with
          | zero =>
            intro B hm hvB hB
            have hBeq : B = {(v, true)} := by
              ext l; simp only [Finset.mem_singleton]
              constructor
              · intro hl; rcases hB l hl with rfl | ⟨hlf, _⟩
                · rfl
                · exfalso
                  have hmem : l ∈ B.filter fun l => l.2 = false := Finset.mem_filter.2 ⟨hl, hlf⟩
                  have := Finset.card_pos.2 ⟨l, hmem⟩; omega
              · rintro rfl; exact hvB
            exact ⟨[], hBeq ▸ .refl⟩
          | succ m ihm =>
            intro B hm hvB hB
            by_cases hemp : (B.filter fun l => l.2 = false) = ∅
            · have hBeq : B = {(v, true)} := by
                ext l; simp only [Finset.mem_singleton]
                constructor
                · intro hl; rcases hB l hl with rfl | ⟨hlf, _⟩
                  · rfl
                  · exfalso
                    have hmem : l ∈ B.filter fun l => l.2 = false := Finset.mem_filter.2 ⟨hl, hlf⟩
                    rw [hemp] at hmem; exact Finset.notMem_empty l hmem
                · rintro rfl; exact hvB
              exact ⟨[], hBeq ▸ .refl⟩
            · obtain ⟨⟨u, b⟩, hub⟩ := Finset.nonempty_iff_ne_empty.2 hemp
              obtain ⟨hubB, hb⟩ := Finset.mem_filter.1 hub
              subst hb
              have hu_er : u ∈ S.erase v := by
                rcases hB (u, false) hubB with h | ⟨_, hu⟩
                · simp at h
                · exact hu
              have hu_in_M₀ : ({(u, true)} : SetClause V) ∈ M₀ := hM₀_cov u hu_er
              set B' := setResolvent {(u, true)} B u
              have hB'_eq : B' = B.erase (u, false) := by ext l; simp [B', setResolvent_eq_union]
              have hB'_ne : B' ≠ B := fun heq => by
                have : (u, false) ∈ B' := heq ▸ hubB
                rw [hB'_eq] at this; exact (Finset.mem_erase.1 this).1 rfl
              have hstep1 : ∃ ms1,
                  (pConfigLTS (toSetCNF (pebFormula G z)) (Fintype.card V + 3)).MTr
                    (insert B M₀) ms1 (insert B' M₀) := by
                have hinf : PConfigStep (toSetCNF (pebFormula G z)) (insert B M₀)
                    (.infer {(u, true)} B u) (insert B' (insert B M₀)) :=
                  .infer u (Finset.mem_insert_of_mem hu_in_M₀) (Finset.mem_insert_self _ _)
                    (Finset.mem_singleton_self _) hubB
                    (fun l hl => by rw [Finset.mem_singleton.1 hl])
                by_cases hBM₀ : B ∈ M₀
                · rw [Finset.insert_eq_of_mem hBM₀] at hinf ⊢
                  exact ⟨[.infer {(u, true)} B u],
                    .stepL ⟨hinf, (Finset.card_insert_le _ _).trans (by omega)⟩ .refl⟩
                · have her : (insert B' (insert B M₀)).erase B = insert B' M₀ := by
                    rw [Finset.erase_insert_of_ne hB'_ne, Finset.erase_insert hBM₀]
                  have hcard2 : (insert B' (insert B M₀)).card ≤ Fintype.card V + 3 := by
                    have h1 := Finset.card_insert_le B' (insert B M₀)
                    have h2 := Finset.card_insert_le B M₀
                    omega
                  exact ⟨[.infer {(u, true)} B u, .erase B],
                    .stepL ⟨hinf, hcard2⟩
                      (.stepL ⟨her ▸ PConfigStep.erase B,
                        (Finset.card_insert_le _ _).trans (by omega)⟩ .refl)⟩
              have hflt_card : (B'.filter fun l => l.2 = false).card ≤ m := by
                have hss : (B'.filter fun l => l.2 = false) ⊂ (B.filter fun l => l.2 = false) := by
                  refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun heq => ?_⟩
                  · obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
                    rw [hB'_eq] at hl1
                    exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hl1, hl2⟩
                  · have hm' : (u, false) ∈ B'.filter fun l => l.2 = false := heq ▸ hub
                    rw [Finset.mem_filter, hB'_eq] at hm'
                    exact (Finset.mem_erase.1 hm'.1).1 rfl
                have := Finset.card_lt_card hss; omega
              obtain ⟨ms1, hms1⟩ := hstep1
              obtain ⟨ms2, hms2⟩ := ihm B' hflt_card
                (hB'_eq ▸ Finset.mem_erase.2 ⟨by simp, hvB⟩)
                (fun l hl => hB l (Finset.mem_of_mem_erase (hB'_eq ▸ hl)))
              exact ⟨ms1 ++ ms2, Cslib.LTS.MTr.comp _ hms1 hms2⟩
        obtain ⟨ms_s, hms_s⟩ :=
          hstrip_neg _ (pebClause G v).toFinset le_rfl (by simp [pebClause_eq_append])
          (fun l hl => by
            simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
              List.mem_singleton] at hl
            rcases hl with ⟨u, hu, rfl⟩ | rfl
            · have huv : G.Adj u v := (mem_predList G).1 hu
              exact Or.inr ⟨rfl, Finset.mem_erase.2
                ⟨fun h => not_transGen_self hG v (Relation.TransGen.single (h ▸ huv)),
                hdown v hvS u huv⟩⟩
            · exact Or.inl rfl)
        refine ⟨ms₀ ++ .download (pebClause G v).toFinset :: ms_s, insert {(v, true)} M₀,
          Cslib.LTS.MTr.comp _ hm₀ (.stepL ⟨.download hax_v,
            (Finset.card_insert_le _ _).trans (by omega)⟩ hms_s),
          (Finset.card_insert_le _ _).trans (by
            have h1 : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hvS, hcard]; rfl
            omega), fun x hx => ?_⟩
        by_cases hxv : x = v
        · exact hxv ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hM₀_cov x (Finset.mem_erase.2 ⟨hxv, hx⟩))
    obtain ⟨ms₀, M₀, hm₀, hM₀_card, hM₀_cov⟩ :=
      hderive_all Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hM₀_le : M₀.card ≤ Fintype.card V := hM₀_card.trans (by simp)
    have hax_z : ({(z, false)} : SetClause V) ∈ toSetCNF (pebFormula G z) := by
      simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      exact ⟨[(z, false)], Or.inl rfl, by ext l; simp⟩
    have hres_nil : setResolvent {(z, true)} {(z, false)} z = ∅ := by
      ext l; simp [setResolvent_eq_union]
    have hcard_end : (insert (∅ : SetClause V) (insert {(z, false)} M₀)).card ≤
        Fintype.card V + 3 := by
      have h1 := Finset.card_insert_le (∅ : SetClause V) (insert {(z, false)} M₀)
      have h2 := Finset.card_insert_le ({(z, false)} : SetClause V) M₀
      omega
    refine ⟨Fintype.card V + 3, ms₀ ++ [.download {(z, false)}, .infer {(z, true)} {(z, false)} z],
      insert ∅ (insert {(z, false)} M₀), Cslib.LTS.MTr.comp _ hm₀
        (.stepL ⟨.download hax_z, (Finset.card_insert_le _ _).trans (by omega)⟩
          (.stepL ⟨hres_nil ▸ PConfigStep.infer z
            (Finset.mem_insert_of_mem (hM₀_cov z (Finset.mem_univ z)))
            (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
            (fun l hl => by rw [Finset.mem_singleton.1 hl]), hcard_end⟩ .refl)),
      Finset.mem_insert_self _ _⟩
  exact le_pClauseSpace hne fun s hs =>
    blackPebblingPrice_le (blackPebblable_of_pRefutableInSpace_pebFormula hdeg hs)

/-- **Theorem `thm:tree-pcs` (negative Resolution lower bound for `\widehat{Peb_G}`)**:
for every finite acyclic digraph `G` with in-degree `≤ 2` and sink `z`,
`Black(G, z) ≤ N-CS(\widehat{Peb_G})`. -/
theorem blackPebblingPrice_le_nClauseSpace_pebFormulaNeg {G : Digraph V}
    (hG : WellFounded G.Adj)
    (hdeg : ∀ v : V, (predList G v).length ≤ 2) (z : V) :
    blackPebblingPrice G z ≤ nClauseSpace (pebFormulaNeg G z) := by
  rw [pebFormulaNeg_eq_negateCNF, ← pClauseSpace_eq_nClauseSpace_negateCNF]
  exact blackPebblingPrice_le_pClauseSpace_pebFormula hG hdeg z

/-- Restricting a negative Resolution refutation from `∅` by a partial assignment `ρ` yields a
negative Resolution refutation of `restrictSetCNF ρ Φ` in the same clause space `s`. -/
private theorem nRefutable_restrictSetCNF {W : Type*} [DecidableEq W] {Φ : SetCNF W} {s : ℕ}
    (ρ : W → Option Bool) {M_end : Finset (SetClause W)} {ms : List (SetConfigMove W)}
    (h : (nConfigLTS Φ s).MTr ∅ ms M_end) (hemp : (∅ : SetClause W) ∈ M_end) :
    ∃ (ms' : List (SetConfigMove W)) (R_end : Finset (SetClause W)),
      (nConfigLTS (restrictSetCNF ρ Φ) s).MTr ∅ ms' R_end ∧ (∅ : SetClause W) ∈ R_end := by
  classical
  have haux : ∀ {A B : Finset (SetClause W)} {ms : List _},
      (nConfigLTS Φ s).MTr A ms B → A.card ≤ s →
      ∀ (R₀ : Finset (SetClause W)), R₀.card ≤ A.card →
        (∀ c ∈ A, SetClauseSatisfiedBy ρ c ∨ ∃ d ∈ R₀, d ⊆ restrictSetClause ρ c) →
        ∃ (ms' : List (SetConfigMove W)) (R₁ : Finset (SetClause W)),
          (nConfigLTS (restrictSetCNF ρ Φ) s).MTr R₀ ms' R₁ ∧
          ∀ c ∈ B, SetClauseSatisfiedBy ρ c ∨ ∃ d ∈ R₁, d ⊆ restrictSetClause ρ c := by
    intro A B ms htr
    induction htr with
    | refl => intro _ R₀ _ hcov; exact ⟨[], R₀, .refl, hcov⟩
    | @stepL M₁ mv M₂ rest M₃ hst _ ih =>
      intro hM₁le R₀ hR₀card hcov
      cases hst.1 with
      | @download c hc =>
        by_cases hcM₁ : c ∈ M₁
        · rw [Finset.insert_eq_of_mem hcM₁] at ih
          exact ih hM₁le R₀ hR₀card hcov
        · by_cases hsat : SetClauseSatisfiedBy ρ c
          · exact ih hst.2 R₀ (hR₀card.trans (Finset.card_le_card (Finset.subset_insert _ _)))
              (fun d hd => (Finset.mem_insert.1 hd).elim (fun h => Or.inl (h ▸ hsat)) (hcov d))
          · have hmem : restrictSetClause ρ c ∈ restrictSetCNF ρ Φ :=
              Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hsat⟩, rfl⟩
            have hR1_card : (insert (restrictSetClause ρ c) R₀).card ≤ (insert c M₁).card := by
              rw [Finset.card_insert_of_notMem hcM₁]
              exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hR₀card 1)
            obtain ⟨ms', R₁, hm', hcov'⟩ := ih hst.2 (insert (restrictSetClause ρ c) R₀) hR1_card
              (fun d hd => (Finset.mem_insert.1 hd).elim
                (fun h => Or.inr ⟨restrictSetClause ρ c, Finset.mem_insert_self _ _, h ▸ le_rfl⟩)
                (fun hm => (hcov d hm).imp id fun ⟨e, he, hsub⟩ =>
                  ⟨e, Finset.mem_insert_of_mem he, hsub⟩))
            exact ⟨.download (restrictSetClause ρ c) :: ms', R₁,
              .stepL ⟨.download hmem, hR1_card.trans hst.2⟩ hm', hcov'⟩
      | @erase c =>
        let pick : SetClause W → Finset (SetClause W) := fun d =>
          if hd : d ∈ M₁.erase c then
            if hsat : SetClauseSatisfiedBy ρ d then ∅
            else {((hcov d (Finset.mem_of_mem_erase hd)).resolve_left hsat).choose}
          else ∅
        let R₁ := (M₁.erase c).biUnion pick
        have hR₁_sub : R₁ ⊆ R₀ := by
          intro a ha
          rcases Finset.mem_biUnion.1 ha with ⟨d, hd, had⟩
          simp only [pick, hd, ↓reduceDIte] at had
          split_ifs at had with hsat
          · exact (Finset.notMem_empty a had).elim
          · rw [Finset.mem_singleton.1 had]
            exact ((hcov d (Finset.mem_of_mem_erase hd)).resolve_left hsat).choose_spec.1
        have hR₁_card : R₁.card ≤ (M₁.erase c).card := by
          refine Finset.card_biUnion_le.trans ?_
          have h1 : ∀ d ∈ M₁.erase c, (pick d).card ≤ 1 := fun d hd => by
            simp only [pick, hd, ↓reduceDIte]; split_ifs <;> simp
          exact (Finset.sum_le_sum h1).trans (by simp)
        have hR₁_cov : ∀ d ∈ M₁.erase c,
            SetClauseSatisfiedBy ρ d ∨ ∃ e ∈ R₁, e ⊆ restrictSetClause ρ d := by
          intro d hd
          by_cases hsat : SetClauseSatisfiedBy ρ d
          · exact Or.inl hsat
          · refine Or.inr ⟨((hcov d (Finset.mem_of_mem_erase hd)).resolve_left hsat).choose, ?_,
              ((hcov d (Finset.mem_of_mem_erase hd)).resolve_left hsat).choose_spec.2⟩
            refine Finset.mem_biUnion.2 ⟨d, hd, ?_⟩
            simp only [pick, hd, ↓reduceDIte, hsat, Finset.mem_singleton]
        obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset
          (Φ := restrictSetCNF ρ Φ) (s := s) hR₁_sub (hR₀card.trans hM₁le)
        obtain ⟨ms', R_end, hm', hcov'⟩ := ih hst.2 R₁ hR₁_card hR₁_cov
        exact ⟨ms_er ++ ms', R_end, Cslib.LTS.MTr.comp _ hms_er hm', hcov'⟩
      | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg2 =>
        set res := setResolvent c₁ c₂ x
        by_cases hrM₁ : res ∈ M₁
        · rw [Finset.insert_eq_of_mem hrM₁] at ih
          exact ih hM₁le R₀ hR₀card hcov
        · by_cases hsat_r : SetClauseSatisfiedBy ρ res
          · exact ih hst.2 R₀ (hR₀card.trans (Finset.card_le_card (Finset.subset_insert _ _)))
              (fun d hd => (Finset.mem_insert.1 hd).elim (fun h => Or.inl (h ▸ hsat_r)) (hcov d))
          · have hskip : (∃ e ∈ R₀, e ⊆ restrictSetClause ρ res) →
                ∃ (ms' : List (SetConfigMove W)) (R₁ : Finset (SetClause W)),
                  (nConfigLTS (restrictSetCNF ρ Φ) s).MTr R₀ ms' R₁ ∧
                  ∀ c ∈ M₃, SetClauseSatisfiedBy ρ c ∨ ∃ d ∈ R₁, d ⊆ restrictSetClause ρ c := by
              intro hex
              exact ih hst.2 R₀ (hR₀card.trans (Finset.card_le_card (Finset.subset_insert _ _)))
                (fun d hd => (Finset.mem_insert.1 hd).elim (fun h => Or.inr (h ▸ hex)) (hcov d))
            cases hρx : ρ x with
            | some b =>
              cases b
              · have hnsat1 : ¬ SetClauseSatisfiedBy ρ c₁ := by
                  rintro ⟨l, hl1, hlρ⟩
                  have hne : l ≠ (x, true) := fun heq => by rw [heq] at hlρ; simp [hρx] at hlρ
                  exact hsat_r ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩), hlρ⟩
                obtain ⟨d₁, hd₁R, hd₁sub⟩ := (hcov c₁ h1).resolve_left hnsat1
                apply hskip
                refine ⟨d₁, hd₁R, fun l hl => ?_⟩
                obtain ⟨hl1, hlf⟩ := Finset.mem_filter.1 (hd₁sub hl)
                have hne : l ≠ (x, true) := fun heq => by rw [heq] at hlf; simp [hρx] at hlf
                exact Finset.mem_filter.2
                  ⟨Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩), hlf⟩
              · have hnsat2 : ¬ SetClauseSatisfiedBy ρ c₂ := by
                  rintro ⟨l, hl2, hlρ⟩
                  have hne : l ≠ (x, false) := fun heq => by rw [heq] at hlρ; simp [hρx] at hlρ
                  exact hsat_r ⟨l, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩), hlρ⟩
                obtain ⟨d₂, hd₂R, hd₂sub⟩ := (hcov c₂ h2).resolve_left hnsat2
                apply hskip
                refine ⟨d₂, hd₂R, fun l hl => ?_⟩
                obtain ⟨hl2, hlf⟩ := Finset.mem_filter.1 (hd₂sub hl)
                have hne : l ≠ (x, false) := fun heq => by rw [heq] at hlf; simp [hρx] at hlf
                exact Finset.mem_filter.2
                  ⟨Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩), hlf⟩
            | none =>
              have hnsat1 : ¬ SetClauseSatisfiedBy ρ c₁ := by
                rintro ⟨l, hl1, hlρ⟩
                have hne : l ≠ (x, true) := fun heq => by rw [heq] at hlρ; simp [hρx] at hlρ
                exact hsat_r ⟨l, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩), hlρ⟩
              have hnsat2 : ¬ SetClauseSatisfiedBy ρ c₂ := by
                rintro ⟨l, hl2, hlρ⟩
                have hne : l ≠ (x, false) := fun heq => by rw [heq] at hlρ; simp [hρx] at hlρ
                exact hsat_r ⟨l, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩), hlρ⟩
              obtain ⟨d₁, hd₁R, hd₁sub⟩ := (hcov c₁ h1).resolve_left hnsat1
              obtain ⟨d₂, hd₂R, hd₂sub⟩ := (hcov c₂ h2).resolve_left hnsat2
              by_cases hx1' : (x, true) ∈ d₁
              · by_cases hx2' : (x, false) ∈ d₂
                · have hneg_d2 : IsNegSetClause d₂ :=
                    fun l hl => hneg2 l (Finset.mem_filter.1 (hd₂sub hl)).1
                  set r' := setResolvent d₁ d₂ x
                  have hr'_sub : r' ⊆ restrictSetClause ρ res := by
                    intro l hl
                    rcases Finset.mem_union.1 hl with h | h
                    · rcases Finset.mem_erase.1 h with ⟨hne, hl1⟩
                      obtain ⟨hlc1, hlf⟩ := Finset.mem_filter.1 (hd₁sub hl1)
                      exact Finset.mem_filter.2
                        ⟨Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hlc1⟩), hlf⟩
                    · rcases Finset.mem_erase.1 h with ⟨hne, hl2⟩
                      obtain ⟨hlc2, hlf⟩ := Finset.mem_filter.1 (hd₂sub hl2)
                      exact Finset.mem_filter.2
                        ⟨Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hlc2⟩), hlf⟩
                  have hR1_card : (insert r' R₀).card ≤ (insert res M₁).card := by
                    rw [Finset.card_insert_of_notMem hrM₁]
                    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hR₀card 1)
                  obtain ⟨ms', R₁, hm', hcov'⟩ := ih hst.2 (insert r' R₀) hR1_card
                    (fun d hd => (Finset.mem_insert.1 hd).elim
                      (fun h => Or.inr ⟨r', Finset.mem_insert_self _ _, h ▸ hr'_sub⟩)
                      (fun hm => (hcov d hm).imp id fun ⟨e, he, hsub⟩ =>
                        ⟨e, Finset.mem_insert_of_mem he, hsub⟩))
                  exact ⟨.infer d₁ d₂ x :: ms', R₁,
                    .stepL ⟨.infer x hd₁R hd₂R hx1' hx2' hneg_d2, hR1_card.trans hst.2⟩ hm', hcov'⟩
                · apply hskip
                  refine ⟨d₂, hd₂R, fun l hl => ?_⟩
                  obtain ⟨hl2, hlf⟩ := Finset.mem_filter.1 (hd₂sub hl)
                  have hne : l ≠ (x, false) := fun heq => hx2' (heq ▸ hl)
                  exact Finset.mem_filter.2
                    ⟨Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩), hlf⟩
              · apply hskip
                refine ⟨d₁, hd₁R, fun l hl => ?_⟩
                obtain ⟨hl1, hlf⟩ := Finset.mem_filter.1 (hd₁sub hl)
                have hne : l ≠ (x, true) := fun heq => hx1' (heq ▸ hl)
                exact Finset.mem_filter.2
                  ⟨Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩), hlf⟩
  obtain ⟨ms', R_end, hm', hcov'⟩ := haux h (by simp) ∅ le_rfl (by simp)
  rcases hcov' ∅ hemp with ⟨l, hl, _⟩ | ⟨d, hd, hsub⟩
  · exact (Finset.notMem_empty l hl).elim
  · have hd0 : d = ∅ := Finset.subset_empty.1 (by simpa [restrictSetClause_eq_filter] using hsub)
    exact ⟨ms', R_end, hm', hd0 ▸ hd⟩

/-- **Theorem L1790 (`newversion-3.tex:1790-1802`)**: for every finite acyclic digraph `G` with
in-degree `≤ 2` and sink `z`, `Black(G, z) ≤ N-CS(Peb_G[⊕])`. -/
theorem blackPebblingPrice_le_nClauseSpace_pebXor {G : Digraph V}
    (hG : WellFounded G.Adj)
    (hdeg : ∀ v : V, (predList G v).length ≤ 2) (z : V) :
    blackPebblingPrice G z ≤ nClauseSpace (pebXor G z) := by
  classical
  -- Show `NRefutableInSpace (pebXor G z) s → NRefutableInSpace (pebFormulaNeg G z) s` via
  -- restricting `(v, false) ↦ some true` and renaming `(v, true) ↦ v`!
  have hred : ∀ {s : ℕ}, NRefutableInSpace (pebXor G z) s →
      NRefutableInSpace (pebFormulaNeg G z) s := by
    intro s ⟨ms, M_end, hm, hemp⟩
    let ρ : V × Bool → Option Bool := fun p => if p.2 = false then some true else none
    obtain ⟨ms', R_end, hm', hemp'⟩ := nRefutable_restrictSetCNF ρ hm hemp
    -- Map every clause `c` over `V × Bool` to `c.image (fun l => (l.1.1, l.2))` over `V`!
    -- Under `ρ`, every remaining clause in `restrictSetCNF ρ (toSetCNF (pebXor G z))` uses ONLY
    -- variables `(v, true)`, and coincides with `toSetCNF (pebFormulaNeg G z)`!
    let projLit : Literal (V × Bool) → Literal V := fun l => (l.1.1, l.2)
    have hrestrict_sub : ∀ c ∈ restrictSetCNF ρ (toSetCNF (pebXor G z)),
        (∀ l ∈ c, l.1.2 = true) ∧ c.image projLit ∈ toSetCNF (pebFormulaNeg G z) := by
      intro c hc
      simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter] at hc
      obtain ⟨A, ⟨hA_xor, hA_nsat⟩, rfl⟩ := hc
      constructor
      · intro ⟨⟨u, a⟩, b⟩ hmem
        obtain ⟨hA, hnf⟩ := Finset.mem_filter.1 hmem
        cases a
        · cases b
          · exfalso; simp [ρ] at hnf
          · exfalso; exact hA_nsat ⟨((u, false), true), hA, by simp [ρ]⟩
        · rfl
      · simp only [toSetCNF_eq_toFinset, pebXor_eq_liftXorCNF, liftXorCNF_eq_flatMap,
        List.mem_toFinset, List.mem_map,
          List.mem_flatMap] at hA_xor
        obtain ⟨cl, ⟨c₀, hc₀, hcl_xor⟩, rfl⟩ := hA_xor
        -- Induct on `c₀`:
        -- `(restrictSetClause ρ cl.toFinset).image projLit = (negateClause c₀).toFinset`.
        have hcl_eq : ∀ (c₀ : Clause V) (cl : Clause (V × Bool)),
            cl ∈ liftXorClause c₀ → ¬ SetClauseSatisfiedBy ρ cl.toFinset →
            (restrictSetClause ρ cl.toFinset).image projLit = (negateClause c₀).toFinset := by
          intro c₀
          induction c₀ with
          | nil =>
            intro cl hcl _
            simp only [liftXorClause_nil,
              List.mem_singleton] at hcl
            subst hcl; simp [restrictSetClause_eq_filter, negateClause_eq_map]
          | cons l rest ih =>
            intro cl hcl hnsat
            rcases l with ⟨v, _ | _⟩
            · simp only [liftXorClause_cons_false,
              List.mem_append, List.mem_map] at hcl
              rcases hcl with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
              · exfalso
                exact hnsat ⟨((v, false), true), by simp, by simp [ρ]⟩
              · have hnsat_d : ¬ SetClauseSatisfiedBy ρ d.toFinset := fun ⟨x, hx, hv⟩ =>
                  hnsat ⟨x, List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_toFinset.1 hx))), hv⟩
                have ihd := ih d hd hnsat_d
                simp only [negateClause_eq_map] at ihd
                ext x
                simp only [Finset.mem_image, restrictSetClause_eq_filter, Finset.mem_filter,
                  List.toFinset_cons, Finset.mem_insert, negateClause_eq_map, List.map_cons,
                  Bool.not_false]
                constructor
                · rintro ⟨lit, ⟨rfl | rfl | hlit_d, hnf⟩, rfl⟩
                  · simp [ρ] at hnf
                  · exact Or.inl rfl
                  · right; rw [← ihd]
                    exact Finset.mem_image.2 ⟨lit, Finset.mem_filter.2 ⟨hlit_d, hnf⟩, rfl⟩
                · rintro (rfl | hx_r)
                  · exact ⟨((v, true), true), ⟨Or.inr (Or.inl rfl), by simp [ρ]⟩, rfl⟩
                  · rw [← ihd] at hx_r
                    rcases Finset.mem_image.1 hx_r with ⟨lit, hlit, rfl⟩
                    obtain ⟨hlit_d, hnf⟩ := Finset.mem_filter.1 hlit
                    exact ⟨lit, ⟨Or.inr (Or.inr hlit_d), hnf⟩, rfl⟩
            · simp only [liftXorClause_cons_true,
              List.mem_append, List.mem_map] at hcl
              rcases hcl with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
              · exfalso
                exact hnsat ⟨((v, false), true), by simp, by simp [ρ]⟩
              · have hnsat_d : ¬ SetClauseSatisfiedBy ρ d.toFinset := fun ⟨x, hx, hv⟩ =>
                  hnsat ⟨x, List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_toFinset.1 hx))), hv⟩
                have ihd := ih d hd hnsat_d
                simp only [negateClause_eq_map] at ihd
                ext x
                simp only [Finset.mem_image, restrictSetClause_eq_filter, Finset.mem_filter,
                  List.toFinset_cons, Finset.mem_insert, negateClause_eq_map, List.map_cons,
                  Bool.not_true]
                constructor
                · rintro ⟨lit, ⟨rfl | rfl | hlit_d, hnf⟩, rfl⟩
                  · simp [ρ] at hnf
                  · exact Or.inl rfl
                  · right; rw [← ihd]
                    exact Finset.mem_image.2 ⟨lit, Finset.mem_filter.2 ⟨hlit_d, hnf⟩, rfl⟩
                · rintro (rfl | hx_r)
                  · exact ⟨((v, true), false), ⟨Or.inr (Or.inl rfl), by simp [ρ]⟩, rfl⟩
                  · rw [← ihd] at hx_r
                    rcases Finset.mem_image.1 hx_r with ⟨lit, hlit, rfl⟩
                    obtain ⟨hlit_d, hnf⟩ := Finset.mem_filter.1 hlit
                    exact ⟨lit, ⟨Or.inr (Or.inr hlit_d), hnf⟩, rfl⟩
        rw [hcl_eq c₀ cl hcl_xor hA_nsat]
        simp only [toSetCNF_eq_toFinset, pebFormulaNeg_eq_negateCNF, negateCNF_eq_map,
          List.mem_toFinset, List.mem_map]
        exact ⟨negateClause c₀, ⟨c₀, hc₀, rfl⟩, rfl⟩
    -- Simulate `hm'` under `c ↦ c.image projLit` on clauses supported on `V × {true}`!
    have hmap_run : ∀ {A B : Finset (SetClause (V × Bool))} {ms : List _},
        (nConfigLTS (restrictSetCNF ρ (toSetCNF (pebXor G z))) s).MTr A ms B →
        (∀ c ∈ A, ∀ l ∈ c, l.1.2 = true) →
        ∃ ms'', (nConfigLTS (toSetCNF (pebFormulaNeg G z)) s).MTr
          (A.image fun c => c.image projLit) ms'' (B.image fun c => c.image projLit) := by
      intro A B ms htr
      induction htr with
      | refl => intro _; exact ⟨[], .refl⟩
      | @stepL M₁ mv M₂ rest M₃ hst _ ih =>
        intro htrue1
        have hcard : (M₂.image fun c => c.image projLit).card ≤ s :=
          Finset.card_image_le.trans hst.2
        cases hst.1 with
        | @download c hc =>
          obtain ⟨hctrue, hcmem⟩ := hrestrict_sub c hc
          have htrue2 : ∀ d ∈ insert c M₁, ∀ l ∈ d, l.1.2 = true := fun d hd =>
            (Finset.mem_insert.1 hd).elim (· ▸ hctrue) (htrue1 d)
          obtain ⟨ms'', hm''⟩ := ih htrue2
          refine ⟨.download (c.image projLit) :: ms'', .stepL ⟨?_, hcard⟩ hm''⟩
          rw [Finset.image_insert]
          exact .download hcmem
        | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg2 =>
          have hxtrue : x.2 = true := htrue1 c₁ h1 (x, true) hx1
          have hres_true : ∀ l ∈ setResolvent c₁ c₂ x, l.1.2 = true := by
            intro l hl
            rcases Finset.mem_union.1 hl with h | h
            · exact htrue1 c₁ h1 l (Finset.mem_of_mem_erase h)
            · exact htrue1 c₂ h2 l (Finset.mem_of_mem_erase h)
          have htrue2 : ∀ d ∈ insert (setResolvent c₁ c₂ x) M₁, ∀ l ∈ d, l.1.2 = true :=
            fun d hd => (Finset.mem_insert.1 hd).elim (· ▸ hres_true) (htrue1 d)
          obtain ⟨ms'', hm''⟩ := ih htrue2
          have hres_img : (setResolvent c₁ c₂ x).image projLit =
              setResolvent (c₁.image projLit) (c₂.image projLit) x.1 := by
            ext ⟨u, b⟩
            simp only [Finset.mem_image, setResolvent_eq_union, Finset.mem_union, Finset.mem_erase,
              projLit, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨w, a⟩, d⟩, (⟨hne, h1'⟩ | ⟨hne, h2'⟩), rfl, rfl⟩
              · left
                refine ⟨fun heq => hne (Prod.ext (Prod.ext (Prod.mk.inj heq).1
                  ((htrue1 c₁ h1 _ h1').trans hxtrue.symm)) (Prod.mk.inj heq).2),
                  ⟨((w, a), d), h1', rfl, rfl⟩⟩
              · right
                refine ⟨fun heq => hne (Prod.ext (Prod.ext (Prod.mk.inj heq).1
                  ((htrue1 c₂ h2 _ h2').trans hxtrue.symm)) (Prod.mk.inj heq).2),
                  ⟨((w, a), d), h2', rfl, rfl⟩⟩
            · rintro (⟨hne, ⟨⟨w, a⟩, d⟩, h1', rfl, rfl⟩ | ⟨hne, ⟨⟨w, a⟩, d⟩, h2', rfl, rfl⟩)
              · exact ⟨((w, a), d), Or.inl ⟨fun heq => hne (congrArg projLit heq), h1'⟩, rfl, rfl⟩
              · exact ⟨((w, a), d), Or.inr ⟨fun heq => hne (congrArg projLit heq), h2'⟩, rfl, rfl⟩
          refine ⟨.infer (c₁.image projLit) (c₂.image projLit) x.1 :: ms'',
            .stepL ⟨?_, hcard⟩ hm''⟩
          rw [Finset.image_insert, hres_img]
          exact .infer x.1 (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)
            (Finset.mem_image.2 ⟨(x, true), hx1, rfl⟩)
            (Finset.mem_image.2 ⟨(x, false), hx2, rfl⟩)
            (fun l hl => by rcases Finset.mem_image.1 hl with ⟨l', hl', rfl⟩; exact hneg2 l' hl')
        | @erase c =>
          by_cases hcM₁ : c ∈ M₁
          · have htrue2 : ∀ d ∈ M₁.erase c, ∀ l ∈ d, l.1.2 = true :=
              fun d hd => htrue1 d (Finset.mem_of_mem_erase hd)
            obtain ⟨ms'', hm''⟩ := ih htrue2
            have himg_er : ((M₁.erase c).image fun d => d.image projLit) =
                (M₁.image fun d => d.image projLit).erase (c.image projLit) := by
              ext y
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨d, ⟨hdc, hdM⟩, rfl⟩
                refine ⟨fun heq => hdc ?_, d, hdM, rfl⟩
                ext ⟨⟨u, a⟩, b⟩
                constructor
                · intro hmem
                  have ha : a = true := htrue1 d hdM _ hmem
                  subst ha
                  have hpi : (u, b) ∈ c.image projLit := heq ▸ Finset.mem_image.2 ⟨_, hmem, rfl⟩
                  rcases Finset.mem_image.1 hpi with ⟨⟨⟨u', a'⟩, b'⟩, hc', hpeq⟩
                  have ha' : a' = true := htrue1 c hcM₁ _ hc'
                  subst ha'
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
                  exact hc'
                · intro hmem
                  have ha : a = true := htrue1 c hcM₁ _ hmem
                  subst ha
                  have hpi : (u, b) ∈ d.image projLit :=
                    heq.symm ▸ Finset.mem_image.2 ⟨_, hmem, rfl⟩
                  rcases Finset.mem_image.1 hpi with ⟨⟨⟨u', a'⟩, b'⟩, hd', hpeq⟩
                  have ha' : a' = true := htrue1 d hdM _ hd'
                  subst ha'
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
                  exact hd'
              · rintro ⟨hne, d, hdM, rfl⟩
                exact ⟨d, ⟨fun hdc => hne (congrArg (Finset.image projLit) hdc), hdM⟩, rfl⟩
            refine ⟨.erase (c.image projLit) :: ms'', .stepL ⟨?_, hcard⟩ hm''⟩
            rw [himg_er]; exact .erase _
          · rw [Finset.erase_eq_of_notMem hcM₁] at ih
            exact ih htrue1
    obtain ⟨ms'', hm''⟩ := hmap_run hm' (fun _ h => absurd h (Finset.notMem_empty _))
    rw [Finset.image_empty] at hm''
    exact ⟨ms'', R_end.image fun c => c.image projLit, hm'',
      Finset.mem_image.2 ⟨∅, hemp', Finset.image_empty _⟩⟩
  have hne : ∃ s, NRefutableInSpace (pebXor G z) s :=
    ⟨2 * persistentReversiblePebblingPrice G z + 4, nRefutableInSpace_pebXor_le hG z⟩
  exact le_nClauseSpace hne fun s hs =>
    (blackPebblingPrice_le_nClauseSpace_pebFormulaNeg hG hdeg z).trans (nClauseSpace_le (hred hs))

end PositiveResolutionLowerBound

section K31Sharpness

/-- The star digraph `K_{3,1}` on `Fin 4`: three sources `0, 1, 2` pointing to the unique sink `3`
(in-degree `3`). -/
def k31Digraph : Digraph (Fin 4) where
  Adj u v := u.val < 3 ∧ v.val = 3

/-- Well-foundedness of `k31Digraph`. -/
theorem wellFounded_k31Digraph : WellFounded k31Digraph.Adj :=
  (InvImage.wf Fin.val wellFounded_lt).mono fun _ _ huv => by
    change _ < _; exact huv.2 ▸ huv.1

/-- `Black(K_{3,1}, 3) = 4`: placing a black pebble on sink `3` requires all three sources `0, 1, 2`
to hold pebbles simultaneously. -/
theorem blackPebblingPrice_k31Digraph : blackPebblingPrice k31Digraph (3 : Fin 4) = 4 := by
  have h4 : BlackPebblable k31Digraph 4 (3 : Fin 4) := by
    let v0 : Fin 4 := 0
    let v1 : Fin 4 := 1
    let v2 : Fin 4 := 2
    let v3 : Fin 4 := 3
    refine ⟨[.place v0, .place v1, .place v2, .place v3], {v3, v2, v1, v0}, ?_,
      Finset.mem_insert_self _ _⟩
    refine .stepL ⟨.place fun u hu => by exfalso; have := hu.2; simp [v0] at this, by decide⟩ ?_
    refine .stepL ⟨.place fun u hu => by exfalso; have := hu.2; simp [v1] at this, by decide⟩ ?_
    refine .stepL ⟨.place fun u hu => by exfalso; have := hu.2; simp [v2] at this, by decide⟩ ?_
    refine .stepL ⟨.place fun u hu => ?_, by decide⟩ .refl
    have hlt : u.val < 3 := hu.1
    fin_cases u
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _
    · exact absurd hlt (by decide)
  apply blackPebblingPrice_eq h4
  intro k ⟨ms, S, hS, h3S⟩
  by_contra hlt
  have hno3 : ∀ {A B : Finset (Fin 4)} {ms : List (Move (Fin 4))},
      (blackPebbleGame k31Digraph k).MTr A ms B → (3 : Fin 4) ∉ A → (3 : Fin 4) ∉ B := by
    intro A B ms htr
    induction htr with
    | refl => exact id
    | @stepL A₁ mv A₂ rest A₃ hst _ ih =>
      intro hnot
      apply ih
      cases hst.1 with
      | place hpreds =>
        intro hm
        rcases Finset.mem_insert.1 hm with heq | hA₁
        · subst heq
          have hsub : (Finset.univ : Finset (Fin 4)) ⊆ insert (3 : Fin 4) A₁ := by
            intro x _
            fin_cases x
            · exact Finset.mem_insert_of_mem (hpreds (0 : Fin 4) ⟨by decide, rfl⟩)
            · exact Finset.mem_insert_of_mem (hpreds (1 : Fin 4) ⟨by decide, rfl⟩)
            · exact Finset.mem_insert_of_mem (hpreds (2 : Fin 4) ⟨by decide, rfl⟩)
            · exact Finset.mem_insert_self _ _
          have hcard := Finset.card_le_card hsub
          simp only [Finset.card_univ, Fintype.card_fin] at hcard
          have := hst.2
          omega
        · exact hnot hA₁
      | remove => exact fun hm => hnot (Finset.mem_of_mem_erase hm)
  exact hno3 hS (Finset.notMem_empty _) h3S

/-- **Sharpness of the in-degree `≤ 2` hypothesis**: on `K_{3,1}`, `P-CS(Peb_{K_{3,1}}) ≤ 3` and
`N-CS(\widehat{Peb_{K_{3,1}}}) ≤ 3`, strictly smaller than `Black(K_{3,1}, 3) = 4`. -/
theorem k31_black_gt_pClauseSpace :
    blackPebblingPrice k31Digraph (3 : Fin 4) = 4 ∧
    pClauseSpace (pebFormula k31Digraph (3 : Fin 4)) ≤ 3 ∧
    nClauseSpace (pebFormulaNeg k31Digraph (3 : Fin 4)) ≤ 3 := by
  have hp3 : pClauseSpace (pebFormula k31Digraph (3 : Fin 4)) ≤ 3 := by
    apply pClauseSpace_le
    set Φ := toSetCNF (pebFormula k31Digraph (3 : Fin 4))
    let v0 : Fin 4 := 0
    let v1 : Fin 4 := 1
    let v2 : Fin 4 := 2
    let v3 : Fin 4 := 3
    have hsrc : ∀ (i : Fin 4), i.val < 3 → ({(i, true)} : SetClause (Fin 4)) ∈ Φ := by
      intro i hi
      simp only [Φ, toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      refine ⟨pebClause k31Digraph i,
        Or.inr ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩, ?_⟩
      ext l; simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
        List.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro (⟨u, hu, _⟩ | rfl)
        · have := ((mem_predList k31Digraph).1 hu).2; omega
        · rfl
      · rintro rfl; exact Or.inr rfl
    have hax3 : ({(v0, false), (v1, false), (v2, false), (v3, true)} : SetClause (Fin 4)) ∈ Φ := by
      simp only [Φ, toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      refine ⟨pebClause k31Digraph v3,
        Or.inr ⟨v3, Finset.mem_toList.2 (Finset.mem_univ v3), rfl⟩, ?_⟩
      ext ⟨u, b⟩
      simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
        List.mem_singleton,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨w, hw, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have hlt := ((mem_predList k31Digraph).1 hw).1
          fin_cases w
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact absurd hlt (by decide)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨v0, (mem_predList k31Digraph).2 ⟨by decide, rfl⟩, rfl, rfl⟩
        · exact Or.inl ⟨v1, (mem_predList k31Digraph).2 ⟨by decide, rfl⟩, rfl, rfl⟩
        · exact Or.inl ⟨v2, (mem_predList k31Digraph).2 ⟨by decide, rfl⟩, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hsink : ({(v3, false)} : SetClause (Fin 4)) ∈ Φ := by
      simp only [Φ, toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      exact ⟨[(v3, false)], Or.inl rfl, by ext l; simp⟩
    set c0 : SetClause (Fin 4) := {(v0, false), (v1, false), (v2, false), (v3, true)}
    set c1 : SetClause (Fin 4) := {(v1, false), (v2, false), (v3, true)}
    set c2 : SetClause (Fin 4) := {(v2, false), (v3, true)}
    set c3 : SetClause (Fin 4) := {(v3, true)}
    have hr1 : setResolvent {(v0, true)} c0 v0 = c1 := by decide
    have hr2 : setResolvent {(v1, true)} c1 v1 = c2 := by decide
    have hr3 : setResolvent {(v2, true)} c2 v2 = c3 := by decide
    have hr4 : setResolvent c3 {(v3, false)} v3 = ∅ := by decide
    have her1 : ((insert c1 (insert {(v0, true)} {c0}) :
        Finset (SetClause (Fin 4))).erase c0).erase {(v0, true)} = {c1} := by decide
    have her2 : ((insert c2 (insert {(v1, true)} {c1}) :
        Finset (SetClause (Fin 4))).erase c1).erase {(v1, true)} = {c2} := by decide
    have her3 : ((insert c3 (insert {(v2, true)} {c2}) :
        Finset (SetClause (Fin 4))).erase c2).erase {(v2, true)} = {c3} := by decide
    refine ⟨[.download c0, .download {(v0, true)}, .infer {(v0, true)} c0 v0,
        .erase c0, .erase {(v0, true)}, .download {(v1, true)}, .infer {(v1, true)} c1 v1,
        .erase c1, .erase {(v1, true)}, .download {(v2, true)}, .infer {(v2, true)} c2 v2,
        .erase c2, .erase {(v2, true)}, .download {(v3, false)}, .infer c3 {(v3, false)} v3],
      insert ∅ (insert {(v3, false)} {c3}), ?_, Finset.mem_insert_self _ _⟩
    refine .stepL ⟨.download hax3, by decide⟩ ?_
    refine .stepL ⟨.download (hsrc v0 (by decide)), by decide⟩ ?_
    refine .stepL ⟨hr1 ▸ PConfigStep.infer v0 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by decide) (by decide)
      (fun l hl => by rw [Finset.mem_singleton.1 hl]), by decide⟩ ?_
    refine .stepL ⟨.erase c0, by decide⟩ ?_
    refine .stepL ⟨her1 ▸ PConfigStep.erase {(v0, true)}, by decide⟩ ?_
    refine .stepL ⟨.download (hsrc v1 (by decide)), by decide⟩ ?_
    refine .stepL ⟨hr2 ▸ PConfigStep.infer v1 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by decide) (by decide)
      (fun l hl => by rw [Finset.mem_singleton.1 hl]), by decide⟩ ?_
    refine .stepL ⟨.erase c1, by decide⟩ ?_
    refine .stepL ⟨her2 ▸ PConfigStep.erase {(v1, true)}, by decide⟩ ?_
    refine .stepL ⟨.download (hsrc v2 (by decide)), by decide⟩ ?_
    refine .stepL ⟨hr3 ▸ PConfigStep.infer v2 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by decide) (by decide)
      (fun l hl => by rw [Finset.mem_singleton.1 hl]), by decide⟩ ?_
    refine .stepL ⟨.erase c2, by decide⟩ ?_
    refine .stepL ⟨her3 ▸ PConfigStep.erase {(v2, true)}, by decide⟩ ?_
    refine .stepL ⟨.download hsink, by decide⟩ ?_
    refine .stepL ⟨hr4 ▸ PConfigStep.infer v3
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (Finset.mem_insert_self _ _) (by decide) (by decide)
      (fun l hl => by rw [Finset.mem_singleton.1 hl]), by decide⟩ .refl
  exact ⟨blackPebblingPrice_k31Digraph, hp3,
    by rw [pebFormulaNeg_eq_negateCNF, ← pClauseSpace_eq_nClauseSpace_negateCNF]; exact hp3⟩

end K31Sharpness

end Papers.arxiv_2608_06443
