module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.ComplexityNPHard
public import CslibFrontier.Computability.Complexity.Classes.NP

import Papers.arxiv_2608_18007.ComplexityVerifier
import Papers.arxiv_2608_18007.ComplexitySoundness
import Papers.arxiv_2608_18007.PartialConcretizations
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# NP Membership and NP-Completeness of the Word Problem (Section 5, `lem:inNP`, `thm:recognize`)

This module proves Lemma `lem:inNP` (`main.tex:748-753`) and Theorem `thm:recognize`
(`main.tex:756-761`): deciding `w ∈ s.lang` is in `NP` and hence `NP`-complete
(`Cslib.Complexity.NPComplete`) for both pure and full synchronized regular expressions.

Completeness uses `exists_partialConcretization_full_sharp_nodup` (Theorem `thm:pconcPolyFull`) to
build a polynomially sized certificate accepted by `checkFullCert` (defined in
`Papers.arxiv_2608_18007.ComplexityVerifier` and proved sound in
`Papers.arxiv_2608_18007.ComplexitySoundness`). Pure sregex `NP` membership then follows via
`polyTimeReducible_pureWordProblem_fullWordProblem`.

## Main results

* `Papers.arxiv_2608_18007.fullWordProblem_mem_NP`,
  `Papers.arxiv_2608_18007.pureWordProblem_mem_NP`: Lemma `lem:inNP` for full and pure
  sregexes.
* `Papers.arxiv_2608_18007.pureWordProblem_npComplete`,
  `Papers.arxiv_2608_18007.fullWordProblem_npComplete`: Theorem `thm:recognize` for pure and
  full sregexes.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 5 (Lemma `lem:inNP`, Theorem `thm:recognize`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity Turing.MultiTapeTM

section Completeness

private theorem length_labelsList_le_size : ∀ t : FullSRegex Bool ℕ, t.labelsList.length ≤ t.size
  | .empty | .epsilon | .char _ => by simp [FullSRegex.labelsList, FullSRegex.size]
  | .concat r t => by
    have hr := length_labelsList_le_size r
    have ht := length_labelsList_le_size t
    simp only [FullSRegex.labelsList_concat, FullSRegex.size_concat, List.length_append]
    omega
  | .up r => by
    have hr := length_labelsList_le_size r
    simp only [FullSRegex.labelsList_up, FullSRegex.size_up]
    omega
  | .alt _ r t => by
    have hr := length_labelsList_le_size r
    have ht := length_labelsList_le_size t
    simp only [FullSRegex.labelsList_alt, FullSRegex.size_alt, List.length_cons, List.length_append]
    omega
  | .star _ r => by
    have hr := length_labelsList_le_size r
    simp only [FullSRegex.labelsList_star, FullSRegex.size_star, List.length_cons]
    omega

private def SemValid (s : FullSRegex Bool ℕ) (P : PartialConcretization ℕ)
    (st : StepEntry) : Prop :=
  ∃ (hk : st.1.1 < s.size) (hi : st.1.2 < P.size),
    P.evalFull ((rpnSubexprs s)[st.1.1]'(by rw [length_rpnSubexprs]; exact hk))
      ⟨st.1.2, hi⟩ = some st.2

private theorem findStep_of_semValid {s : FullSRegex Bool ℕ} {P : PartialConcretization ℕ}
    {ver : List StepEntry} (hver : ∀ st ∈ ver, SemValid s P st)
    {k' i' : ℕ} {u' : List Bool} (hmemV : ((k', i'), u') ∈ ver) :
    findStep ver k' i' = some u' := by
  have hsome : (ver.find? fun e => e.1.1 == k' && e.1.2 == i').isSome :=
    List.find?_isSome.mpr ⟨((k', i'), u'), hmemV, by simp⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨ent, hent⟩
  have hent_mem := List.mem_of_find?_eq_some hent
  have hent_eq := List.find?_some hent
  simp only [Bool.and_eq_true, beq_iff_eq] at hent_eq
  obtain ⟨hk1, hi1, he1⟩ := hver ent hent_mem
  obtain ⟨hk2, hi2, he2⟩ := hver ((k', i'), u') hmemV
  have hu_eq : ent.2 = u' := by
    have hsub_eq : ((rpnSubexprs s)[ent.1.1]'(by rw [length_rpnSubexprs]; exact hk1)) =
        ((rpnSubexprs s)[k']'(by rw [length_rpnSubexprs]; exact hk2)) := by
      congr 1; exact hent_eq.1
    have hfin_eq : (⟨ent.1.2, hi1⟩ : Fin P.size) = ⟨i', hi2⟩ := Fin.ext hent_eq.2
    rw [hsub_eq, hfin_eq] at he1
    exact Option.some.inj (he1.symm.trans he2)
  simp [findStep_eq_find, hent, hu_eq]

private theorem build_eval_trace (s : FullSRegex Bool ℕ) (P : PartialConcretization ℕ)
    (nodes : List RPNNode) (hlenNodes : nodes.length = s.size)
    (alts : List AltEntry) (stars : List StarEntry) (pars : List ParEntry)
    (hfindAlt_eq : ∀ {l : ℕ} (_ : l ∈ s.labelsList) (i : Fin P.size) (ch : Choice),
      P.alt l i = some ch →
      findAlt alts l i.val = some (match ch with | .left => false | .right => true))
    (hfindStar_eq : ∀ {l : ℕ} (_ : l ∈ s.labelsList) (i : Fin P.size) (js : List (Fin P.size)),
      P.star l i = some js → findStar stars l i.val = some (js.map Fin.val))
    (hfindParent_eq : ∀ (j p : Fin P.size), P.parent? j = some p →
      findParent pars j.val = some p.val) :
    ∀ (t : FullSRegex Bool ℕ) (base : ℕ)
      (_ : ∀ j (hj : j < t.size),
        (rpnSubexprs s)[base + j]? =
          some ((rpnSubexprs t)[j]'(by rw [length_rpnSubexprs]; exact hj)))
      (_ : ∀ j (hj : j < t.size),
        nodes[base + j]? =
          some ((rpnNodesExpected base t)[j]'(by rw [length_rpnNodesExpected]; exact hj)))
      (_ : ∀ l ∈ t.labelsList, l ∈ s.labelsList)
      (_ : base + t.size ≤ s.size)
      (i : Fin P.size) (u : List Bool),
      P.evalFull t i = some u →
      ∃ tr : List StepEntry,
        (∀ st ∈ tr, st.1.1 < s.size ∧ st.1.2 < P.size ∧ st.2.length ≤ u.length) ∧
        (∀ st ∈ tr, SemValid s P st) ∧
        (∀ (acc : List StepEntry), (∀ st ∈ acc, SemValid s P st) →
          ∀ idx (hidx : idx < tr.length),
            checkOneStep nodes alts stars pars ((tr.take idx).reverse ++ acc) (tr[idx]'hidx) =
              true) ∧
        ((base + t.size - 1, i.val), u) ∈ tr := by
  have hfind_sem := @findStep_of_semValid s P
  intro t
  induction t with
  | empty =>
    intro _ _ _ _ _ _ _ hev; simp [PartialConcretization.evalFull_empty] at hev
  | epsilon =>
    intro base hsub hnd _ hbound i u hev
    have hu : u = [] := Option.some.inj
      (by simpa [PartialConcretization.evalFull_epsilon] using hev.symm)
    subst hu
    have hb : base < s.size := by simp at hbound; omega
    refine ⟨[((base, i.val), [])], ?_, ?_, ?_, by simp⟩
    · intro st hst; rw [List.mem_singleton] at hst; subst hst; exact ⟨hb, i.isLt, le_rfl⟩
    · intro st hst; rw [List.mem_singleton] at hst; subst hst
      refine ⟨hb, i.isLt, ?_⟩
      have h1 := hsub 0 (by simp)
      have h2 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := base)
        (by rw [length_rpnSubexprs]; exact hb)
      rw [Nat.add_zero] at h1
      rw [Option.some.inj (h2.symm.trans h1)]
      exact PartialConcretization.evalFull_epsilon P _
    · intro acc _ idx hidx
      have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      have hn := hnd 0 (by simp)
      rw [Nat.add_zero] at hn
      have hgetD : nodes.getD base (0, (0, 0)) = (1, (0, 0)) := by
        rw [List.getD_eq_getElem?_getD, hn]; rfl
      simp only [List.getElem_cons_zero, checkOneStep_eq, hlenNodes, decide_eq_true hb,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetD,
        show (1 == 0) = false by decide, beq_self_eq_true]
  | char a =>
    intro base hsub hnd _ hbound i u hev
    have hu : u = [a] := Option.some.inj
      (by simpa [PartialConcretization.evalFull_char] using hev.symm)
    subst hu
    have hb : base < s.size := by simp at hbound; omega
    refine ⟨[((base, i.val), [a])], ?_, ?_, ?_, by simp⟩
    · intro st hst; rw [List.mem_singleton] at hst; subst hst; exact ⟨hb, i.isLt, le_rfl⟩
    · intro st hst; rw [List.mem_singleton] at hst; subst hst
      refine ⟨hb, i.isLt, ?_⟩
      have h1 := hsub 0 (by simp)
      have h2 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := base)
        (by rw [length_rpnSubexprs]; exact hb)
      rw [Nat.add_zero] at h1
      rw [Option.some.inj (h2.symm.trans h1)]
      exact PartialConcretization.evalFull_char P _ _
    · intro acc _ idx hidx
      have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      have hn := hnd 0 (by simp)
      rw [Nat.add_zero] at hn
      cases a
      · have hgetD : nodes.getD base (0, (0, 0)) = (2, (0, 0)) := by
          rw [List.getD_eq_getElem?_getD, hn]; rfl
        simp only [List.getElem_cons_zero, checkOneStep_eq, hlenNodes, decide_eq_true hb,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetD,
          show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true]
      · have hgetD : nodes.getD base (0, (0, 0)) = (3, (0, 0)) := by
          rw [List.getD_eq_getElem?_getD, hn]; rfl
        simp only [List.getElem_cons_zero, checkOneStep_eq, hlenNodes, decide_eq_true hb,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetD,
          show (3 == 0) = false by decide, show (3 == 1) = false by decide,
          show (3 == 2) = false by decide, beq_self_eq_true]
  | concat r t ihr iht =>
    intro base hsub hnd hlab hbound i u hev
    rw [PartialConcretization.evalFull_concat] at hev
    cases hr : P.evalFull r i with
    | none => simp [hr] at hev
    | some u₁ =>
      cases ht : P.evalFull t i with
      | none => simp [hr, ht] at hev
      | some u₂ =>
        simp only [hr, ht, Option.some.injEq] at hev
        subst hev
        have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
        have htpos : 1 ≤ t.size := FullSRegex.size_pos t
        have hsub1 : ∀ j (hj : j < r.size), (rpnSubexprs s)[base + j]? =
            some ((rpnSubexprs r)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
          intro j hj
          rw [hsub j (by simp; omega)]
          congr 1; simp only [rpnSubexprs_concat]
          rw [List.getElem_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem_append_left (by rw [length_rpnSubexprs]; exact hj)]
        have hsub2 : ∀ j (hj : j < t.size), (rpnSubexprs s)[base + r.size + j]? =
            some ((rpnSubexprs t)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
          intro j hj
          rw [Nat.add_assoc, hsub (r.size + j) (by simp; omega)]
          congr 1; simp only [rpnSubexprs_concat]
          rw [List.getElem_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem_append_right (by rw [length_rpnSubexprs]; omega)]
          simp [length_rpnSubexprs]
        have hnd1 : ∀ j (hj : j < r.size), nodes[base + j]? =
            some ((rpnNodesExpected base r)[j]'(by rw [length_rpnNodesExpected]; exact hj)) := by
          intro j hj
          rw [hnd j (by simp; omega)]
          congr 1; simp only [rpnNodesExpected_concat]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hj)]
        have hnd2 : ∀ j (hj : j < t.size), nodes[base + r.size + j]? =
            some ((rpnNodesExpected (base + r.size) t)[j]'(by
              rw [length_rpnNodesExpected]; exact hj)) := by
          intro j hj
          rw [Nat.add_assoc, hnd (r.size + j) (by simp; omega)]
          congr 1; simp only [rpnNodesExpected_concat]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_right (by rw [length_rpnNodesExpected]; omega)]
          simp [length_rpnNodesExpected]
        obtain ⟨tr₁, hb₁, hsem₁, hchk₁, hmem₁⟩ := ihr base hsub1 hnd1
          (fun l hl => hlab l (by simp [hl]))
          (by simp at hbound; omega) i u₁ hr
        obtain ⟨tr₂, hb₂, hsem₂, hchk₂, hmem₂⟩ := iht (base + r.size) hsub2 hnd2
          (fun l hl => hlab l (by simp [hl]))
          (by simp at hbound; omega) i u₂ ht
        let topK := base + r.size + t.size
        have htop_lt : topK < s.size := by simp at hbound; omega
        have htop_eq : base + (r.size + t.size) = topK := by omega
        have htop_sub : (rpnSubexprs s)[topK]? = some (.concat r t) := by
          have h1 := hsub (r.size + t.size) (by simp)
          rw [htop_eq] at h1
          have h2 := rpnSubexprs_last (.concat r t)
          simp only [FullSRegex.size_concat, Nat.add_sub_cancel] at h2
          rw [List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; simp)] at h2
          rw [← Option.some.inj h2]; exact h1
        have htop_nd : nodes.getD topK (0, (0, 0)) =
            (4, (base + r.size - 1, base + r.size + t.size - 1)) := by
          have h1 := hnd (r.size + t.size) (by simp)
          rw [htop_eq] at h1
          have h2 := rpnNodesExpected_last_concat base r t
          rw [List.getElem?_eq_getElem
            (by rw [length_rpnNodesExpected]; simp)] at h2
          rw [List.getD_eq_getElem?_getD, h1, Option.some.inj h2]; rfl
        let tr := tr₁ ++ tr₂ ++ [((topK, i.val), u₁ ++ u₂)]
        have hsem_top : SemValid s P ((topK, i.val), u₁ ++ u₂) := by
          refine ⟨htop_lt, i.isLt, ?_⟩
          have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := topK)
            (by rw [length_rpnSubexprs]; exact htop_lt)
          rw [htop_sub] at h1
          rw [← Option.some.inj h1, PartialConcretization.evalFull_concat, hr, ht]
        have hsem : ∀ st ∈ tr, SemValid s P st := by
          intro st hst
          rcases List.mem_append.mp hst with h12 | htop
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hsem₁ st h1
            · exact hsem₂ st h2
          · rw [List.mem_singleton] at htop; subst htop; exact hsem_top
        refine ⟨tr, ?_, hsem, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with h12 | htop
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨a, b, c⟩ := hb₁ st h1; exact ⟨a, b, c.trans (by simp)⟩
            · obtain ⟨a, b, c⟩ := hb₂ st h2; exact ⟨a, b, c.trans (by simp)⟩
          · rw [List.mem_singleton] at htop; subst htop; exact ⟨htop_lt, i.isLt, le_rfl⟩
        · intro acc hacc idx hidx
          have hlen_tr : tr.length = tr₁.length + tr₂.length + 1 := by
            simp only [tr, List.length_append, List.length_singleton]
          by_cases h1 : idx < tr₁.length
          · have hget : tr[idx]'hidx = tr₁[idx]'h1 := by
              simp only [tr]; rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left h1]
            have htake : tr.take idx = tr₁.take idx := by
              simp only [tr,
                List.take_append_of_le_length (by simp; omega : idx ≤ (tr₁ ++ tr₂).length),
                List.take_append_of_le_length (by omega : idx ≤ tr₁.length)]
            rw [hget, htake]; exact hchk₁ acc hacc idx h1
          · by_cases h2 : idx < tr₁.length + tr₂.length
            · have hget : tr[idx]'hidx = tr₂[idx - tr₁.length]'(by omega) := by
                simp only [tr]; rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by omega)]
              have htake : (tr.take idx).reverse ++ acc =
                  (tr₂.take (idx - tr₁.length)).reverse ++ (tr₁.reverse ++ acc) := by
                simp only [tr]
                rw [List.take_append_of_le_length (by simp; omega : idx ≤ (tr₁ ++ tr₂).length),
                  List.take_append, List.take_of_length_le (by omega : tr₁.length ≤ idx),
                  List.reverse_append, List.append_assoc]
              rw [hget, htake]
              refine hchk₂ (tr₁.reverse ++ acc) (fun st hst => ?_) (idx - tr₁.length) (by omega)
              rcases List.mem_append.mp hst with hm | ha
              · exact hsem₁ st (List.mem_reverse.mp hm)
              · exact hacc st ha
            · have hidx_eq : idx = tr₁.length + tr₂.length := by omega
              subst hidx_eq
              have hget : tr[tr₁.length + tr₂.length]'hidx = ((topK, i.val), u₁ ++ u₂) := by
                simp only [tr]; rw [List.getElem_append_right (by simp)]; simp
              have htake : (tr.take (tr₁.length + tr₂.length)).reverse ++ acc =
                  tr₂.reverse ++ tr₁.reverse ++ acc := by
                simp only [tr]
                rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
                  List.reverse_append]
              rw [hget, htake]
              set ver := tr₂.reverse ++ tr₁.reverse ++ acc
              have hver_sem : ∀ st ∈ ver, SemValid s P st := by
                intro st hst
                rcases List.mem_append.mp hst with h21 | ha
                · rcases List.mem_append.mp h21 with h2' | h1'
                  · exact hsem₂ st (List.mem_reverse.mp h2')
                  · exact hsem₁ st (List.mem_reverse.mp h1')
                · exact hacc st ha
              have hf1 : findStep ver (base + r.size - 1) i.val = some u₁ :=
                hfind_sem hver_sem (by simp [ver, hmem₁])
              have hf2 : findStep ver (base + r.size + t.size - 1) i.val = some u₂ :=
                hfind_sem hver_sem (by simp [ver, hmem₂])
              simp only [checkOneStep_eq, hlenNodes, decide_eq_true htop_lt, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, htop_nd, show (4 == 0) = false by decide,
                show (4 == 1) = false by decide, show (4 == 2) = false by decide,
                show (4 == 3) = false by decide, beq_self_eq_true, hf1, hf2, Option.elim_some]
        · have htopK : base + (r.concat t).size - 1 = topK := by
            simp only [FullSRegex.size_concat, topK]; omega
          rw [htopK]
          simp only [tr, List.mem_append, List.mem_singleton]
          exact Or.inr trivial
  | up r ihr =>
    intro base hsub hnd hlab hbound i u hev
    rw [PartialConcretization.evalFull_up] at hev
    cases hpar : P.parent? i with
    | none => simp [hpar] at hev
    | some p =>
      simp only [hpar] at hev
      have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
      have hsub1 : ∀ j (hj : j < r.size), (rpnSubexprs s)[base + j]? =
          some ((rpnSubexprs r)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
        intro j hj
        rw [hsub j (by simp; omega)]
        congr 1; simp only [rpnSubexprs_up]
        exact List.getElem_append_left (by rw [length_rpnSubexprs]; exact hj)
      have hnd1 : ∀ j (hj : j < r.size), nodes[base + j]? =
          some ((rpnNodesExpected base r)[j]'(by rw [length_rpnNodesExpected]; exact hj)) := by
        intro j hj
        rw [hnd j (by simp; omega)]
        congr 1; simp only [rpnNodesExpected_up]
        exact List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hj)
      obtain ⟨tr₁, hb₁, hsem₁, hchk₁, hmem₁⟩ := ihr base hsub1 hnd1
        (fun l hl => hlab l (by simpa using hl))
        (by simp at hbound; omega) p u hev
      let topK := base + r.size
      have htop_lt : topK < s.size := by simp at hbound; omega
      have htop_sub : (rpnSubexprs s)[topK]? = some (.up r) := by
        have h1 := hsub r.size (by simp)
        have h2 := rpnSubexprs_last (.up r)
        simp only [FullSRegex.size_up, Nat.add_sub_cancel] at h2
        rw [List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; simp)] at h2
        rw [← Option.some.inj h2]; exact h1
      have htop_nd : nodes.getD topK (0, (0, 0)) = (5, (base + r.size - 1, 0)) := by
        have h1 := hnd r.size (by simp)
        have h2 := rpnNodesExpected_last_up base r
        rw [List.getElem?_eq_getElem
          (by rw [length_rpnNodesExpected]; simp)] at h2
        rw [List.getD_eq_getElem?_getD, h1, Option.some.inj h2]; rfl
      let tr := tr₁ ++ [((topK, i.val), u)]
      have hsem_top : SemValid s P ((topK, i.val), u) := by
        refine ⟨htop_lt, i.isLt, ?_⟩
        have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := topK)
          (by rw [length_rpnSubexprs]; exact htop_lt)
        rw [htop_sub] at h1
        rw [← Option.some.inj h1, PartialConcretization.evalFull_up, hpar]
        exact hev
      refine ⟨tr, ?_, ?_, ?_, ?_⟩
      · intro st hst
        rcases List.mem_append.mp hst with h1 | htop
        · exact hb₁ st h1
        · rw [List.mem_singleton] at htop; subst htop; exact ⟨htop_lt, i.isLt, le_rfl⟩
      · intro st hst
        rcases List.mem_append.mp hst with h1 | htop
        · exact hsem₁ st h1
        · rw [List.mem_singleton] at htop; subst htop; exact hsem_top
      · intro acc hacc idx hidx
        have hlen_tr : tr.length = tr₁.length + 1 := by
          simp only [tr, List.length_append, List.length_singleton]
        by_cases h1 : idx < tr₁.length
        · have hget : tr[idx]'hidx = tr₁[idx]'h1 := by
            simp only [tr]; exact List.getElem_append_left h1
          have htake : tr.take idx = tr₁.take idx := by
            simp only [tr, List.take_append_of_le_length (by omega : idx ≤ tr₁.length)]
          rw [hget, htake]; exact hchk₁ acc hacc idx h1
        · have hidx_eq : idx = tr₁.length := by omega
          subst hidx_eq
          have hget : tr[tr₁.length]'hidx = ((topK, i.val), u) := by
            simp only [tr]; rw [List.getElem_append_right le_rfl]; simp
          have htake : (tr.take tr₁.length).reverse ++ acc = tr₁.reverse ++ acc := by
            simp only [tr, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
          rw [hget, htake]
          set ver := tr₁.reverse ++ acc
          have hver_sem : ∀ st ∈ ver, SemValid s P st := by
            intro st hst
            rcases List.mem_append.mp hst with h1' | ha
            · exact hsem₁ st (List.mem_reverse.mp h1')
            · exact hacc st ha
          have hfp : findParent pars i.val = some p.val := hfindParent_eq i p hpar
          have hf1 : findStep ver (base + r.size - 1) p.val = some u :=
            hfind_sem hver_sem (by simp [ver, hmem₁])
          simp only [checkOneStep_eq, hlenNodes, decide_eq_true htop_lt, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, htop_nd, show (5 == 0) = false by decide,
            show (5 == 1) = false by decide, show (5 == 2) = false by decide,
            show (5 == 3) = false by decide, show (5 == 4) = false by decide,
            beq_self_eq_true, hfp, hf1, Option.elim_some]
      · have htopK : base + r.up.size - 1 = topK := by simp only [FullSRegex.size_up, topK]; omega
        rw [htopK]
        simp only [tr, List.mem_append, List.mem_singleton]
        exact Or.inr trivial
  | alt l r t ihr iht =>
    intro base hsub hnd hlab hbound i u hev
    rw [PartialConcretization.evalFull_alt] at hev
    have hl_mem : l ∈ s.labelsList := hlab l (by simp)
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have htpos : 1 ≤ t.size := FullSRegex.size_pos t
    let topK := base + r.size + t.size
    have htop_lt : topK < s.size := by simp at hbound; omega
    have htop_eq : base + (r.size + t.size) = topK := by omega
    have htop_sub : (rpnSubexprs s)[topK]? = some (.alt l r t) := by
      have h1 := hsub (r.size + t.size) (by simp)
      rw [htop_eq] at h1
      have h2 := rpnSubexprs_last (.alt l r t)
      simp only [FullSRegex.size_alt, Nat.add_sub_cancel] at h2
      rw [List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; simp)] at h2
      rw [← Option.some.inj h2]; exact h1
    have htop_nd : nodes.getD topK (0, (0, 0)) =
        (2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1)) := by
      have h1 := hnd (r.size + t.size) (by simp)
      rw [htop_eq] at h1
      have h2 := rpnNodesExpected_last_alt base l r t
      rw [List.getElem?_eq_getElem
        (by rw [length_rpnNodesExpected]; simp)] at h2
      rw [List.getD_eq_getElem?_getD, h1, Option.some.inj h2]; rfl
    have hne0 : (2 * l + 6 == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (2 * l + 6 == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (2 * l + 6 == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (2 * l + 6 == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (2 * l + 6 == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (2 * l + 6 == 5) = false := beq_false_of_ne (by omega)
    have hev2 : ((2 * l + 6) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    have hdiv : (2 * l + 6 - 6) / 2 = l := by omega
    cases haltP : P.alt l i with
    | none => simp [haltP] at hev
    | some ch =>
      rw [haltP] at hev
      have hfa := hfindAlt_eq hl_mem i ch haltP
      cases ch with
      | left =>
        have hsub1 : ∀ j (hj : j < r.size), (rpnSubexprs s)[base + j]? =
            some ((rpnSubexprs r)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
          intro j hj
          rw [hsub j (by simp; omega)]
          congr 1; simp only [rpnSubexprs_alt]
          rw [List.getElem_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem_append_left (by rw [length_rpnSubexprs]; exact hj)]
        have hnd1 : ∀ j (hj : j < r.size), nodes[base + j]? =
            some ((rpnNodesExpected base r)[j]'(by rw [length_rpnNodesExpected]; exact hj)) := by
          intro j hj
          rw [hnd j (by simp; omega)]
          congr 1; simp only [rpnNodesExpected_alt]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hj)]
        obtain ⟨tr₁, hb₁, hsem₁, hchk₁, hmem₁⟩ := ihr base hsub1 hnd1
          (fun l' hl' => hlab l' (by simp [hl']))
          (by simp at hbound; omega) i u hev
        let tr := tr₁ ++ [((topK, i.val), u)]
        have hsem_top : SemValid s P ((topK, i.val), u) := by
          refine ⟨htop_lt, i.isLt, ?_⟩
          have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := topK)
            (by rw [length_rpnSubexprs]; exact htop_lt)
          rw [htop_sub] at h1
          rw [← Option.some.inj h1, PartialConcretization.evalFull_alt, haltP, hev]
        refine ⟨tr, ?_, ?_, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with h1 | htop
          · exact hb₁ st h1
          · rw [List.mem_singleton] at htop; subst htop; exact ⟨htop_lt, i.isLt, le_rfl⟩
        · intro st hst
          rcases List.mem_append.mp hst with h1 | htop
          · exact hsem₁ st h1
          · rw [List.mem_singleton] at htop; subst htop; exact hsem_top
        · intro acc hacc idx hidx
          have hlen_tr : tr.length = tr₁.length + 1 := by
            simp only [tr, List.length_append, List.length_singleton]
          by_cases h1 : idx < tr₁.length
          · have hget : tr[idx]'hidx = tr₁[idx]'h1 := by
              simp only [tr]; exact List.getElem_append_left h1
            have htake : tr.take idx = tr₁.take idx := by
              simp only [tr, List.take_append_of_le_length (by omega : idx ≤ tr₁.length)]
            rw [hget, htake]; exact hchk₁ acc hacc idx h1
          · have hidx_eq : idx = tr₁.length := by omega
            subst hidx_eq
            have hget : tr[tr₁.length]'hidx = ((topK, i.val), u) := by
              simp only [tr]; rw [List.getElem_append_right le_rfl]; simp
            have htake : (tr.take tr₁.length).reverse ++ acc = tr₁.reverse ++ acc := by
              simp only [tr, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
            rw [hget, htake]
            set ver := tr₁.reverse ++ acc
            have hver_sem : ∀ st ∈ ver, SemValid s P st := by
              intro st hst
              rcases List.mem_append.mp hst with h1' | ha
              · exact hsem₁ st (List.mem_reverse.mp h1')
              · exact hacc st ha
            have hf1 : findStep ver (base + r.size - 1) i.val = some u :=
              hfind_sem hver_sem (by simp [ver, hmem₁])
            simp only [checkOneStep_eq, hlenNodes, decide_eq_true htop_lt, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, htop_nd, hne0, hne1, hne2, hne3, hne4, hne5,
              hev2, hdiv, hfa, Option.elim_some, hf1, beq_self_eq_true]
        · have htopK : base + (FullSRegex.alt l r t).size - 1 = topK := by
            simp only [FullSRegex.size_alt, topK]; omega
          rw [htopK]
          simp only [tr, List.mem_append, List.mem_singleton]
          exact Or.inr trivial
      | right =>
        have hsub2 : ∀ j (hj : j < t.size), (rpnSubexprs s)[base + r.size + j]? =
            some ((rpnSubexprs t)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
          intro j hj
          rw [Nat.add_assoc, hsub (r.size + j) (by simp; omega)]
          congr 1; simp only [rpnSubexprs_alt]
          rw [List.getElem_append_left (by simp [length_rpnSubexprs]; omega),
            List.getElem_append_right (by rw [length_rpnSubexprs]; omega)]
          simp [length_rpnSubexprs]
        have hnd2 : ∀ j (hj : j < t.size), nodes[base + r.size + j]? =
            some ((rpnNodesExpected (base + r.size) t)[j]'(by
              rw [length_rpnNodesExpected]; exact hj)) := by
          intro j hj
          rw [Nat.add_assoc, hnd (r.size + j) (by simp; omega)]
          congr 1; simp only [rpnNodesExpected_alt]
          rw [List.getElem_append_left (by simp [length_rpnNodesExpected]; omega),
            List.getElem_append_right (by rw [length_rpnNodesExpected]; omega)]
          simp [length_rpnNodesExpected]
        obtain ⟨tr₂, hb₂, hsem₂, hchk₂, hmem₂⟩ := iht (base + r.size) hsub2 hnd2
          (fun l' hl' => hlab l' (by simp [hl']))
          (by simp at hbound; omega) i u hev
        let tr := tr₂ ++ [((topK, i.val), u)]
        have hsem_top : SemValid s P ((topK, i.val), u) := by
          refine ⟨htop_lt, i.isLt, ?_⟩
          have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := topK)
            (by rw [length_rpnSubexprs]; exact htop_lt)
          rw [htop_sub] at h1
          rw [← Option.some.inj h1, PartialConcretization.evalFull_alt, haltP, hev]
        refine ⟨tr, ?_, ?_, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with h2 | htop
          · exact hb₂ st h2
          · rw [List.mem_singleton] at htop; subst htop; exact ⟨htop_lt, i.isLt, le_rfl⟩
        · intro st hst
          rcases List.mem_append.mp hst with h2 | htop
          · exact hsem₂ st h2
          · rw [List.mem_singleton] at htop; subst htop; exact hsem_top
        · intro acc hacc idx hidx
          have hlen_tr : tr.length = tr₂.length + 1 := by
            simp only [tr, List.length_append, List.length_singleton]
          by_cases h2 : idx < tr₂.length
          · have hget : tr[idx]'hidx = tr₂[idx]'h2 := by
              simp only [tr]; exact List.getElem_append_left h2
            have htake : tr.take idx = tr₂.take idx := by
              simp only [tr, List.take_append_of_le_length (by omega : idx ≤ tr₂.length)]
            rw [hget, htake]; exact hchk₂ acc hacc idx h2
          · have hidx_eq : idx = tr₂.length := by omega
            subst hidx_eq
            have hget : tr[tr₂.length]'hidx = ((topK, i.val), u) := by
              simp only [tr]; rw [List.getElem_append_right le_rfl]; simp
            have htake : (tr.take tr₂.length).reverse ++ acc = tr₂.reverse ++ acc := by
              simp only [tr, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
            rw [hget, htake]
            set ver := tr₂.reverse ++ acc
            have hver_sem : ∀ st ∈ ver, SemValid s P st := by
              intro st hst
              rcases List.mem_append.mp hst with h2' | ha
              · exact hsem₂ st (List.mem_reverse.mp h2')
              · exact hacc st ha
            have hf2 : findStep ver (base + r.size + t.size - 1) i.val = some u :=
              hfind_sem hver_sem (by simp [ver, hmem₂])
            simp only [checkOneStep_eq, hlenNodes, decide_eq_true htop_lt, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, htop_nd, hne0, hne1, hne2, hne3, hne4, hne5,
              hev2, hdiv, hfa, Option.elim_some, hf2, beq_self_eq_true]
        · have htopK : base + (FullSRegex.alt l r t).size - 1 = topK := by
            simp only [FullSRegex.size_alt, topK]; omega
          rw [htopK]
          simp only [tr, List.mem_append, List.mem_singleton]
          exact Or.inr trivial
  | star l r ihr =>
    intro base hsub hnd hlab hbound i u hev
    rw [PartialConcretization.evalFull_star] at hev
    have hl_mem : l ∈ s.labelsList := hlab l (by simp)
    have hrpos : 1 ≤ r.size := FullSRegex.size_pos r
    have hsub1 : ∀ j (hj : j < r.size), (rpnSubexprs s)[base + j]? =
        some ((rpnSubexprs r)[j]'(by rw [length_rpnSubexprs]; exact hj)) := by
      intro j hj
      rw [hsub j (by simp; omega)]
      congr 1; simp only [rpnSubexprs_star]
      exact List.getElem_append_left (by rw [length_rpnSubexprs]; exact hj)
    have hnd1 : ∀ j (hj : j < r.size), nodes[base + j]? =
        some ((rpnNodesExpected base r)[j]'(by rw [length_rpnNodesExpected]; exact hj)) := by
      intro j hj
      rw [hnd j (by simp; omega)]
      congr 1; simp only [rpnNodesExpected_star]
      exact List.getElem_append_left (by rw [length_rpnNodesExpected]; exact hj)
    cases hstP : P.star l i with
    | none => simp [hstP] at hev
    | some js =>
      rw [hstP] at hev
      cases hmap : js.mapM (P.evalFull r) with
      | none => simp [hmap] at hev
      | some us =>
        simp only [hmap, Option.map_some, Option.some.injEq] at hev
        subst hev
        have hchildren : ∀ (ks : List (Fin P.size)) (vs : List (List Bool)),
            ks.mapM (P.evalFull r) = some vs →
            ∃ trc : List StepEntry,
              (∀ st ∈ trc, st.1.1 < s.size ∧ st.1.2 < P.size ∧ st.2.length ≤ vs.flatten.length) ∧
              (∀ st ∈ trc, SemValid s P st) ∧
              (∀ (acc : List StepEntry), (∀ st ∈ acc, SemValid s P st) →
                ∀ idx (hidx : idx < trc.length),
                  checkOneStep nodes alts stars pars ((trc.take idx).reverse ++ acc)
                    (trc[idx]'hidx) = true) ∧
              (∀ (acc : List StepEntry), (∀ st ∈ acc, SemValid s P st) →
                (∀ k ∈ ks, (findStep (trc.reverse ++ acc) (base + r.size - 1) k.val).isSome) ∧
                starConcatWords (trc.reverse ++ acc) (base + r.size - 1) (ks.map Fin.val) =
                  vs.flatten) := by
          intro ks
          induction ks with
          | nil =>
            intro vs hvs
            have hnil : vs = [] := Option.some.inj (by simpa using hvs.symm)
            subst hnil
            exact ⟨[], fun _ h => (by cases h), fun _ h => (by cases h),
              fun _ _ _ h => (by simp at h), fun _ _ => ⟨fun _ h => (by cases h), rfl⟩⟩
          | cons k ks' ihks =>
            intro vs hvs
            rw [List.mapM_cons] at hvs
            cases hk : P.evalFull r k with
            | none => simp [hk] at hvs
            | some v₀ =>
              cases hrest : ks'.mapM (P.evalFull r) with
              | none => simp [hk, hrest] at hvs
              | some vs' =>
                have hvs_eq : v₀ :: vs' = vs := by
                  simpa [hk, hrest] using hvs
                subst hvs_eq
                obtain ⟨tr₁, hb₁, hsem₁, hchk₁, hmem₁⟩ := ihr base hsub1 hnd1
                  (fun l' hl' => hlab l' (by simp [hl']))
                  (by simp at hbound; omega) k v₀ hk
                obtain ⟨tr₂, hb₂, hsem₂, hchk₂, hres₂⟩ := ihks vs' hrest
                refine ⟨tr₁ ++ tr₂, ?_, ?_, ?_, ?_⟩
                · intro st hst
                  rcases List.mem_append.mp hst with h1 | h2
                  · obtain ⟨a, b, c⟩ := hb₁ st h1; exact ⟨a, b, c.trans (by simp)⟩
                  · obtain ⟨a, b, c⟩ := hb₂ st h2; exact ⟨a, b, c.trans (by simp)⟩
                · intro st hst
                  rcases List.mem_append.mp hst with h1 | h2
                  · exact hsem₁ st h1
                  · exact hsem₂ st h2
                · intro acc hacc idx hidx
                  by_cases h1 : idx < tr₁.length
                  · have hget : (tr₁ ++ tr₂)[idx]'hidx = tr₁[idx]'h1 :=
                      List.getElem_append_left h1
                    have htake : (tr₁ ++ tr₂).take idx = tr₁.take idx :=
                      List.take_append_of_le_length (by omega)
                    rw [hget, htake]; exact hchk₁ acc hacc idx h1
                  · have h2 : idx - tr₁.length < tr₂.length := by simp at hidx; omega
                    have hget : (tr₁ ++ tr₂)[idx]'hidx = tr₂[idx - tr₁.length]'h2 :=
                      List.getElem_append_right (by omega)
                    have htake : ((tr₁ ++ tr₂).take idx).reverse ++ acc =
                        (tr₂.take (idx - tr₁.length)).reverse ++ (tr₁.reverse ++ acc) := by
                      rw [List.take_append, List.take_of_length_le (by omega),
                        List.reverse_append, List.append_assoc]
                    rw [hget, htake]
                    refine hchk₂ (tr₁.reverse ++ acc) (fun st hst => ?_) (idx - tr₁.length) h2
                    rcases List.mem_append.mp hst with hm | ha
                    · exact hsem₁ st (List.mem_reverse.mp hm)
                    · exact hacc st ha
                · intro acc hacc
                  rw [List.reverse_append, List.append_assoc]
                  have hacc' : ∀ st ∈ tr₁.reverse ++ acc, SemValid s P st := by
                    intro st hst
                    rcases List.mem_append.mp hst with hm | ha
                    · exact hsem₁ st (List.mem_reverse.mp hm)
                    · exact hacc st ha
                  have hver_all : ∀ st ∈ tr₂.reverse ++ (tr₁.reverse ++ acc), SemValid s P st := by
                    intro st hst
                    rcases List.mem_append.mp hst with hm | ha
                    · exact hsem₂ st (List.mem_reverse.mp hm)
                    · exact hacc' st ha
                  obtain ⟨hall₂, hcat₂⟩ := hres₂ (tr₁.reverse ++ acc) hacc'
                  have hf₀ : findStep (tr₂.reverse ++ (tr₁.reverse ++ acc))
                      (base + r.size - 1) k.val = some v₀ :=
                    hfind_sem hver_all (by simp [hmem₁])
                  refine ⟨fun k' hk' => ?_, ?_⟩
                  · rcases List.mem_cons.mp hk' with rfl | hk''
                    · simp [hf₀]
                    · exact hall₂ k' hk''
                  · have hfold_app : ∀ (ls' : List ℕ) (buf : List Bool),
                        ls'.foldl (fun b x => b ++
                          (findStep (tr₂.reverse ++ (tr₁.reverse ++ acc))
                            (base + r.size - 1) x).getD []) buf =
                        buf ++ starConcatWords (tr₂.reverse ++ (tr₁.reverse ++ acc))
                          (base + r.size - 1) ls' := by
                      intro ls'
                      induction ls' with
                      | nil => intro buf; simp [starConcatWords_eq_foldl]
                      | cons x ls'' ihls =>
                        intro buf
                        simp only [starConcatWords_eq_foldl, List.foldl_cons, List.nil_append]
                        rw [ihls, ihls, List.append_assoc]
                    simp only [List.map_cons, starConcatWords_eq_foldl, List.foldl_cons, hf₀,
                      Option.getD_some, List.nil_append, List.flatten_cons]
                    rw [hfold_app, hcat₂]
        obtain ⟨trc, hbc, hsemc, hchkc, hresc⟩ := hchildren js us hmap
        let topK := base + r.size
        have htop_lt : topK < s.size := by simp at hbound; omega
        have htop_sub : (rpnSubexprs s)[topK]? = some (.star l r) := by
          have h1 := hsub r.size (by simp)
          have h2 := rpnSubexprs_last (.star l r)
          simp only [FullSRegex.size_star, Nat.add_sub_cancel] at h2
          rw [List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; simp)] at h2
          rw [← Option.some.inj h2]; exact h1
        have htop_nd : nodes.getD topK (0, (0, 0)) = (2 * l + 7, (base + r.size - 1, 0)) := by
          have h1 := hnd r.size (by simp)
          have h2 := rpnNodesExpected_last_star base l r
          rw [List.getElem?_eq_getElem
            (by rw [length_rpnNodesExpected]; simp)] at h2
          rw [List.getD_eq_getElem?_getD, h1, Option.some.inj h2]; rfl
        have hne0 : (2 * l + 7 == 0) = false := beq_false_of_ne (by omega)
        have hne1 : (2 * l + 7 == 1) = false := beq_false_of_ne (by omega)
        have hne2 : (2 * l + 7 == 2) = false := beq_false_of_ne (by omega)
        have hne3 : (2 * l + 7 == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (2 * l + 7 == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (2 * l + 7 == 5) = false := beq_false_of_ne (by omega)
        have hodd : ((2 * l + 7) % 2 == 0) = false := beq_false_of_ne (by omega)
        have hdiv : (2 * l + 7 - 7) / 2 = l := by omega
        have hfs := hfindStar_eq hl_mem i js hstP
        let tr := trc ++ [((topK, i.val), us.flatten)]
        have hsem_top : SemValid s P ((topK, i.val), us.flatten) := by
          refine ⟨htop_lt, i.isLt, ?_⟩
          have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := topK)
            (by rw [length_rpnSubexprs]; exact htop_lt)
          rw [htop_sub] at h1
          rw [← Option.some.inj h1, PartialConcretization.evalFull_star, hstP]
          simp only [hmap, Option.map_some]
        refine ⟨tr, ?_, ?_, ?_, ?_⟩
        · intro st hst
          rcases List.mem_append.mp hst with hc | htop
          · exact hbc st hc
          · rw [List.mem_singleton] at htop; subst htop; exact ⟨htop_lt, i.isLt, le_rfl⟩
        · intro st hst
          rcases List.mem_append.mp hst with hc | htop
          · exact hsemc st hc
          · rw [List.mem_singleton] at htop; subst htop; exact hsem_top
        · intro acc hacc idx hidx
          have hlen_tr : tr.length = trc.length + 1 := by
            simp only [tr, List.length_append, List.length_singleton]
          by_cases h1 : idx < trc.length
          · have hget : tr[idx]'hidx = trc[idx]'h1 := by
              simp only [tr]; exact List.getElem_append_left h1
            have htake : tr.take idx = trc.take idx := by
              simp only [tr, List.take_append_of_le_length (by omega : idx ≤ trc.length)]
            rw [hget, htake]; exact hchkc acc hacc idx h1
          · have hidx_eq : idx = trc.length := by omega
            subst hidx_eq
            have hget : tr[trc.length]'hidx = ((topK, i.val), us.flatten) := by
              simp only [tr]; rw [List.getElem_append_right le_rfl]; simp
            have htake : (tr.take trc.length).reverse ++ acc = trc.reverse ++ acc := by
              simp only [tr, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
            rw [hget, htake]
            obtain ⟨hall, hcat⟩ := hresc acc hacc
            have hall_map : (js.map Fin.val).all
                (fun j => (findStep (trc.reverse ++ acc) (base + r.size - 1) j).isSome) = true := by
              rw [List.all_eq_true]
              intro j hj
              rw [List.mem_map] at hj
              rcases hj with ⟨jFin, hjFin, rfl⟩
              exact hall jFin hjFin
            simp only [checkOneStep_eq, hlenNodes, decide_eq_true htop_lt, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, htop_nd, hne0, hne1, hne2, hne3, hne4, hne5,
              hodd, hdiv, hfs, Option.elim_some, hall_map, hcat, beq_self_eq_true, Bool.and_self]
        · have htopK : base + (FullSRegex.star l r).size - 1 = topK := by
            simp only [FullSRegex.size_star, topK]; omega
          rw [htopK]
          simp only [tr, List.mem_append, List.mem_singleton]
          exact Or.inr trivial

private theorem cert_enc_length_bound {N initVal : ℕ} (hN2 : 2 ≤ N)
    {alts : List AltEntry} {stars : List StarEntry}
    {pars : List ParEntry} {steps : List StepEntry}
    (hinit : (encNat initVal).length ≤ 2 * N ^ 2)
    (halts_len : alts.length ≤ 2 * N ^ 3)
    (halts_el : ∀ e ∈ alts, (encNat e.1.1).length ≤ N ∧ (encNat e.1.2).length ≤ 2 * N ^ 2)
    (hstars_len : stars.length ≤ 4 * N ^ 3)
    (hstars_el : ∀ e ∈ stars,
      (encNat e.1.1).length ≤ N + 1 ∧ (encNat e.1.2).length ≤ 2 * N ^ 2 ∧
      e.2.length ≤ 2 * N ^ 2 ∧ ∀ j ∈ e.2, (encNat j).length ≤ 2 * N ^ 2)
    (hpars_len : pars.length ≤ 2 * N ^ 2)
    (hpars_el : ∀ pe ∈ pars, (encNat pe.1).length ≤ 2 * N ^ 2 ∧ (encNat pe.2).length ≤ 2 * N ^ 2)
    (hsteps_len : steps.length ≤ 2 * N ^ 3)
    (hsteps_el : ∀ st ∈ steps,
      st.1.1 < N ∧ (encNat st.1.2).length ≤ 2 * N ^ 2 ∧ st.2.length ≤ N) :
    (encFullCert (initVal, alts, stars, pars, steps)).length ≤ 1000 * N ^ 8 := by
  have hN1_2 : N ≤ N ^ 2 := by nlinarith
  have h4_N2 : 4 ≤ N ^ 2 := by nlinarith
  have hN2_3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN3_5 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN3_7 : N ^ 3 ≤ N ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN2_8 : N ^ 2 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN4_8 : N ^ 4 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN5_8 : N ^ 5 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN7_8 : N ^ 7 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have halts_enc : (encList encAltEntry alts).length ≤ 40 * N ^ 5 := by
    have h1 := length_encList_le encAltEntry alts (b := 9 * N ^ 2) fun e he => by
      obtain ⟨h1, h2⟩ := halts_el e he
      simp only [length_encPair, encBool_apply, List.length_singleton]
      omega
    have h2 := h1.trans (Nat.mul_le_mul_right _ halts_len)
    have h3 : 2 * N ^ 3 * (2 * (9 * N ^ 2) + 1) = 36 * N ^ 5 + 2 * N ^ 3 := by ring
    omega
  have hstars_enc : (encList encStarEntry stars).length ≤ 300 * N ^ 7 := by
    have h1 := length_encList_le encStarEntry stars (b := 20 * N ^ 4) fun e he => by
      obtain ⟨hl1, hi1, hjlen, hjmem⟩ := hstars_el e he
      have hlist_js : (encList encNat e.2).length ≤ 2 * N ^ 2 * (2 * (2 * N ^ 2) + 1) :=
        (length_encList_le encNat e.2 (b := 2 * N ^ 2) hjmem).trans
          (Nat.mul_le_mul_right _ hjlen)
      have hmul4 : 2 * N ^ 2 * (2 * (2 * N ^ 2) + 1) = 8 * N ^ 4 + 2 * N ^ 2 := by ring
      simp only [length_encPair]
      omega
    have h2 := h1.trans (Nat.mul_le_mul_right _ hstars_len)
    have h3 : 4 * N ^ 3 * (2 * (20 * N ^ 4) + 1) = 160 * N ^ 7 + 4 * N ^ 3 := by ring
    omega
  have hpars_enc : (encList encParEntry pars).length ≤ 40 * N ^ 4 := by
    have h1 := length_encList_le encParEntry pars (b := 8 * N ^ 2) fun pe hpe => by
      obtain ⟨h1, h2⟩ := hpars_el pe hpe
      simp only [length_encPair]
      omega
    have h2 := h1.trans (Nat.mul_le_mul_right _ hpars_len)
    have h3 : 2 * N ^ 2 * (2 * (8 * N ^ 2) + 1) = 32 * N ^ 4 + 2 * N ^ 2 := by ring
    omega
  have hsteps_enc : (encList encStepEntry steps).length ≤ 60 * N ^ 5 := by
    have h1 := length_encList_le encStepEntry steps (b := 10 * N ^ 2) fun st hst => by
      obtain ⟨hk, hi1, hu⟩ := hsteps_el st hst
      simp only [length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply]
      omega
    have h2 := h1.trans (Nat.mul_le_mul_right _ hsteps_len)
    have h3 : 2 * N ^ 3 * (2 * (10 * N ^ 2) + 1) = 40 * N ^ 5 + 2 * N ^ 3 := by ring
    omega
  simp only [length_encPair]
  omega

private theorem checkFullCert_complete (p : FullSRegex Bool ℕ × List Bool)
    (hp : p ∈ fullWordProblem) :
    ∃ cert : FullCert,
      checkFullCert (p, cert) = true ∧
      (encFullCert cert).length ≤
        (1000 * ((encFullWordInstance p).length + 2) ^ 8) := by
  rcases p with ⟨s, w⟩
  change w ∈ s.lang at hp
  rw [FullSRegex.mem_lang_iff] at hp
  rcases hp with ⟨I, C, hfull, hinj, hC⟩
  obtain ⟨P, _, hinjP, hevalP, hPsize, hnodupP⟩ :=
    exists_partialConcretization_full_sharp_nodup s C hfull hinj hC
  have hPsize_lin : P.size ≤ 1 + s.size + s.size * w.length := by
    have h1 := s.upDepth_lt_size
    have h2 := s.starCount_le_size
    have h3 : s.starCount * w.length ≤ s.size * w.length := Nat.mul_le_mul_right _ h2
    omega
  let ls : List ℕ := s.labelsList.dedup
  let lFresh : ℕ := 1 + s.labelsList.foldr max 0
  have hlFresh_not_mem : lFresh ∉ s.labelsList := by
    intro hmem
    suffices ∀ xs : List ℕ, lFresh ∈ xs → lFresh ≤ xs.foldr max 0 by
      have := this s.labelsList hmem; omega
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hxs with rfl | hmem'
      · exact le_max_left _ _
      · exact (ih hmem').trans (le_max_right _ _)
  let alts : List AltEntry :=
    ls.flatMap fun l =>
      (List.finRange P.size).filterMap fun i =>
        (P.alt l i).map fun ch => ((l, i.val), match ch with | .left => false | .right => true)
  let childrenOf (p : Fin P.size) : List ℕ :=
    ((List.finRange P.size).filter fun j => decide (P.parent? j = some p)).map Fin.val
  let starsMain : List StarEntry :=
    ls.flatMap fun l =>
      (List.finRange P.size).filterMap fun i =>
        (P.star l i).map fun js => ((l, i.val), js.map Fin.val)
  let starsParent : List StarEntry :=
    (List.finRange P.size).map fun p => ((lFresh, p.val), childrenOf p)
  let stars : List StarEntry := starsMain ++ starsParent
  let pars : List ParEntry :=
    (List.finRange P.size).filterMap fun j => (P.parent? j).map fun p => (j.val, p.val)
  have halts_nodup : (alts.map Prod.fst).Nodup := by
    have h1 : ∀ l ∈ ls, (((List.finRange P.size).filterMap fun i =>
        (P.alt l i).map fun ch => ((l, i.val), match ch with | .left => false | .right => true)).map
        Prod.fst).Nodup := by
      intro l _
      refine List.Nodup.map_on ?_ ?_
      · intro a ha b hb hab
        rw [List.mem_filterMap] at ha hb
        rcases ha with ⟨ia, _, hia⟩
        rcases hb with ⟨ib, _, hib⟩
        cases hpa : P.alt l ia <;>
          simp only [hpa, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hia
        cases hpb : P.alt l ib <;>
          simp only [hpb, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hib
        subst hia; subst hib
        have hia_eq : ia = ib := Fin.ext (congrArg Prod.snd hab)
        subst hia_eq
        rw [hpa] at hpb; cases hpb; rfl
      · refine List.Nodup.filterMap (fun a b c ha hb => ?_) (List.nodup_finRange P.size)
        cases hpa : P.alt l a with
        | none => simp [hpa] at ha
        | some _ =>
          cases hpb : P.alt l b with
          | none => simp [hpb] at hb
          | some _ =>
            simp only [hpa, Option.map_some] at ha
            simp only [hpb, Option.map_some] at hb
            exact Fin.ext (congrArg (fun x => x.1.2) (Option.some.inj (ha.trans hb.symm)))
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun l hl => h1 l hl, (List.nodup_dedup s.labelsList).pairwise_of_forall_ne ?_⟩
    intro l₁ _ l₂ _ hne k hk₁ hk₂
    rw [List.mem_map] at hk₁ hk₂
    rcases hk₁ with ⟨e₁, he₁, rfl⟩
    rcases hk₂ with ⟨e₂, he₂, heq⟩
    rw [List.mem_filterMap] at he₁ he₂
    rcases he₁ with ⟨i₁, _, hi₁⟩
    rcases he₂ with ⟨i₂, _, hi₂⟩
    cases h1' : P.alt l₁ i₁ <;>
      simp only [h1', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi₁
    cases h2' : P.alt l₂ i₂ <;>
      simp only [h2', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi₂
    subst hi₁; subst hi₂
    exact hne (congrArg Prod.fst heq).symm
  have hstars_nodup : (stars.map Prod.fst).Nodup := by
    have hmain : (starsMain.map Prod.fst).Nodup := by
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun l _ => ?_, (List.nodup_dedup s.labelsList).pairwise_of_forall_ne ?_⟩
      · refine List.Nodup.map_on ?_ ?_
        · intro a ha b hb hab
          rw [List.mem_filterMap] at ha hb
          rcases ha with ⟨ia, _, hia⟩
          rcases hb with ⟨ib, _, hib⟩
          cases hpa : P.star l ia <;>
            simp only [hpa, Option.map_none, Option.map_some, Option.some.injEq,
              reduceCtorEq] at hia
          cases hpb : P.star l ib <;>
            simp only [hpb, Option.map_none, Option.map_some, Option.some.injEq,
              reduceCtorEq] at hib
          subst hia; subst hib
          have hia_eq : ia = ib := Fin.ext (congrArg Prod.snd hab)
          subst hia_eq
          rw [hpa] at hpb; cases hpb; rfl
        · refine List.Nodup.filterMap (fun a b c ha hb => ?_) (List.nodup_finRange P.size)
          cases hpa : P.star l a with
          | none => simp [hpa] at ha
          | some _ =>
            cases hpb : P.star l b with
            | none => simp [hpb] at hb
            | some _ =>
              simp only [hpa, Option.map_some] at ha
              simp only [hpb, Option.map_some] at hb
              exact Fin.ext (congrArg (fun x => x.1.2) (Option.some.inj (ha.trans hb.symm)))
      · intro l₁ _ l₂ _ hne k hk₁ hk₂
        rw [List.mem_map] at hk₁ hk₂
        rcases hk₁ with ⟨e₁, he₁, rfl⟩
        rcases hk₂ with ⟨e₂, he₂, heq⟩
        rw [List.mem_filterMap] at he₁ he₂
        rcases he₁ with ⟨i₁, _, hi₁⟩
        rcases he₂ with ⟨i₂, _, hi₂⟩
        cases h1' : P.star l₁ i₁ <;>
          simp only [h1', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi₁
        cases h2' : P.star l₂ i₂ <;>
          simp only [h2', Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi₂
        subst hi₁; subst hi₂
        exact hne (congrArg Prod.fst heq).symm
    have hpar_nd : (starsParent.map Prod.fst).Nodup := by
      simp only [starsParent, List.map_map, Function.comp_def]
      exact (List.nodup_finRange P.size).map fun a b h => Fin.ext (congrArg Prod.snd h)
    rw [List.map_append, List.nodup_append]
    refine ⟨hmain, hpar_nd, fun a ha b hb heq => ?_⟩
    subst heq
    rw [List.mem_map] at ha hb
    rcases ha with ⟨ea, hea, rfl⟩
    rcases hb with ⟨eb, heb, hEq⟩
    rw [List.mem_flatMap] at hea
    rcases hea with ⟨l, hl, hea'⟩
    rw [List.mem_filterMap] at hea'
    rcases hea' with ⟨i, _, hi⟩
    cases hpi : P.star l i <;>
      simp only [hpi, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi
    subst hi
    rw [List.mem_map] at heb
    rcases heb with ⟨p, _, rfl⟩
    have hl_eq : lFresh = l := congrArg Prod.fst hEq
    rw [hl_eq] at hlFresh_not_mem
    exact hlFresh_not_mem (List.mem_dedup.mp hl)
  have hpars_nodup : (pars.map Prod.fst).Nodup := by
    refine List.Nodup.map_on ?_ ?_
    · intro a ha b hb hab
      rw [List.mem_filterMap] at ha hb
      rcases ha with ⟨ja, _, hja⟩
      rcases hb with ⟨jb, _, hjb⟩
      cases hpa : P.parent? ja <;>
        simp only [hpa, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hja
      cases hpb : P.parent? jb <;>
        simp only [hpb, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hjb
      subst hja; subst hjb
      have hjeq : ja = jb := Fin.ext hab
      subst hjeq; rw [hpa] at hpb; cases hpb; rfl
    · refine List.Nodup.filterMap (fun a b c ha hb => ?_) (List.nodup_finRange P.size)
      cases hpa : P.parent? a with
      | none => simp [hpa] at ha
      | some _ =>
        cases hpb : P.parent? b with
        | none => simp [hpb] at hb
        | some _ =>
          simp only [hpa, Option.map_some] at ha
          simp only [hpb, Option.map_some] at hb
          exact Fin.ext (congrArg Prod.fst (Option.some.inj (ha.trans hb.symm)))
  have hfind_nodup : ∀ {α β : Type} [DecidableEq α] {xs : List (α × β)},
      (xs.map Prod.fst).Nodup → ∀ {a : α} {b : β}, (a, b) ∈ xs →
      xs.find? (fun e => e.1 == a) = some (a, b) := by
    intro α β _ xs hnd a b hab
    induction xs with
    | nil => cases hab
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hab with rfl | hmem
      · simp
      · have hne : x.1 ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(a, b), hmem, rfl⟩)
        simp [beq_false_of_ne hne, ih hnd.2 hmem]
  have hfindAlt_eq : ∀ {l : ℕ} (hl : l ∈ s.labelsList) (i : Fin P.size) (ch : Choice),
      P.alt l i = some ch →
      findAlt alts l i.val = some (match ch with | .left => false | .right => true) := by
    intro l hl i ch hch
    have hmem : ((l, i.val), match ch with | .left => false | .right => true) ∈ alts := by
      rw [List.mem_flatMap]
      refine ⟨l, List.mem_dedup.mpr hl, ?_⟩
      rw [List.mem_filterMap]
      exact ⟨i, List.mem_finRange _, by cases ch <;> simp [hch]⟩
    have hfd := hfind_nodup halts_nodup hmem
    have hpred : (fun e : AltEntry => e.1.1 == l && e.1.2 == i.val) =
        (fun e : AltEntry => e.1 == (l, i.val)) := by
      funext e; rcases e with ⟨⟨a, b⟩, _⟩; rfl
    simp only [findAlt_eq_find]
    rw [hpred, hfd]
    cases ch <;> rfl
  have hfindStar_eq : ∀ {l : ℕ} (hl : l ∈ s.labelsList) (i : Fin P.size) (js : List (Fin P.size)),
      P.star l i = some js → findStar stars l i.val = some (js.map Fin.val) := by
    intro l hl i js hjs
    have hmem : ((l, i.val), js.map Fin.val) ∈ stars := by
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨l, List.mem_dedup.mpr hl, ?_⟩
      rw [List.mem_filterMap]
      exact ⟨i, List.mem_finRange _, by simp [hjs]⟩
    have hfd := hfind_nodup hstars_nodup hmem
    have hpred : (fun e : StarEntry => e.1.1 == l && e.1.2 == i.val) =
        (fun e : StarEntry => e.1 == (l, i.val)) := by
      funext e; rcases e with ⟨⟨a, b⟩, _⟩; rfl
    simp [findStar_eq_find, hpred, hfd]
  have hfindStar_fresh : ∀ (p : Fin P.size),
      findStar stars lFresh p.val = some (childrenOf p) := by
    intro p
    have hmem : ((lFresh, p.val), childrenOf p) ∈ stars :=
      List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_finRange _, rfl⟩)
    have hfd := hfind_nodup hstars_nodup hmem
    have hpred : (fun e : StarEntry => e.1.1 == lFresh && e.1.2 == p.val) =
        (fun e : StarEntry => e.1 == (lFresh, p.val)) := by
      funext e; rcases e with ⟨⟨a, b⟩, _⟩; rfl
    simp [findStar_eq_find, hpred, hfd]
  have hfindParent_eq : ∀ (j p : Fin P.size), P.parent? j = some p →
      findParent pars j.val = some p.val := by
    intro j p hp'
    have hmem : (j.val, p.val) ∈ pars := by
      rw [List.mem_filterMap]
      exact ⟨j, List.mem_finRange _, by simp [hp']⟩
    have hfd := hfind_nodup hpars_nodup hmem
    simp [findParent_eq_find, hfd]
  have hparConsistent : checkParentConsistency stars pars = true := by
    simp only [checkParentConsistency_eq]
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro e he j hj
      rcases List.mem_append.mp he with hm | hp'
      · rw [List.mem_flatMap] at hm
        rcases hm with ⟨l, _, hm'⟩
        rw [List.mem_filterMap] at hm'
        rcases hm' with ⟨i, _, hi⟩
        cases hst : P.star l i with
        | none => simp [hst] at hi
        | some js =>
          simp only [hst, Option.map_some, Option.some.injEq] at hi
          subst hi
          rw [List.mem_map] at hj
          rcases hj with ⟨jFin, hjFin, rfl⟩
          have hE : P.Edge i jFin :=
            (PartialConcretization.edge_iff P i jFin).mpr ⟨l, js, hst, hjFin⟩
          have hpar := P.parent?_eq_some_of_edge hinjP hE
          simp [hfindParent_eq jFin i hpar]
      · rw [List.mem_map] at hp'
        rcases hp' with ⟨p, _, rfl⟩
        simp only [childrenOf, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
        rcases hj with ⟨jFin, ⟨_, hpar⟩, rfl⟩
        simp [hfindParent_eq jFin p hpar]
    · intro pe hpe
      rw [List.mem_filterMap] at hpe
      rcases hpe with ⟨jFin, _, hj⟩
      cases hpar : P.parent? jFin with
      | none => simp [hpar] at hj
      | some pFin =>
        simp only [hpar, Option.map_some, Option.some.injEq] at hj
        subst hj
        rw [List.any_eq_true]
        refine ⟨((lFresh, pFin.val), childrenOf pFin),
          List.mem_append_right _ (List.mem_map.mpr ⟨pFin, List.mem_finRange _, rfl⟩), ?_⟩
        simp only [beq_self_eq_true, Bool.true_and, hfindStar_fresh pFin, Option.elim_some,
          Bool.and_true, List.any_eq_true, beq_iff_eq]
        refine ⟨jFin.val, ?_, rfl⟩
        simp only [childrenOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨jFin, ⟨List.mem_finRange _, hpar⟩, rfl⟩
  -- Build a raw evaluation trace by structural recursion on `t`.
  obtain ⟨hlenNodes, _⟩ := buildRPNNodes_spec s
  set nodes := buildRPNNodes (fullToRPN s)
  have hnodes_eq : nodes = rpnNodesExpected 0 s := buildRPNNodes_eq_expected s
  obtain ⟨tr, htr_bnd, htr_sem, htr_chk, htr_root⟩ := build_eval_trace s P nodes hlenNodes
    alts stars pars hfindAlt_eq hfindStar_eq hfindParent_eq s 0
    (fun j hj => by
      rw [Nat.zero_add]; exact List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; exact hj))
    (fun j hj => by
      rw [Nat.zero_add, hnodes_eq]
      exact List.getElem?_eq_getElem (by rw [length_rpnNodesExpected]; exact hj))
    (fun _ h => h) (by omega) P.init w hevalP
  let steps : List StepEntry := dedupSteps tr
  let cert : FullCert := (P.init.val, alts, stars, pars, steps)
  refine ⟨cert, ?_, ?_⟩
  · have hfold_ok : steps.foldl
        (fun acc st =>
          if acc.1 && checkOneStep nodes alts stars pars acc.2 st then (true, st :: acc.2)
          else (false, acc.2))
        (true, []) = (true, steps.reverse) := by
      have hfn : ∀ e₁ e₂, (e₁ ∈ tr ∨ e₁ ∈ ([] : List StepEntry) ∨ e₁ ∈ ([] : List StepEntry)) →
          (e₂ ∈ tr ∨ e₂ ∈ ([] : List StepEntry) ∨ e₂ ∈ ([] : List StepEntry)) →
          e₁.1 = e₂.1 → e₁.2 = e₂.2 := by
        intro e₁ e₂ h₁ h₂ heq
        have h₁' : e₁ ∈ tr := by simpa using h₁
        have h₂' : e₂ ∈ tr := by simpa using h₂
        obtain ⟨hk1, hi1, he1⟩ := htr_sem e₁ h₁'
        obtain ⟨hk2, hi2, he2⟩ := htr_sem e₂ h₂'
        have hsub_eq : ((rpnSubexprs s)[e₁.1.1]'(by rw [length_rpnSubexprs]; exact hk1)) =
            ((rpnSubexprs s)[e₂.1.1]'(by rw [length_rpnSubexprs]; exact hk2)) := by
          congr 1; exact congrArg Prod.fst heq
        have hfin_eq : (⟨e₁.1.2, hi1⟩ : Fin P.size) = ⟨e₂.1.2, hi2⟩ :=
          Fin.ext (congrArg Prod.snd heq)
        rw [hsub_eq, hfin_eq] at he1
        exact Option.some.inj (he1.symm.trans he2)
      simpa [steps, dedupSteps_eq_aux] using
        (dedupStepsAux_foldl (nodes := nodes) (alts := alts) (stars := stars) (pars := pars)
          (seen := []) (xs := tr) (rawAcc := []) (ver := []) hfn
          (fun _ h => by cases h) (fun _ h => by cases h)
          (fun idx hidx => by simpa using htr_chk [] (fun _ h => by cases h) idx hidx))
    have hroot_steps : ∃ u, ((s.size - 1, P.init.val), u) ∈ steps := by
      have := dedupStepsAux_keys_mem (seen := []) htr_root
      simpa [steps, dedupSteps_eq_aux] using this
    rcases hroot_steps with ⟨u₀, hu₀⟩
    have hsteps_sem : ∀ st ∈ steps.reverse, SemValid s P st := fun st hst =>
      htr_sem st (mem_of_mem_dedupStepsAux (List.mem_reverse.mp hst))
    have hu₀_eq : u₀ = w := by
      obtain ⟨hk1, hi1, he1⟩ := htr_sem _ (mem_of_mem_dedupStepsAux hu₀)
      obtain ⟨hk2, hi2, he2⟩ := htr_sem _ htr_root
      have hsub_eq : ((rpnSubexprs s)[s.size - 1]'(by rw [length_rpnSubexprs]; exact hk1)) =
          ((rpnSubexprs s)[0 + s.size - 1]'(by rw [length_rpnSubexprs]; exact hk2)) := by
        congr 1; omega
      have hfin_eq : (⟨P.init.val, hi1⟩ : Fin P.size) = ⟨P.init.val, hi2⟩ := rfl
      rw [hsub_eq, hfin_eq] at he1
      exact Option.some.inj (he1.symm.trans he2)
    rw [hu₀_eq] at hu₀
    have hfind_root : findStep steps.reverse (nodes.length - 1) P.init.val = some w := by
      rw [hlenNodes]
      exact findStep_of_semValid hsteps_sem (List.mem_reverse.mpr hu₀)
    have hs_pos : 0 < nodes.length := by rw [hlenNodes]; exact FullSRegex.size_pos s
    simp only [checkFullCert_eq]
    dsimp only [cert]
    rw [show buildRPNNodes (fullToRPN s) = nodes from rfl, decide_eq_true hs_pos]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hparConsistent, hfold_ok,
      hfind_root, Option.elim_some, beq_self_eq_true, Bool.and_self]
  · -- Polynomial encoding-length bound for `cert`.
    clear hfindAlt_eq hfindStar_eq hfindStar_fresh hfindParent_eq
      hparConsistent htr_chk htr_root hfind_nodup halts_nodup hstars_nodup hpars_nodup hnodes_eq
    set N : ℕ := (encFullWordInstance (s, w)).length + 2
    have hN2 : 2 ≤ N := by omega
    have hN_N2 : N ≤ N ^ 2 := by nlinarith
    have hN_def : (encPair encFullSRegex encBits (s, w)).length + 2 = N := rfl
    have hs_enc_le : (encList encNat (fullToRPN s)).length ≤ N := by
      have h2 := length_le_encPair_left encFullSRegex encBits (s, w)
      change (encList encNat (fullToRPN s)).length ≤
        (encPair encFullSRegex encBits (s, w)).length at h2
      omega
    have hs_len : s.size ≤ N := by
      have h1 : (fullToRPN s).length ≤ (encList encNat (fullToRPN s)).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) (fullToRPN s)
      rw [length_fullToRPN] at h1
      omega
    have hw_len : w.length ≤ N := by
      have h2 := length_le_encPair_right encFullSRegex encBits (s, w)
      simp only [encBits_apply] at h2
      omega
    have hPsize_N : P.size ≤ 2 * N ^ 2 := by
      have hmul : s.size * w.length ≤ N * N := Nat.mul_le_mul hs_len hw_len
      have hsq : N * N = N ^ 2 := (sq N).symm
      have hNsq : 1 + N ≤ N ^ 2 := by nlinarith
      omega
    have hlbl_len : ∀ l ∈ s.labelsList, (encNat l).length ≤ N := by
      intro l hl
      rcases mem_fullToRPN_of_mem_labelsList s l hl with hm | hm
      · have h3 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          (fullToRPN s) (2 * l + 6) hm
        have h4 := length_encNat_mono (show l ≤ 2 * l + 6 by omega)
        omega
      · have h3 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          (fullToRPN s) (2 * l + 7) hm
        have h4 := length_encNat_mono (show l ≤ 2 * l + 7 by omega)
        omega
    have hlFresh_len : (encNat lFresh).length ≤ N + 1 := by
      have hmax : s.labelsList.foldr max 0 = 0 ∨ s.labelsList.foldr max 0 ∈ s.labelsList := by
        suffices ∀ xs : List ℕ, xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs from this s.labelsList
        intro xs
        induction xs with
        | nil => exact Or.inl rfl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          rcases le_total x (xs.foldr max 0) with h | h
          · rw [max_eq_right h]
            rcases ih with h0 | hm
            · exact Or.inl h0
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          · rw [max_eq_left h]
            exact Or.inr List.mem_cons_self
      rcases hmax with h0 | hm
      · have h1 : lFresh = 1 := by simp [lFresh, h0]
        have h2 : (encNat 1).length = 1 := by decide
        rw [h1, h2]; omega
      · have h1 := length_encNat_succ_le (s.labelsList.foldr max 0)
        have h2 := hlbl_len _ hm
        have h3 : lFresh = s.labelsList.foldr max 0 + 1 := by omega
        rw [h3]; omega
    have hls_len : ls.length ≤ N := by
      have h1 : ls.length ≤ s.labelsList.length := List.Sublist.length_le (List.dedup_sublist _)
      have h2 := length_labelsList_le_size s
      omega
    have hworld_len : ∀ i : ℕ, i < P.size → (encNat i).length ≤ 2 * N ^ 2 := fun i hi =>
      (length_encNat_le_self' i).trans (by omega)
    have hinit_len : (encNat P.init.val).length ≤ 2 * N ^ 2 := hworld_len P.init.val P.init.isLt
    have halts_len : alts.length ≤ 2 * N ^ 3 := by
      have hlen : alts.length ≤ ls.length * P.size := by
        have : ∀ xs : List ℕ,
            (xs.flatMap fun l => (List.finRange P.size).filterMap fun i =>
              (P.alt l i).map fun ch =>
                ((l, i.val), match ch with | .left => false | .right => true)).length ≤
              xs.length * P.size := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have hf : ((List.finRange P.size).filterMap fun i =>
                (P.alt x i).map fun ch =>
                  ((x, i.val), match ch with | .left => false | .right => true)).length ≤ P.size :=
              (List.length_filterMap_le _ _).trans (by simp)
            omega
        exact this ls
      have h1 := Nat.mul_le_mul hls_len hPsize_N
      have h2 : N * (2 * N ^ 2) = 2 * N ^ 3 := by ring
      omega
    have halts_el : ∀ e ∈ alts,
        (encNat e.1.1).length ≤ N ∧ (encNat e.1.2).length ≤ 2 * N ^ 2 := by
      intro e he
      rw [List.mem_flatMap] at he
      rcases he with ⟨l, hl, he'⟩
      rw [List.mem_filterMap] at he'
      rcases he' with ⟨i, _, hi⟩
      cases hpa : P.alt l i <;>
        simp only [hpa, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi
      subst hi
      exact ⟨hlbl_len l (List.mem_dedup.mp hl), hworld_len i.val i.isLt⟩
    have hstars_len : stars.length ≤ 4 * N ^ 3 := by
      have hlenM : starsMain.length ≤ ls.length * P.size := by
        have : ∀ xs : List ℕ,
            (xs.flatMap fun l => (List.finRange P.size).filterMap fun i =>
              (P.star l i).map fun js => ((l, i.val), js.map Fin.val)).length ≤
              xs.length * P.size := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have hf : ((List.finRange P.size).filterMap fun i =>
                (P.star x i).map fun js => ((x, i.val), js.map Fin.val)).length ≤ P.size :=
              (List.length_filterMap_le _ _).trans (by simp)
            omega
        exact this ls
      have hlenP : starsParent.length = P.size := by simp [starsParent]
      have h1 := Nat.mul_le_mul hls_len hPsize_N
      have h2 : N * (2 * N ^ 2) = 2 * N ^ 3 := by ring
      have hN2_3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [stars, List.length_append, hlenP]; omega
    have hstars_el : ∀ e ∈ stars,
        (encNat e.1.1).length ≤ N + 1 ∧ (encNat e.1.2).length ≤ 2 * N ^ 2 ∧
        e.2.length ≤ 2 * N ^ 2 ∧ ∀ j ∈ e.2, (encNat j).length ≤ 2 * N ^ 2 := by
      intro e he
      rcases List.mem_append.mp he with hm | hp'
      · rw [List.mem_flatMap] at hm
        rcases hm with ⟨l, hl, hm'⟩
        rw [List.mem_filterMap] at hm'
        rcases hm' with ⟨i, _, hi⟩
        cases hst : P.star l i <;>
          simp only [hst, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hi
        subst hi
        rename_i js
        have hnd := hnodupP l i js hst
        have hjs_le : js.length ≤ P.size := by
          have hcard := Finset.card_le_univ js.toFinset
          rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hcard
          exact hcard
        refine ⟨(hlbl_len l (List.mem_dedup.mp hl)).trans (by omega),
          hworld_len i.val i.isLt, by simp; omega, fun j hj => ?_⟩
        rw [List.mem_map] at hj
        rcases hj with ⟨jFin, _, rfl⟩
        exact hworld_len jFin.val jFin.isLt
      · rw [List.mem_map] at hp'
        rcases hp' with ⟨p, _, rfl⟩
        refine ⟨hlFresh_len, hworld_len p.val p.isLt, ?_, fun j hj => ?_⟩
        · simp only [childrenOf, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp; omega)
        · simp only [childrenOf, List.mem_map, List.mem_filter] at hj
          rcases hj with ⟨jFin, _, rfl⟩
          exact hworld_len jFin.val jFin.isLt
    have hpars_len : pars.length ≤ 2 * N ^ 2 :=
      (List.length_filterMap_le _ _).trans (by simp; omega)
    have hpars_el : ∀ pe ∈ pars,
        (encNat pe.1).length ≤ 2 * N ^ 2 ∧ (encNat pe.2).length ≤ 2 * N ^ 2 := by
      intro pe hpe
      rw [List.mem_filterMap] at hpe
      rcases hpe with ⟨j, _, hj⟩
      cases hpa : P.parent? j <;>
        simp only [hpa, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hj
      subst hj
      rename_i pFin
      exact ⟨hworld_len j.val j.isLt, hworld_len pFin.val pFin.isLt⟩
    have hsteps_len : steps.length ≤ 2 * N ^ 3 := by
      have hnd_steps : (steps.map Prod.fst).Nodup := (dedupStepsAux_nodup_and_disjoint [] tr).1
      have hlen_steps : steps.length ≤ s.size * P.size := by
        have hsub : (steps.map Prod.fst).toFinset ⊆
            (Finset.range s.size) ×ˢ (Finset.range P.size) := by
          intro x hx
          rw [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨st, hst, rfl⟩
          obtain ⟨hk, hi, _⟩ := htr_bnd st (mem_of_mem_dedupStepsAux hst)
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hi⟩
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd_steps, List.length_map,
          Finset.card_product, Finset.card_range, Finset.card_range] at hcard
        exact hcard
      have h1 := Nat.mul_le_mul hs_len hPsize_N
      have h2 : N * (2 * N ^ 2) = 2 * N ^ 3 := by ring
      omega
    have hsteps_el : ∀ st ∈ steps,
        st.1.1 < N ∧ (encNat st.1.2).length ≤ 2 * N ^ 2 ∧ st.2.length ≤ N := by
      intro st hst
      obtain ⟨hk, hi, hu⟩ := htr_bnd st (mem_of_mem_dedupStepsAux hst)
      exact ⟨by omega, hworld_len st.1.2 hi, by omega⟩
    exact cert_enc_length_bound hN2 hinit_len halts_len halts_el hstars_len hstars_el
      hpars_len hpars_el hsteps_len hsteps_el

/-! ### Main Complexity Theorems (`lem:inNP`, `thm:recognize`) -/

/-- **Section 5, Lemma `lem:inNP` (`main.tex:748-753`, full case)**: deciding `w ∈ s.lang` for a
full sregex `s` and word `w` is in `NP`. -/
theorem fullWordProblem_mem_NP : fullWordProblem ∈ NP encFullWordInstance := by
  refine mem_NP_of_check (p := Polynomial.C 1000 * (Polynomial.X + 2) ^ 8) fullCertDecoder
    computableInPolyTime_checkFullCert checkFullCert_sound fun p hp => ?_
  obtain ⟨cert, hchk, hlen⟩ := checkFullCert_complete p hp
  exact ⟨cert, hchk, by simpa using hlen⟩

/-- **Section 5, Lemma `lem:inNP` (`main.tex:748-753`, pure case)**: deciding `w ∈ s.lang` for a
pure sregex `s` and word `w` is in `NP`. -/
theorem pureWordProblem_mem_NP : pureWordProblem ∈ NP encPureWordInstance :=
  polyTimeReducible_pureWordProblem_fullWordProblem.mem_NP fullWordProblem_mem_NP

/-- **Section 5, Theorem `thm:recognize` (`main.tex:756-761`, pure case)**: deciding `w ∈ s.lang`
for a pure sregex `s` and word `w` is `NP`-complete. -/
theorem pureWordProblem_npComplete : NPComplete encPureWordInstance pureWordProblem :=
  ⟨pureWordProblem_mem_NP, pureWordProblem_npHard⟩

/-- **Section 5, Theorem `thm:recognize` (`main.tex:756-761`, full case)**: deciding `w ∈ s.lang`
for a full sregex `s` and word `w` is `NP`-complete. -/
theorem fullWordProblem_npComplete : NPComplete encFullWordInstance fullWordProblem :=
  ⟨fullWordProblem_mem_NP, fullWordProblem_npHard⟩

end Completeness

end Papers.arxiv_2608_18007

end
