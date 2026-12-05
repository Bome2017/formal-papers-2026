module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.Molecule

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Atom Cutting, Degree Updates, Bond Partitions, and Two-Atom Witness

This module formalizes the atom-cutting operation on `Molecule α β`, proving that cutting any
subset of atoms `S` as free produces both a valid residual molecule `M.cutAtoms S` (turning
cross-bonds into fixed ends on `M \ S`) and a valid extracted submolecule `M.cutSubmolecule S`
(turning cross-bonds into free ends on `S`), along with degree-update, bond-partition,
fixed-end invariance, and non-vacuity lemmas.

## Main declarations

* `Molecule.restrictAtoms`, `Molecule.cutAtoms`, `Molecule.cutSubmolecule`: cutting operations
  preserving all `Molecule` admissibility invariants (including split particle lines).
* `Molecule.removedBonds`, `Molecule.cutAtoms_bonds`,
  `Molecule.cutAtoms_bonds_union_removedBonds`: exact disjoint partition of `M.bonds`.
* `Molecule.cutAtoms_degree_add_card_crossBonds`, `Molecule.cutAtoms_degree_lt_of_adj`,
  `Molecule.cutSubmolecule_degree_eq`: exact atom-degree laws under cutting.
* `Molecule.cutAtoms_noTopFixedEnd`, `Molecule.cutAtoms_noBottomFixedEnd`: preservation of
  `noTopFixedEnd` under downward-closed cuts and `noBottomFixedEnd` under upward-closed cuts.
* `exampleTwoAtomMolecule`: non-vacuity witness formalizing `Figure \ref{fig:moleculeexample}`.

## Source correspondence

* Section 2.1–2.2 (`main.tex` lines 1368–1515): cutting operation and `Molecule` invariance.
* Section 2.1, `Figure \ref{fig:moleculeexample}` (`main.tex` lines 1415–1473):
  `exampleTwoAtomMolecule`, `exampleTwoAtomMolecule_connected`,
  `exampleTwoAtomMolecule_cut_u_degree_d`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

namespace Molecule

variable {α β : Type*}

/-! ### Restricting and cutting atom subsets (`cutAtoms`, `cutSubmolecule`) -/

section CutAtoms

private def optKeep [DecidableEq α] (K : Finset α) : Option α → Option α
  | none => none
  | some a => if a ∈ K then some a else none

@[simp]
private lemma optKeep_none [DecidableEq α] (K : Finset α) : optKeep K none = none := rfl

@[simp]
private lemma optKeep_some [DecidableEq α] (K : Finset α) (a : α) :
    optKeep K (some a) = if a ∈ K then some a else none := rfl

@[simp]
private lemma optKeep_eq_some_iff [DecidableEq α] (K : Finset α) (o : Option α) (a : α) :
    optKeep K o = some a ↔ o = some a ∧ a ∈ K := by
  cases o with
  | none => simp
  | some x =>
    simp only [optKeep_some]
    split_ifs with hx
    · constructor
      · intro h; obtain rfl := Option.some.inj h; exact ⟨rfl, hx⟩
      · rintro ⟨h, _⟩; exact congrArg some (Option.some.inj h)
    · constructor
      · intro h; cases h
      · rintro ⟨h, ha⟩; obtain rfl := Option.some.inj h; exact absurd ha hx

@[simp]
private lemma optKeep_isSome_iff [DecidableEq α] (K : Finset α) (o : Option α) :
    (optKeep K o).isSome = true ↔ ∃ a ∈ K, o = some a := by
  cases o with
  | none => simp
  | some x =>
    simp only [optKeep_some]
    split_ifs with hx <;> simp [hx]

/-- Split a particle-line edge list along surviving edges and cut boundaries where the restricted
parent becomes `none`. -/
private def splitRuns {β : Type*} (keep close : β → Bool) : List β → List β → List (List β)
  | [], [] => []
  | [], cur => [cur.reverse]
  | e :: rest, cur =>
    if keep e then
      if close e then (e :: cur).reverse :: splitRuns keep close rest []
      else splitRuns keep close rest (e :: cur)
    else
      match cur with
      | [] => splitRuns keep close rest []
      | _ :: _ => cur.reverse :: splitRuns keep close rest []

private lemma mem_splitRuns_ne_nil {β : Type*} (keep close : β → Bool) (L cur : List β) :
    ∀ s ∈ splitRuns keep close L cur, s ≠ [] := by
  induction L generalizing cur with
  | nil =>
    cases cur with
    | nil => simp [splitRuns]
    | cons _ _ =>
      intro s hs
      simp only [splitRuns, List.mem_singleton] at hs
      subst hs; simp
  | cons e rest ih =>
    intro s hs
    simp only [splitRuns] at hs
    split_ifs at hs with hk hc
    · rw [List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp
      · exact ih [] s hs
    · exact ih (e :: cur) s hs
    · cases cur with
      | nil => exact ih [] s hs
      | cons _ _ =>
        rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · simp
        · exact ih [] s hs

private lemma flatten_splitRuns_eq {β : Type*} (keep close : β → Bool) (L cur : List β) :
    (splitRuns keep close L cur).flatten = cur.reverse ++ L.filter keep := by
  induction L generalizing cur with
  | nil =>
    cases cur <;> simp [splitRuns]
  | cons e rest ih =>
    simp only [splitRuns, List.filter_cons]
    by_cases hk : keep e = true
    · by_cases hc : close e = true
      · simp [hk, hc, ih []]
      · simp [hk, hc, ih (e :: cur)]
    · cases cur with
      | nil => simp [hk, ih []]
      | cons _ _ => simp [hk, ih []]

private lemma splitRuns_edges_keep {β : Type*} (keep close : β → Bool) (L cur : List β)
    (hcur : ∀ e ∈ cur, keep e = true) :
    ∀ s ∈ splitRuns keep close L cur, ∀ e ∈ s, keep e = true := by
  intro s hs e he
  have hmem : e ∈ (splitRuns keep close L cur).flatten := List.mem_flatten.mpr ⟨s, hs, he⟩
  rw [flatten_splitRuns_eq, List.mem_append, List.mem_reverse, List.mem_filter] at hmem
  rcases hmem with h1 | h2
  · exact hcur e h1
  · exact h2.2

private lemma nodup_of_flatten_nodup {β : Type*} :
    ∀ {LL : List (List β)}, LL.flatten.Nodup → ∀ s ∈ LL, s.Nodup
  | [], _, _, hs => by simp at hs
  | a :: as, hLL, s, hs => by
    rw [List.flatten_cons, List.nodup_append] at hLL
    rcases List.mem_cons.mp hs with rfl | has
    · exact hLL.1
    · exact nodup_of_flatten_nodup hLL.2.1 s has

private lemma splitRuns_nodup {β : Type*} (keep close : β → Bool) (L cur : List β)
    (hcur_nd : cur.Nodup) (hL_nd : L.Nodup) (hdisj : ∀ e ∈ cur, e ∉ L) :
    ∀ s ∈ splitRuns keep close L cur, s.Nodup := by
  have hflat : (splitRuns keep close L cur).flatten.Nodup := by
    rw [flatten_splitRuns_eq, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hcur_nd, hL_nd.filter _, fun e he1 b he2 hne ↦ ?_⟩
    subst hne
    rw [List.mem_reverse] at he1
    rw [List.mem_filter] at he2
    exact hdisj e he1 he2.1
  exact nodup_of_flatten_nodup hflat

private lemma splitRuns_mem_iff {β : Type*} (keep close : β → Bool) (L cur : List β) (e : β) :
    (∃ s ∈ splitRuns keep close L cur, e ∈ s) ↔
      e ∈ cur ∨ (e ∈ L ∧ keep e = true) := by
  rw [← List.mem_flatten, flatten_splitRuns_eq, List.mem_append, List.mem_reverse,
    List.mem_filter]

private lemma unique_mem_of_flatten_nodup {β : Type*} {e : β} :
    ∀ {LL : List (List β)}, LL.flatten.Nodup →
      ∀ {s₁ s₂ : List β}, s₁ ∈ LL → s₂ ∈ LL → e ∈ s₁ → e ∈ s₂ → s₁ = s₂
  | [], _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, hflat, _, _, h1, h2, he1, he2 => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    rcases List.mem_cons.mp h1 with rfl | ha1 <;> rcases List.mem_cons.mp h2 with rfl | ha2
    · rfl
    · exact False.elim (hflat.2.2 e he1 e (List.mem_flatten.mpr ⟨_, ha2, he2⟩) rfl)
    · exact False.elim (hflat.2.2 e he2 e (List.mem_flatten.mpr ⟨_, ha1, he1⟩) rfl)
    · exact unique_mem_of_flatten_nodup hflat.2.1 ha1 ha2 he1 he2

private lemma splitRuns_unique_segment {β : Type*} (keep close : β → Bool) (L : List β)
    (hL : L.Nodup) {s₁ s₂ : List β} (hs₁ : s₁ ∈ splitRuns keep close L [])
    (hs₂ : s₂ ∈ splitRuns keep close L []) {e : β} (he₁ : e ∈ s₁) (he₂ : e ∈ s₂) :
    s₁ = s₂ := by
  have hflat : (splitRuns keep close L []).flatten.Nodup := by
    rw [flatten_splitRuns_eq, List.reverse_nil, List.nil_append]
    exact hL.filter _
  exact unique_mem_of_flatten_nodup hflat hs₁ hs₂ he₁ he₂

private lemma isChain_tail_of_append_cons {β : Type*} (P : β → β → Prop) :
    ∀ {A : List β} {e : β} {B : List β},
      List.IsChain P (A ++ e :: B) → List.IsChain P (e :: B)
  | [], _, _, h => h
  | _ :: _, _, _, h => by
    rw [List.cons_append] at h
    exact isChain_tail_of_append_cons P h.tail

private lemma rel_of_isChain_append_cons {β : Type*} (P : β → β → Prop) :
    ∀ {A : List β} {p e : β} {B : List β},
      List.IsChain P (A ++ [p] ++ e :: B) → P p e
  | [], _, _, _, h => by simp only [List.nil_append, List.singleton_append] at h; exact h.rel
  | _ :: _, p, e, B, h => by
    simp only [List.cons_append] at h
    exact rel_of_isChain_append_cons P h.tail

private lemma isChain_append_singleton {β : Type*} (P : β → β → Prop) :
    ∀ {l : List β} {y : β}, List.IsChain P l →
      (∀ x, l.getLast? = some x → P x y) → List.IsChain P (l ++ [y])
  | [], _, _, _ => List.isChain_singleton _
  | [x], y, _, h => by
    simp only [List.singleton_append, List.getLast?_singleton] at h ⊢
    exact List.isChain_cons_cons.mpr ⟨h x rfl, List.isChain_singleton y⟩
  | _ :: b :: l, y, h, hlast => by
    rw [List.cons_append, List.cons_append]
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨h.1, ?_⟩
    simpa only [List.cons_append] using isChain_append_singleton P h.2 fun x hx ↦
      hlast x (by simpa [List.getLast?_cons] using hx)

private lemma splitRuns_valid_chains_opt {α β : Type*}
    (c' p' : β → Option α) (keep close : β → Bool)
    (L cur : List β)
    (hkeep : ∀ e ∈ cur ++ L, keep e = true ↔ (c' e).isSome ∨ (p' e).isSome)
    (hclose : ∀ e ∈ cur ++ L, close e = true ↔ p' e = none)
    (hstep : List.IsChain (fun x y ↦
      (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a) (cur.reverse ++ L))
    (hcur_chain : List.IsChain (fun x y ↦ ∃ a, p' x = some a ∧ c' y = some a) cur.reverse)
    (hcur_head : ∀ x, cur.reverse.head? = some x → c' x = none)
    (hcur_last : ∀ x, cur.head? = some x → p' x ≠ none)
    (hcur_keep : ∀ e ∈ cur, keep e = true)
    (hL_start : cur = [] → ∀ x, L.head? = some x → c' x = none)
    (hL_end : ∀ x, L.getLast? = some x → p' x = none)
    (hcur_end : cur ≠ [] → L ≠ []) :
    ∀ s ∈ splitRuns keep close L cur,
      (∀ x, s.head? = some x → c' x = none) ∧
      (∀ x, s.getLast? = some x → p' x = none) ∧
      List.IsChain (fun x y ↦ ∃ a, p' x = some a ∧ c' y = some a) s ∧
      ∀ e ∈ s, (c' e).isSome ∨ (p' e).isSome := by
  induction L generalizing cur with
  | nil =>
    cases cur with
    | nil => simp [splitRuns]
    | cons _ _ => exact False.elim (hcur_end (by simp) rfl)
  | cons e rest ih =>
    have he_mem : e ∈ cur ++ (e :: rest) := by simp
    have hstep_tail : List.IsChain (fun x y ↦
        (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a) (e :: rest) :=
      isChain_tail_of_append_cons _ hstep
    have hrest_start : p' e = none → ∀ x, rest.head? = some x → c' x = none := by
      intro hpe x hx
      cases rest with
      | nil => simp at hx
      | cons _ _ =>
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hstep_tail.rel.1.mp hpe
    have hsub_mem : ∀ (newCur : List β), newCur ⊆ e :: cur →
        ∀ x ∈ newCur ++ rest, x ∈ cur ++ (e :: rest) := by
      intro newCur hsub x hx
      rw [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · rcases List.mem_cons.mp (hsub hx) with rfl | hx''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hx''
      · exact Or.inr (List.mem_cons_of_mem e hx)
    have hrest_end : ∀ x, rest.getLast? = some x → p' x = none := by
      intro x hx
      cases rest with
      | nil => simp at hx
      | cons _ _ =>
        refine hL_end x ?_
        simpa [List.getLast?_cons] using hx
    have hjoin : ∀ x, cur.head? = some x → ∃ a, p' x = some a ∧ c' e = some a := by
      intro x hx
      cases cur with
      | nil => simp at hx
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        have hpy : p' y ≠ none := hcur_last y rfl
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hpy
        have hrel := rel_of_isChain_append_cons _
          (by simpa [List.reverse_cons, List.append_assoc] using hstep)
        exact ⟨a, ha, hrel.2 a ha⟩
    intro s hs
    simp only [splitRuns] at hs
    by_cases hk : keep e = true
    · have hkeep_e : (c' e).isSome ∨ (p' e).isSome := (hkeep e he_mem).mp hk
      have hec_chain :
          List.IsChain (fun x y ↦ ∃ a, p' x = some a ∧ c' y = some a) (e :: cur).reverse := by
        rw [List.reverse_cons]
        refine isChain_append_singleton _ hcur_chain fun x hx ↦ ?_
        rw [List.getLast?_reverse] at hx
        exact hjoin x hx
      have hec_head : ∀ x, (e :: cur).reverse.head? = some x → c' x = none := by
        intro z hz
        cases cur with
        | nil =>
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.head?_singleton,
            Option.some.injEq] at hz
          subst hz
          exact hL_start rfl e rfl
        | cons y ys =>
          rw [List.reverse_cons, List.head?_append] at hz
          cases hrev : (y :: ys).reverse.head? with
          | none => simp at hrev
          | some w =>
            rw [hrev, Option.some_or, Option.some.injEq] at hz
            subst hz
            exact hcur_head w hrev
      by_cases hc : close e = true
      · have hpe_none : p' e = none := (hclose e he_mem).mp hc
        simp only [hk, hc, ↓reduceIte, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · refine ⟨hec_head, fun z hz ↦ ?_, hec_chain, fun d hd ↦ ?_⟩
          · rw [List.getLast?_reverse] at hz
            simp only [List.head?_cons, Option.some.injEq] at hz
            subst hz
            exact hpe_none
          · rw [List.mem_reverse, List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact hkeep_e
            · exact (hkeep d (List.mem_append_left _ hd)).mp (hcur_keep d hd)
        · exact ih [] (fun x hx ↦ hkeep x (List.mem_append_right _ (List.mem_cons_of_mem e
              (by simpa using hx))))
            (fun x hx ↦ hclose x (List.mem_append_right _ (List.mem_cons_of_mem e
              (by simpa using hx))))
            hstep_tail.tail .nil (fun x hx ↦ by simp at hx) (fun x hx ↦ by simp at hx)
            (fun _ h ↦ by simp at h) (fun _ ↦ hrest_start hpe_none)
            hrest_end (fun h ↦ False.elim (h rfl)) s hs'
      · have hpe_ne : p' e ≠ none := fun h0 ↦ hc ((hclose e he_mem).mpr h0)
        have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil; exact hpe_ne (hL_end e rfl)
        simp only [hk, hc, ↓reduceIte, Bool.false_eq_true] at hs
        have hkeep_ec : ∀ x ∈ e :: cur, keep x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hk
          · exact hcur_keep x hx
        have hstep_ec : List.IsChain (fun x y ↦
            (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a)
            ((e :: cur).reverse ++ rest) := by
          simpa [List.reverse_cons, List.append_assoc] using hstep
        exact ih (e :: cur) (fun x hx ↦ hkeep x (hsub_mem (e :: cur) (fun _ h ↦ h) x hx))
          (fun x hx ↦ hclose x (hsub_mem (e :: cur) (fun _ h ↦ h) x hx))
          hstep_ec hec_chain hec_head
          (fun x hx ↦ by
            simp only [List.head?_cons, Option.some.injEq] at hx
            subst hx
            exact hpe_ne)
          hkeep_ec (fun h ↦ False.elim (by simp at h)) hrest_end (fun _ ↦ hrest_ne) s hs
    · have hcur_nil : cur = [] := by
        cases cur with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, _, ha⟩ := hjoin x rfl
          exact False.elim (hk ((hkeep e he_mem).mpr (Or.inl (by simp [ha]))))
      subst hcur_nil
      have hpe_none : p' e = none := by
        by_contra hne
        exact hk ((hkeep e he_mem).mpr (Or.inr (Option.isSome_iff_ne_none.mpr hne)))
      simp only [hk, ↓reduceIte, Bool.false_eq_true] at hs
      exact ih [] (fun x hx ↦ hkeep x (List.mem_append_right _ (List.mem_cons_of_mem e
            (by simpa using hx))))
          (fun x hx ↦ hclose x (List.mem_append_right _ (List.mem_cons_of_mem e
            (by simpa using hx))))
          hstep_tail.tail .nil (fun x hx ↦ by simp at hx) (fun x hx ↦ by simp at hx)
          (fun _ h ↦ by simp at h) (fun _ ↦ hrest_start hpe_none)
          hrest_end (fun h ↦ False.elim (h rfl)) s hs

private lemma splitRuns_valid_chains {α β : Type*}
    (c' p' : β → Option α) (keep close : β → Bool) (L : List β)
    (hkeep : ∀ e ∈ L, keep e = true ↔ (c' e).isSome ∨ (p' e).isSome)
    (hclose : ∀ e ∈ L, close e = true ↔ p' e = none)
    (hstep : List.IsChain (fun x y ↦
      (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a) L)
    (hL_start : ∀ h : L ≠ [], c' (L.head h) = none)
    (hL_end : ∀ h : L ≠ [], p' (L.getLast h) = none) :
    ∀ s ∈ splitRuns keep close L [],
      (∀ h : s ≠ [], c' (s.head h) = none) ∧
      (∀ h : s ≠ [], p' (s.getLast h) = none) ∧
      List.IsChain (fun x y ↦ ∃ a, p' x = some a ∧ c' y = some a) s ∧
      ∀ e ∈ s, (c' e).isSome ∨ (p' e).isSome := by
  have h1 : ∀ e ∈ [] ++ L, keep e = true ↔ (c' e).isSome ∨ (p' e).isSome := fun e he ↦
    hkeep e (by simpa using he)
  have h2 : ∀ e ∈ [] ++ L, close e = true ↔ p' e = none := fun e he ↦
    hclose e (by simpa using he)
  have h3 : List.IsChain (fun x y ↦
      (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a)
      (([] : List β).reverse ++ L) := by
    simpa using hstep
  have h4 : ∀ x, L.head? = some x → c' x = none := by
    intro x hx
    cases L with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      exact hL_start (by simp)
  have h5 : ∀ x, L.getLast? = some x → p' x = none := by
    intro x hx
    cases L with
    | nil => simp at hx
    | cons y ys =>
      have hne : y :: ys ≠ [] := by simp
      have heq := List.getLast?_eq_some_getLast hne
      rw [heq, Option.some.injEq] at hx
      rw [← hx]
      exact hL_end hne
  intro s hs
  obtain ⟨hs_h, hs_l, hs_c, hs_i⟩ := splitRuns_valid_chains_opt c' p' keep close L []
    h1 h2 h3 .nil (fun _ hx ↦ by simp at hx) (fun _ hx ↦ by simp at hx)
    (fun _ hx ↦ by simp at hx) (fun _ ↦ h4) h5 (fun h ↦ False.elim (h rfl)) s hs
  refine ⟨fun hne ↦ hs_h (s.head hne) ?_, fun hne ↦ hs_l (s.getLast hne) ?_, hs_c, hs_i⟩
  · cases s with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => rfl
  · exact List.getLast?_eq_some_getLast hne

private lemma restrictAtoms_ncard_eq_ncard
    (M : Molecule α β) (E' : Finset β) (f f' : β → Option α)
    (a : α) (hsub : E' ⊆ M.edges)
    (hiff : ∀ e ∈ M.edges, (e ∈ E' ∧ f' e = some a) ↔ f e = some a) :
    {e ∈ (E' : Set β) | f' e = some a}.ncard = {e ∈ (M.edges : Set β) | f e = some a}.ncard := by
  have heq : {e ∈ (E' : Set β) | f' e = some a} = {e ∈ (M.edges : Set β) | f e = some a} := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨heE', hfe'⟩
      have heM := hsub heE'
      exact ⟨heM, (hiff e heM).mp ⟨heE', hfe'⟩⟩
    · rintro ⟨heM, hfe⟩
      obtain ⟨heE', hfe'⟩ := (hiff e heM).mpr hfe
      exact ⟨heE', hfe'⟩
  rw [heq]

/-- Parametric atom-restriction / cutting operation on a molecule `M`: keep the atoms in
`M.atoms ∩ K`, setting the fixed-end flag of bonds crossing between `M.atoms ∩ K` and
`M.atoms \ K` to `cutCrossFixed` (`true` for the residual molecule `M \ S`, `false` for the cut
piece `M[S]`), and optionally retaining pre-existing empty ends (`keepEmptyEnds`). -/
noncomputable def restrictAtoms [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (K : Finset α) (cutCrossFixed keepEmptyEnds : Bool) : Molecule α β :=
  let A : Finset α := M.atoms ∩ K
  let c' : β → Option α := fun e ↦ optKeep A (M.edgeChild e)
  let p' : β → Option α := fun e ↦ optKeep A (M.edgeParent e)
  let keep : β → Bool := fun e ↦
    decide (e ∈ M.edges) &&
      ((keepEmptyEnds && (M.edgeChild e).isNone && (M.edgeParent e).isNone) ||
        (c' e).isSome || (p' e).isSome)
  let close : β → Bool := fun e ↦ (p' e).isNone
  let E' : Finset β := M.edges.filter (fun e ↦ keep e = true)
  let P' : Finset (ParticleLine β) :=
    M.particleLines.biUnion fun pl ↦
      ((splitRuns keep close pl.edges []).map
        (fun seg ↦ ⟨seg, pl.lowerLayer, pl.upperLayer⟩)).toFinset
  { atoms := A
    edges := E'
    minLayer := M.minLayer
    maxLayer := M.maxLayer
    minLayer_le_maxLayer := M.minLayer_le_maxLayer
    layer := M.layer
    layer_mem_Icc := fun a ha ↦ M.layer_mem_Icc a (Finset.mem_inter.mp ha).1
    edgeChild := c'
    edgeParent := p'
    edgeFixed := fun e ↦
      if ((c' e).isSome ∧ (M.edgeParent e).isSome ∧ (p' e).isNone) ∨
         ((p' e).isSome ∧ (M.edgeChild e).isSome ∧ (c' e).isNone)
      then cutCrossFixed else M.edgeFixed e
    edgeChild_mem := fun e _ a ha ↦ (optKeep_eq_some_iff A (M.edgeChild e) a).mp ha |>.2
    edgeParent_mem := fun e _ a ha ↦ (optKeep_eq_some_iff A (M.edgeParent e) a).mp ha |>.2
    bond_not_fixed := fun e he hc hp ↦ by
      simp only [E', Finset.mem_filter] at he
      obtain ⟨heM, _⟩ := he
      have hc' : (M.edgeChild e).isSome := by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hc
        simp [(optKeep_eq_some_iff A _ a).mp ha |>.1]
      have hp' : (M.edgeParent e).isSome := by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
        simp [(optKeep_eq_some_iff A _ a).mp ha |>.1]
      have hcn : c' e ≠ none := Option.isSome_iff_ne_none.mp hc
      have hpn : p' e ≠ none := Option.isSome_iff_ne_none.mp hp
      simp [hcn, hpn, M.bond_not_fixed e heM hc' hp']
    emptyEnd_free := fun e he hc0 hp0 ↦ by
      simp only [E', Finset.mem_filter, keep, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, hc0, hp0, Option.isSome_none, Bool.false_eq_true, or_false] at he
      obtain ⟨heM, _, ⟨_, hcM⟩, hpM⟩ := he
      simp [hc0, hp0, M.emptyEnd_free e heM (Option.isNone_iff_eq_none.mp hcM)
        (Option.isNone_iff_eq_none.mp hpM)]
    ncard_topEdges := fun a ha ↦ by
      have haM : a ∈ M.atoms := (Finset.mem_inter.mp ha).1
      rw [restrictAtoms_ncard_eq_ncard M E' M.edgeChild c' a (Finset.filter_subset _ _)]
      · exact M.ncard_topEdges a haM
      · intro e heM
        constructor
        · rintro ⟨_, hca⟩; exact (optKeep_eq_some_iff A _ a).mp hca |>.1
        · intro hca
          have hk : keep e = true := by
            simp only [keep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨heM, Or.inl (Or.inr ?_)⟩
            simp [c', hca, ha]
          exact ⟨Finset.mem_filter.mpr ⟨heM, hk⟩, (optKeep_eq_some_iff A _ a).mpr ⟨hca, ha⟩⟩
    ncard_bottomEdges := fun a ha ↦ by
      have haM : a ∈ M.atoms := (Finset.mem_inter.mp ha).1
      rw [restrictAtoms_ncard_eq_ncard M E' M.edgeParent p' a (Finset.filter_subset _ _)]
      · exact M.ncard_bottomEdges a haM
      · intro e heM
        constructor
        · rintro ⟨_, hpa⟩; exact (optKeep_eq_some_iff A _ a).mp hpa |>.1
        · intro hpa
          have hk : keep e = true := by
            simp only [keep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨heM, Or.inr ?_⟩
            simp [p', hpa, ha]
          exact ⟨Finset.mem_filter.mpr ⟨heM, hk⟩, (optKeep_eq_some_iff A _ a).mpr ⟨hpa, ha⟩⟩
    parentDigraph_isAcyclic := by
      refine M.parentDigraph_isAcyclic.anti ?_
      intro x y hxy
      obtain ⟨hx, hy, e, he, hc, hp⟩ := hxy
      simp only [E', Finset.mem_filter] at he
      exact ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1, e, he.1,
        (optKeep_eq_some_iff A _ x).mp hc |>.1, (optKeep_eq_some_iff A _ y).mp hp |>.1⟩
    layer_le_of_bond := fun e he c p hc hp ↦ by
      simp only [E', Finset.mem_filter] at he
      exact M.layer_le_of_bond e he.1 c p
        ((optKeep_eq_some_iff A _ c).mp hc).1 ((optKeep_eq_some_iff A _ p).mp hp).1
    particleLines := P'
    particleLines_valid := fun q hq ↦ by
      simp only [P', Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hq
      obtain ⟨pl, hplM, seg, hseg, rfl⟩ := hq
      obtain ⟨hplE, hpl_nd, hpl_chain, hmin_le, hlu, hle_max, hlayer⟩ :=
        M.particleLines_valid pl hplM
      refine ⟨fun e he ↦ ?_, splitRuns_nodup keep close pl.edges [] .nil hpl_nd (by simp) seg hseg,
        ?_, hmin_le, hlu, hle_max, fun a ⟨e, he, hinc⟩ ↦ ?_⟩
      · have hk_true : keep e = true := splitRuns_edges_keep keep close pl.edges []
          (fun _ h0 ↦ by simp at h0) seg hseg e he
        have heM : e ∈ M.edges := hplE e (((splitRuns_mem_iff keep close pl.edges [] e).mp
          ⟨seg, hseg, he⟩).resolve_left (by simp) |>.1)
        exact Finset.mem_filter.mpr ⟨heM, hk_true⟩
      · refine ⟨mem_splitRuns_ne_nil keep close pl.edges [] seg hseg, ?_⟩
        rcases hpl_chain.2 with ⟨e0, he0, hc0, hp0⟩ | ⟨hhead, hlast, hchain, hinc⟩
        · rw [he0] at hseg
          simp only [splitRuns] at hseg
          split_ifs at hseg with hk0 hcl0
          · left; refine ⟨e0, ?_, by simp [c', hc0], by simp [p', hp0]⟩
            simp only [List.mem_singleton] at hseg; exact hseg
          · exact False.elim (hcl0 (by simp [close, p', hp0]))
          · simp at hseg
        · right
          have hkeep_eq : ∀ e ∈ pl.edges, keep e = true ↔ (c' e).isSome ∨ (p' e).isSome := by
            intro e he
            have heM := hplE e he
            rcases hinc e he with hcs | hps
            · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcs
              simp [keep, heM, ha]
            · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hps
              simp [keep, heM, ha]
          have hclose_eq : ∀ e ∈ pl.edges, close e = true ↔ p' e = none := by
            intro e _; simp [close, Option.isNone_iff_eq_none]
          have hstep : List.IsChain (fun x y ↦
              (p' x = none ↔ c' y = none) ∧ ∀ a, p' x = some a → c' y = some a) pl.edges := by
            refine hchain.imp ?_
            rintro x y ⟨a, hpx, hcy⟩
            constructor
            · by_cases ha : a ∈ A <;> simp [p', c', hpx, hcy, ha]
            · intro b hb
              have hb' := (optKeep_eq_some_iff A _ b).mp hb
              rw [hpx, Option.some.injEq] at hb'
              rcases hb' with ⟨rfl, hbA⟩
              simp [c', hcy, hbA]
          have hstart0 : ∀ h : pl.edges ≠ [], c' (pl.edges.head h) = none :=
            fun h ↦ by simp [c', hhead h]
          have hend0 : ∀ h : pl.edges ≠ [], p' (pl.edges.getLast h) = none :=
            fun h ↦ by simp [p', hlast h]
          exact splitRuns_valid_chains c' p' keep close pl.edges
            hkeep_eq hclose_eq hstep hstart0 hend0 seg hseg
      · have he_pl : e ∈ pl.edges :=
          (((splitRuns_mem_iff keep close pl.edges [] e).mp
            ⟨seg, hseg, he⟩).resolve_left (by simp)).1
        rcases hinc with hca | hpa
        · exact hlayer a ⟨e, he_pl, Or.inl ((optKeep_eq_some_iff A _ a).mp hca).1⟩
        · exact hlayer a ⟨e, he_pl, Or.inr ((optKeep_eq_some_iff A _ a).mp hpa).1⟩
    edge_mem_unique_particleLine := fun e he ↦ by
      simp only [E', Finset.mem_filter] at he
      obtain ⟨heM, hk⟩ := he
      obtain ⟨pl, ⟨hplM, he_pl⟩, hpl_uniq⟩ := M.edge_mem_unique_particleLine e heM
      obtain ⟨seg, hseg, he_seg⟩ := (splitRuns_mem_iff keep close pl.edges [] e).mpr
        (Or.inr ⟨he_pl, hk⟩)
      refine ⟨⟨seg, pl.lowerLayer, pl.upperLayer⟩, ⟨?_, he_seg⟩, ?_⟩
      · simp only [P', Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        exact ⟨pl, hplM, seg, hseg, rfl⟩
      · intro q ⟨hqP', he_q⟩
        simp only [P', Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hqP'
        obtain ⟨pl', hpl'M, seg', hseg', rfl⟩ := hqP'
        have he_pl' : e ∈ pl'.edges :=
          (((splitRuns_mem_iff keep close pl'.edges [] e).mp
            ⟨seg', hseg', he_q⟩).resolve_left (by simp)).1
        have hpl_eq : pl' = pl := hpl_uniq pl' ⟨hpl'M, he_pl'⟩
        rcases hpl_eq with rfl
        have hpl_nd := (M.particleLines_valid pl' hpl'M).2.1
        have hseg_eq := splitRuns_unique_segment keep close pl'.edges hpl_nd hseg' hseg he_q he_seg
        rw [hseg_eq]
    initialLinks := M.initialLinks.filter (fun link ↦ keep link.1 = true ∧ keep link.2 = true)
    initialLinks_valid := fun link hlink ↦ by
      simp only [Finset.mem_filter] at hlink
      obtain ⟨hlinkM, hk1, hk2⟩ := hlink
      obtain ⟨h1M, h2M, hc1, hc2, ⟨p₁, hp₁M, h1p₁, hl1⟩, ⟨p₂, hp₂M, h2p₂, hl2⟩⟩ :=
        M.initialLinks_valid link hlinkM
      refine ⟨Finset.mem_filter.mpr ⟨h1M, hk1⟩, Finset.mem_filter.mpr ⟨h2M, hk2⟩,
        by simp [c', hc1], by simp [c', hc2], ?_, ?_⟩
      · obtain ⟨seg₁, hseg₁, h1seg₁⟩ := (splitRuns_mem_iff keep close p₁.edges [] link.1).mpr
          (Or.inr ⟨h1p₁, hk1⟩)
        refine ⟨⟨seg₁, p₁.lowerLayer, p₁.upperLayer⟩, ?_, h1seg₁, hl1⟩
        simp only [P', Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        exact ⟨p₁, hp₁M, seg₁, hseg₁, rfl⟩
      · obtain ⟨seg₂, hseg₂, h2seg₂⟩ := (splitRuns_mem_iff keep close p₂.edges [] link.2).mpr
          (Or.inr ⟨h2p₂, hk2⟩)
        refine ⟨⟨seg₂, p₂.lowerLayer, p₂.upperLayer⟩, ?_, h2seg₂, hl2⟩
        simp only [P', Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        exact ⟨p₂, hp₂M, seg₂, hseg₂, rfl⟩ }

/-- Residual molecule `M \ S` obtained by cutting atom set `S` as free: atoms in `S` and edges
wholly inside `S` (or ends at `S`) are removed, and bonds crossing between `S` and `M \ S` become
**fixed** ends on `M \ S`. -/
noncomputable def cutAtoms [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) : Molecule α β :=
  M.restrictAtoms (M.atoms \ S) true true

/-- Extracted submolecule `M[S]` on atom set `S` obtained when cutting `S` as free: atoms in
`M.atoms ∩ S` are kept, and cross-bonds between `S` and `M \ S` become **free** ends on `S` while
pre-existing fixed ends on `S` stay fixed. -/
noncomputable def cutSubmolecule [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) : Molecule α β :=
  M.restrictAtoms S false false

/-- Bonds removed from `M` when cutting the atom subset `S`. -/
def removedBonds [DecidableEq α] (M : Molecule α β) (S : Finset α) : Finset β :=
  M.bonds.filter (fun e ↦
    (∃ a ∈ S, M.edgeChild e = some a) ∨ (∃ a ∈ S, M.edgeParent e = some a))

@[simp]
theorem mem_removedBonds_iff [DecidableEq α] {M : Molecule α β} {S : Finset α} {e : β} :
    e ∈ M.removedBonds S ↔ M.isBond e ∧
      ((∃ a ∈ S, M.edgeChild e = some a) ∨ (∃ a ∈ S, M.edgeParent e = some a)) := by
  simp [removedBonds]

theorem removedBonds_subset_bonds [DecidableEq α] (M : Molecule α β) (S : Finset α) :
    M.removedBonds S ⊆ M.bonds := Finset.filter_subset _ _

@[simp]
theorem removedBonds_empty [DecidableEq α] (M : Molecule α β) :
    M.removedBonds ∅ = ∅ := by
  ext e; simp

@[simp]
theorem cutAtoms_atoms [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).atoms = M.atoms \ S := by
  ext a
  simp only [cutAtoms, restrictAtoms, Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨_, ha, haS⟩ ↦ ⟨ha, haS⟩, fun ⟨ha, haS⟩ ↦ ⟨ha, ha, haS⟩⟩

@[simp]
theorem cutSubmolecule_atoms [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutSubmolecule S).atoms = M.atoms ∩ S := by
  simp only [cutSubmolecule, restrictAtoms]

@[simp]
theorem cutAtoms_layer [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).layer = M.layer := by
  simp only [cutAtoms, restrictAtoms]

@[simp]
theorem cutAtoms_minLayer [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).minLayer = M.minLayer := by
  simp only [cutAtoms, restrictAtoms]

@[simp]
theorem cutAtoms_maxLayer [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).maxLayer = M.maxLayer := by
  simp only [cutAtoms, restrictAtoms]

@[simp]
theorem cutAtoms_edgeChild_eq_some_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutAtoms S).edgeChild e = some a ↔ M.edgeChild e = some a ∧ a ∈ M.atoms \ S := by
  simp only [cutAtoms, restrictAtoms, optKeep_eq_some_iff, Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨h, _, hm, hs⟩ ↦ ⟨h, hm, hs⟩, fun ⟨h, hm, hs⟩ ↦ ⟨h, hm, hm, hs⟩⟩

@[simp]
theorem cutAtoms_edgeParent_eq_some_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutAtoms S).edgeParent e = some a ↔ M.edgeParent e = some a ∧ a ∈ M.atoms \ S := by
  simp only [cutAtoms, restrictAtoms, optKeep_eq_some_iff, Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨h, _, hm, hs⟩ ↦ ⟨h, hm, hs⟩, fun ⟨h, hm, hs⟩ ↦ ⟨h, hm, hm, hs⟩⟩

/-- Bonds of `M.cutAtoms S` are precisely the bonds of `M` not in `M.removedBonds S`. -/
theorem cutAtoms_bonds [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).bonds = M.bonds \ M.removedBonds S := by
  ext e
  simp only [mem_bonds_iff, isBond_def, Finset.mem_sdiff, mem_removedBonds_iff, cutAtoms,
    restrictAtoms, Finset.mem_filter, optKeep_isSome_iff, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨heM, _⟩, ⟨c, ⟨hcM, -, hcS⟩, hce⟩, ⟨p, ⟨hpM, -, hpS⟩, hpe⟩⟩
    refine ⟨⟨heM, by simp [hce], by simp [hpe]⟩, ?_⟩
    rintro ⟨_, ⟨a, haS, ha⟩ | ⟨a, haS, ha⟩⟩
    · rw [hce, Option.some.injEq] at ha; subst ha; exact hcS haS
    · rw [hpe, Option.some.injEq] at ha; subst ha; exact hpS haS
  · rintro ⟨⟨heM, hc, hp⟩, hnot⟩
    obtain ⟨c, hce⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨p, hpe⟩ := Option.isSome_iff_exists.mp hp
    have hcM := M.edgeChild_mem e heM c hce
    have hpM := M.edgeParent_mem e heM p hpe
    have hcS : c ∉ S := fun hcS ↦ hnot ⟨⟨heM, hc, hp⟩, Or.inl ⟨c, hcS, hce⟩⟩
    have hpS : p ∉ S := fun hpS ↦ hnot ⟨⟨heM, hc, hp⟩, Or.inr ⟨p, hpS, hpe⟩⟩
    refine ⟨⟨heM, by simp [heM, hce, hcM, hcS]⟩,
      ⟨c, ⟨hcM, hcM, hcS⟩, hce⟩, ⟨p, ⟨hpM, hpM, hpS⟩, hpe⟩⟩

/-- Bond partition: `M.bonds = (M.cutAtoms S).bonds ∪ M.removedBonds S` (disjoint union). -/
theorem cutAtoms_bonds_union_removedBonds [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).bonds ∪ M.removedBonds S = M.bonds := by
  rw [M.cutAtoms_bonds S, Finset.sdiff_union_self_eq_union,
    Finset.union_eq_left.mpr (M.removedBonds_subset_bonds S)]

theorem cutAtoms_disjoint_bonds_removedBonds [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) :
    Disjoint (M.cutAtoms S).bonds (M.removedBonds S) := by
  rw [M.cutAtoms_bonds S]; exact disjoint_sdiff_self_left

/-- If `M` has no top fixed ends and `S` is downward-closed (every child of an atom in `S` lies in
`S`), then `M.cutAtoms S` still has no top fixed ends. -/
theorem cutAtoms_noTopFixedEnd [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (hno : M.noTopFixedEnd) {S : Finset α}
    (hdown : ∀ c p, p ∈ S → M.parentDigraph.Adj c p → c ∈ S) :
    (M.cutAtoms S).noTopFixedEnd := by
  intro e a ⟨he, hc, hp, hfix⟩
  simp only [cutAtoms, restrictAtoms, Finset.mem_filter, optKeep_eq_some_iff,
    Finset.mem_inter, Finset.mem_sdiff] at he hc hp hfix
  obtain ⟨hce, haM, -, haS⟩ := hc
  have heM : e ∈ M.edges := he.1
  cases hpe : M.edgeParent e with
  | none =>
    simp only [hce, hpe, optKeep_none, optKeep_some, haM, haS, Finset.mem_inter,
      Finset.mem_sdiff, ↓reduceIte, Option.isSome_some, Option.isSome_none,
      Option.isNone_none, and_false, false_and, or_self, Bool.false_eq_true] at hfix
    exact hno e a ⟨heM, hce, hpe, hfix⟩
  | some p =>
    have hpM := M.edgeParent_mem e heM p hpe
    have hpS : p ∈ S := by
      by_contra hpS
      simp [hpe, hpM, hpS] at hp
    exact haS (hdown a p hpS ⟨haM, hpM, e, heM, hce, hpe⟩)

/-- If `M` has no bottom fixed ends and `S` is upward-closed (every parent of an atom in `S` lies
in `S`), then `M.cutAtoms S` still has no bottom fixed ends. -/
theorem cutAtoms_noBottomFixedEnd [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (hno : M.noBottomFixedEnd) {S : Finset α}
    (hup : ∀ c p, c ∈ S → M.parentDigraph.Adj c p → p ∈ S) :
    (M.cutAtoms S).noBottomFixedEnd := by
  intro e a ⟨he, hc, hp, hfix⟩
  simp only [cutAtoms, restrictAtoms, Finset.mem_filter, optKeep_eq_some_iff,
    Finset.mem_inter, Finset.mem_sdiff] at he hc hp hfix
  obtain ⟨hpe, haM, -, haS⟩ := hp
  have heM : e ∈ M.edges := he.1
  cases hce : M.edgeChild e with
  | none =>
    simp only [hce, hpe, optKeep_none, optKeep_some, haM, haS, Finset.mem_inter,
      Finset.mem_sdiff, ↓reduceIte, Option.isSome_none, Option.isSome_some,
      Option.isNone_none, and_false, false_and, or_self, Bool.false_eq_true] at hfix
    exact hno e a ⟨heM, hce, hpe, hfix⟩
  | some c =>
    have hcM := M.edgeChild_mem e heM c hce
    have hcS : c ∈ S := by
      by_contra hcS
      simp [hce, hcM, hcS] at hc
    exact haS (hup c a hcS ⟨hcM, haM, e, heM, hce, hpe⟩)

/-- Exact characterization of top fixed ends after `cutAtoms`: `e` is a top fixed end at `a` in
`M.cutAtoms S` iff `a ∈ M.atoms \ S` and either `e` was already a top fixed end at `a` in `M` or
`e` was a bond `(a, p)` with `p ∈ M.atoms ∩ S`. -/
theorem cutAtoms_isTopFixedEnd_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutAtoms S).isTopFixedEnd e a ↔
      a ∈ M.atoms \ S ∧ (M.isTopFixedEnd e a ∨
        (e ∈ M.edges ∧ M.edgeChild e = some a ∧ ∃ p ∈ M.atoms ∩ S, M.edgeParent e = some p)) := by
  simp only [isTopFixedEnd_def, cutAtoms, restrictAtoms, Finset.mem_filter, optKeep_eq_some_iff,
    Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨heM, _⟩, ⟨hce, haM, -, haS⟩, hp, hfix⟩
    refine ⟨⟨haM, haS⟩, ?_⟩
    cases hpe : M.edgeParent e with
    | none =>
      simp only [hce, hpe, optKeep_none, optKeep_some, haM, haS, Finset.mem_inter,
        Finset.mem_sdiff, ↓reduceIte, Option.isSome_some, Option.isSome_none,
        Option.isNone_none, and_false, false_and, or_self, Bool.false_eq_true] at hfix
      exact Or.inl ⟨heM, hce, rfl, hfix⟩
    | some p =>
      have hpM := M.edgeParent_mem e heM p hpe
      have hpS : p ∈ S := by
        by_contra hpS
        simp [hpe, hpM, hpS] at hp
      exact Or.inr ⟨heM, hce, p, ⟨hpM, hpS⟩, rfl⟩
  · rintro ⟨⟨haM, haS⟩, ⟨heM, hce, hpe, hfix⟩ | ⟨heM, hce, p, ⟨hpM, hpS⟩, hpe⟩⟩
    · refine ⟨⟨heM, by simp [heM, hce, haM, haS]⟩, ⟨hce, haM, haM, haS⟩,
        by simp [hpe], by simp [hce, hpe, haM, haS, hfix]⟩
    · refine ⟨⟨heM, by simp [heM, hce, haM, haS]⟩, ⟨hce, haM, haM, haS⟩, ?_, ?_⟩
      · cases h : optKeep (M.atoms ∩ (M.atoms \ S)) (M.edgeParent e) with
        | none => rfl
        | some q =>
          obtain ⟨hq, hqmem⟩ := (optKeep_eq_some_iff _ _ q).mp h
          rw [hpe, Option.some.injEq] at hq
          subst hq
          exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hqmem).2).2 hpS)
      · simp [hce, hpe, haM, haS, hpS]

/-- Exact characterization of bottom fixed ends after `cutAtoms`. -/
theorem cutAtoms_isBottomFixedEnd_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutAtoms S).isBottomFixedEnd e a ↔
      a ∈ M.atoms \ S ∧ (M.isBottomFixedEnd e a ∨
        (e ∈ M.edges ∧ ∃ c ∈ M.atoms ∩ S, M.edgeChild e = some c ∧ M.edgeParent e = some a)) := by
  simp only [isBottomFixedEnd_def, cutAtoms, restrictAtoms, Finset.mem_filter, optKeep_eq_some_iff,
    Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨heM, _⟩, hc, ⟨hpe, haM, -, haS⟩, hfix⟩
    refine ⟨⟨haM, haS⟩, ?_⟩
    cases hce : M.edgeChild e with
    | none =>
      simp only [hce, hpe, optKeep_none, optKeep_some, haM, haS, Finset.mem_inter,
        Finset.mem_sdiff, ↓reduceIte, Option.isSome_none, Option.isSome_some,
        Option.isNone_none, and_false, false_and, or_self, Bool.false_eq_true] at hfix
      exact Or.inl ⟨heM, rfl, hpe, hfix⟩
    | some c =>
      have hcM := M.edgeChild_mem e heM c hce
      have hcS : c ∈ S := by
        by_contra hcS
        simp [hce, hcM, hcS] at hc
      exact Or.inr ⟨heM, c, ⟨hcM, hcS⟩, rfl, hpe⟩
  · rintro ⟨⟨haM, haS⟩, ⟨heM, hce, hpe, hfix⟩ | ⟨heM, c, ⟨hcM, hcS⟩, hce, hpe⟩⟩
    · refine ⟨⟨heM, by simp [heM, hpe, haM, haS]⟩, by simp [hce],
        ⟨hpe, haM, haM, haS⟩, by simp [hce, hpe, haM, haS, hfix]⟩
    · refine ⟨⟨heM, by simp [heM, hpe, haM, haS]⟩, ?_, ⟨hpe, haM, haM, haS⟩, ?_⟩
      · cases h : optKeep (M.atoms ∩ (M.atoms \ S)) (M.edgeChild e) with
        | none => rfl
        | some q =>
          obtain ⟨hq, hqmem⟩ := (optKeep_eq_some_iff _ _ q).mp h
          rw [hce, Option.some.injEq] at hq
          subst hq
          exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hqmem).2).2 hcS)
      · simp [hce, hpe, haM, haS, hcS]

/-- For any surviving atom `a ∈ M.atoms \ S`, every edge incident to `a` in `M` stays incident
to `a` in `M.cutAtoms S`. -/
theorem cutAtoms_incidentEdges [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) {S : Finset α} {a : α} (ha : a ∈ M.atoms \ S) :
    (M.cutAtoms S).incidentEdges a = M.incidentEdges a := by
  have haM : a ∈ M.atoms := (Finset.mem_sdiff.mp ha).1
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  ext e
  simp only [mem_incidentEdges_iff, cutAtoms, restrictAtoms, Finset.mem_filter,
    optKeep_eq_some_iff, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨heM, _⟩, ⟨hce, _⟩ | ⟨hpe, _⟩⟩
    · exact ⟨heM, Or.inl hce⟩
    · exact ⟨heM, Or.inr hpe⟩
  · rintro ⟨heM, hce | hpe⟩
    · refine ⟨⟨heM, by simp [heM, hce, haM, haS]⟩, Or.inl ⟨hce, haM, haM, haS⟩⟩
    · refine ⟨⟨heM, by simp [heM, hpe, haM, haS]⟩, Or.inr ⟨hpe, haM, haM, haS⟩⟩

/-- For any `a ∈ M.atoms \ S`, cutting `S` turns precisely the bonds between `a` and `S` into new
fixed ends at `a`, reducing `M.degree a` by the number of bonds joining `a` to `S`. -/
theorem cutAtoms_degree_add_card_crossBonds [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) {S : Finset α} {a : α} (ha : a ∈ M.atoms \ S) :
    (M.cutAtoms S).degree a +
      ((M.incidentEdges a).filter (fun e ↦
        (M.edgeChild e = some a ∧ ∃ b ∈ S, M.edgeParent e = some b) ∨
        (M.edgeParent e = some a ∧ ∃ b ∈ S, M.edgeChild e = some b))).card = M.degree a := by
  have haM : a ∈ M.atoms := (Finset.mem_sdiff.mp ha).1
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  let cross : Finset β := (M.incidentEdges a).filter (fun e ↦
    (M.edgeChild e = some a ∧ ∃ b ∈ S, M.edgeParent e = some b) ∨
    (M.edgeParent e = some a ∧ ∃ b ∈ S, M.edgeChild e = some b))
  have hdisj : Disjoint ((M.cutAtoms S).nonFixedIncidentEdges a) cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [mem_nonFixedIncidentEdges_iff, cutAtoms_incidentEdges M ha,
      mem_incidentEdges_iff] at he1
    simp only [cross, Finset.mem_filter] at he2
    obtain ⟨⟨heM, _⟩, hfix⟩ := he1
    rcases he2.2 with ⟨hce, b, hbS, hpe⟩ | ⟨hpe, b, hbS, hce⟩ <;>
      simp [cutAtoms, restrictAtoms, hce, hpe, haM, haS, hbS] at hfix
  have hunion : (M.cutAtoms S).nonFixedIncidentEdges a ∪ cross = M.nonFixedIncidentEdges a := by
    ext e
    simp only [Finset.mem_union, mem_nonFixedIncidentEdges_iff, cutAtoms_incidentEdges M ha,
      Finset.mem_filter, mem_incidentEdges_iff, cross]
    constructor
    · rintro (⟨⟨heM, hinc⟩, hfix⟩ | ⟨⟨heM, hinc⟩, hcr⟩)
      · refine ⟨⟨heM, hinc⟩, ?_⟩
        by_cases hc : M.edgeChild e = some a
        · cases hp : M.edgeParent e with
          | none => simpa [cutAtoms, restrictAtoms, hc, hp, haM, haS] using hfix
          | some b => exact M.bond_not_fixed e heM (by simp [hc]) (by simp [hp])
        · have hp : M.edgeParent e = some a := hinc.resolve_left hc
          cases hc0 : M.edgeChild e with
          | none => simpa [cutAtoms, restrictAtoms, hc0, hp, haM, haS] using hfix
          | some b => exact M.bond_not_fixed e heM (by simp [hc0]) (by simp [hp])
      · rcases hcr with ⟨hce, b, _, hpe⟩ | ⟨hpe, b, _, hce⟩
        · exact ⟨⟨heM, Or.inl hce⟩, M.bond_not_fixed e heM (by simp [hce]) (by simp [hpe])⟩
        · exact ⟨⟨heM, Or.inr hpe⟩, M.bond_not_fixed e heM (by simp [hce]) (by simp [hpe])⟩
    · rintro ⟨⟨heM, hinc⟩, hfixM⟩
      by_cases hcr :
          (M.edgeChild e = some a ∧ ∃ b ∈ S, M.edgeParent e = some b) ∨
          (M.edgeParent e = some a ∧ ∃ b ∈ S, M.edgeChild e = some b)
      · exact Or.inr ⟨⟨heM, hinc⟩, hcr⟩
      · refine Or.inl ⟨⟨heM, hinc⟩, ?_⟩
        rcases hinc with hce | hpe
        · cases hpe0 : M.edgeParent e with
          | none => simp [cutAtoms, restrictAtoms, hce, hpe0, haM, haS, hfixM]
          | some b =>
            have hbM := M.edgeParent_mem e heM b hpe0
            have hbS : b ∉ S := fun hbS ↦ hcr (Or.inl ⟨hce, b, hbS, hpe0⟩)
            simp [cutAtoms, restrictAtoms, hce, hpe0, haM, haS, hbM, hbS, hfixM]
        · cases hce0 : M.edgeChild e with
          | none => simp [cutAtoms, restrictAtoms, hce0, hpe, haM, haS, hfixM]
          | some b =>
            have hbM := M.edgeChild_mem e heM b hce0
            have hbS : b ∉ S := fun hbS ↦ hcr (Or.inr ⟨hpe, b, hbS, hce0⟩)
            simp [cutAtoms, restrictAtoms, hce0, hpe, haM, haS, hbM, hbS, hfixM]
  change ((M.cutAtoms S).nonFixedIncidentEdges a).card + cross.card =
    (M.nonFixedIncidentEdges a).card
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem cutAtoms_degree_le [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) {S : Finset α} {a : α} (ha : a ∈ M.atoms \ S) :
    (M.cutAtoms S).degree a ≤ M.degree a := by
  have h := M.cutAtoms_degree_add_card_crossBonds ha; omega

/-- If `a ∈ M.atoms \ S` is connected to `b ∈ S` by a bond, then
`(M.cutAtoms S).degree a < M.degree a` (strict decrease by at least `1`). -/
theorem cutAtoms_degree_lt_of_adj [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) {S : Finset α} {a b : α} (ha : a ∈ M.atoms \ S) (hb : b ∈ S)
    (hadj : M.bondGraph.Adj a b) : (M.cutAtoms S).degree a < M.degree a := by
  have hadd := M.cutAtoms_degree_add_card_crossBonds ha
  obtain ⟨e, he⟩ := hadj
  rw [bondGraph_isLink_iff] at he
  have hmem : e ∈ (M.incidentEdges a).filter (fun e ↦
      (M.edgeChild e = some a ∧ ∃ b ∈ S, M.edgeParent e = some b) ∨
      (M.edgeParent e = some a ∧ ∃ b ∈ S, M.edgeChild e = some b)) := by
    rw [Finset.mem_filter, mem_incidentEdges_iff]
    rcases he.2 with ⟨hc, hp⟩ | ⟨hc, hp⟩
    · exact ⟨⟨he.1, Or.inl hc⟩, Or.inl ⟨hc, b, hb, hp⟩⟩
    · exact ⟨⟨he.1, Or.inr hp⟩, Or.inr ⟨hp, b, hb, hc⟩⟩
  have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
  omega

/-- The bonds of `cutSubmolecule M S` are precisely the internal bonds with both endpoints in `S`.
-/
theorem cutSubmolecule_bonds [DecidableEq α] [DecidableEq β] (M : Molecule α β) (S : Finset α) :
    (M.cutSubmolecule S).bonds =
      M.bonds.filter (fun e ↦
        (∃ c ∈ S, M.edgeChild e = some c) ∧ (∃ p ∈ S, M.edgeParent e = some p)) := by
  ext e
  simp only [mem_bonds_iff, isBond_def, Finset.mem_filter, cutSubmolecule, restrictAtoms,
    optKeep_isSome_iff, Finset.mem_inter]
  constructor
  · rintro ⟨⟨heM, _⟩, ⟨c, ⟨_, hcS⟩, hce⟩, ⟨p, ⟨_, hpS⟩, hpe⟩⟩
    exact ⟨⟨heM, by simp [hce], by simp [hpe]⟩, ⟨c, hcS, hce⟩, ⟨p, hpS, hpe⟩⟩
  · rintro ⟨⟨heM, hc, hp⟩, ⟨c, hcS, hce⟩, ⟨p, hpS, hpe⟩⟩
    have hcM := M.edgeChild_mem e heM c hce
    have hpM := M.edgeParent_mem e heM p hpe
    refine ⟨⟨heM, by simp [heM, hce, hcM, hcS]⟩,
      ⟨c, ⟨hcM, hcS⟩, hce⟩, ⟨p, ⟨hpM, hpS⟩, hpe⟩⟩

/-- For any atom `a ∈ S ∩ M.atoms`, cutting `S` as free preserves the degree of `a` inside
`M.cutSubmolecule S`. -/
theorem cutSubmolecule_degree_eq [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) {S : Finset α} {a : α} (ha : a ∈ M.atoms ∩ S) :
    (M.cutSubmolecule S).degree a = M.degree a := by
  have haM : a ∈ M.atoms := (Finset.mem_inter.mp ha).1
  have haS : a ∈ S := (Finset.mem_inter.mp ha).2
  have hinc : (M.cutSubmolecule S).incidentEdges a = M.incidentEdges a := by
    ext e
    simp only [mem_incidentEdges_iff, cutSubmolecule, restrictAtoms, Finset.mem_filter,
      optKeep_eq_some_iff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨heM, _⟩, ⟨hce, _⟩ | ⟨hpe, _⟩⟩
      · exact ⟨heM, Or.inl hce⟩
      · exact ⟨heM, Or.inr hpe⟩
    · rintro ⟨heM, hce | hpe⟩
      · exact ⟨⟨heM, by simp [heM, hce, haM, haS]⟩, Or.inl ⟨hce, haM, haS⟩⟩
      · exact ⟨⟨heM, by simp [heM, hpe, haM, haS]⟩, Or.inr ⟨hpe, haM, haS⟩⟩
  have hnf : (M.cutSubmolecule S).nonFixedIncidentEdges a = M.nonFixedIncidentEdges a := by
    ext e
    simp only [mem_nonFixedIncidentEdges_iff, hinc, mem_incidentEdges_iff]
    constructor
    · rintro ⟨⟨heM, hinc_e⟩, hfix⟩
      refine ⟨⟨heM, hinc_e⟩, ?_⟩
      by_cases hc : (M.edgeChild e).isSome ∧ (M.edgeParent e).isSome
      · exact M.bond_not_fixed e heM hc.1 hc.2
      · rcases hinc_e with hce | hpe
        · have hpe0 : M.edgeParent e = none := by
            cases hpe1 : M.edgeParent e with
            | none => rfl
            | some b => exact False.elim (hc ⟨by simp [hce], by simp [hpe1]⟩)
          simpa [cutSubmolecule, restrictAtoms, hce, hpe0, haM, haS] using hfix
        · have hce0 : M.edgeChild e = none := by
            cases hce1 : M.edgeChild e with
            | none => rfl
            | some b => exact False.elim (hc ⟨by simp [hce1], by simp [hpe]⟩)
          simpa [cutSubmolecule, restrictAtoms, hce0, hpe, haM, haS] using hfix
    · rintro ⟨⟨heM, hinc_e⟩, hfixM⟩
      refine ⟨⟨heM, hinc_e⟩, ?_⟩
      simp only [cutSubmolecule, restrictAtoms]
      split_ifs <;> simp [hfixM]
  rw [degree_def, degree_def, hnf]

@[simp]
theorem cutSubmolecule_edgeChild_eq_some_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutSubmolecule S).edgeChild e = some a ↔ M.edgeChild e = some a ∧ a ∈ M.atoms ∩ S := by
  simp only [cutSubmolecule, restrictAtoms, optKeep_eq_some_iff]

@[simp]
theorem cutSubmolecule_edgeParent_eq_some_iff [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) (e : β) (a : α) :
    (M.cutSubmolecule S).edgeParent e = some a ↔ M.edgeParent e = some a ∧ a ∈ M.atoms ∩ S := by
  simp only [cutSubmolecule, restrictAtoms, optKeep_eq_some_iff]

/-- Cutting `S` out of `M` restricts `M.bondGraph` to vertex deletion `deleteVerts S`. -/
theorem cutAtoms_bondGraph_eq_deleteVerts [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).bondGraph = M.bondGraph.deleteVerts (S : Set α) := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [vertexSet_bondGraph, cutAtoms_atoms, Graph.vertexSet_deleteVerts, vertexSet_bondGraph,
      Finset.coe_sdiff]
  · rw [bondGraph_isLink_iff, Graph.deleteVerts_isLink, bondGraph_isLink_iff]
    constructor
    · rintro ⟨he, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩
      · obtain ⟨hcM, hx⟩ := (M.cutAtoms_edgeChild_eq_some_iff S e x).mp hc
        obtain ⟨hpM, hy⟩ := (M.cutAtoms_edgeParent_eq_some_iff S e y).mp hp
        have heM : e ∈ M.edges := by
          have hmem : e ∈ (M.cutAtoms S).incidentEdges x :=
            mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
          rw [M.cutAtoms_incidentEdges hx, mem_incidentEdges_iff] at hmem
          exact hmem.1
        exact ⟨⟨heM, Or.inl ⟨hcM, hpM⟩⟩, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
      · obtain ⟨hcM, hy⟩ := (M.cutAtoms_edgeChild_eq_some_iff S e y).mp hc
        obtain ⟨hpM, hx⟩ := (M.cutAtoms_edgeParent_eq_some_iff S e x).mp hp
        have heM : e ∈ M.edges := by
          have hmem : e ∈ (M.cutAtoms S).incidentEdges y :=
            mem_incidentEdges_iff.mpr ⟨he, Or.inl hc⟩
          rw [M.cutAtoms_incidentEdges hy, mem_incidentEdges_iff] at hmem
          exact hmem.1
        exact ⟨⟨heM, Or.inr ⟨hcM, hpM⟩⟩, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
    · rintro ⟨⟨heM, ⟨hcM, hpM⟩ | ⟨hcM, hpM⟩⟩, hxS, hyS⟩
      · have hx : x ∈ M.atoms \ S := Finset.mem_sdiff.mpr ⟨M.edgeChild_mem e heM x hcM, hxS⟩
        have hy : y ∈ M.atoms \ S := Finset.mem_sdiff.mpr ⟨M.edgeParent_mem e heM y hpM, hyS⟩
        have he' : e ∈ (M.cutAtoms S).edges := by
          have hmem : e ∈ (M.cutAtoms S).incidentEdges x := by
            rw [M.cutAtoms_incidentEdges hx, mem_incidentEdges_iff]; exact ⟨heM, Or.inl hcM⟩
          exact (mem_incidentEdges_iff.mp hmem).1
        exact ⟨he', Or.inl ⟨(M.cutAtoms_edgeChild_eq_some_iff S e x).mpr ⟨hcM, hx⟩,
          (M.cutAtoms_edgeParent_eq_some_iff S e y).mpr ⟨hpM, hy⟩⟩⟩
      · have hy : y ∈ M.atoms \ S := Finset.mem_sdiff.mpr ⟨M.edgeChild_mem e heM y hcM, hyS⟩
        have hx : x ∈ M.atoms \ S := Finset.mem_sdiff.mpr ⟨M.edgeParent_mem e heM x hpM, hxS⟩
        have he' : e ∈ (M.cutAtoms S).edges := by
          have hmem : e ∈ (M.cutAtoms S).incidentEdges y := by
            rw [M.cutAtoms_incidentEdges hy, mem_incidentEdges_iff]; exact ⟨heM, Or.inl hcM⟩
          exact (mem_incidentEdges_iff.mp hmem).1
        exact ⟨he', Or.inr ⟨(M.cutAtoms_edgeChild_eq_some_iff S e y).mpr ⟨hcM, hy⟩,
          (M.cutAtoms_edgeParent_eq_some_iff S e x).mpr ⟨hpM, hx⟩⟩⟩

/-- The bond multigraph of `M.cutSubmolecule S` equals `M.bondGraph.induce (M.atoms ∩ S)`. -/
theorem cutSubmolecule_bondGraph_eq_induce [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (S : Finset α) :
    (M.cutSubmolecule S).bondGraph = M.bondGraph.induce ((M.atoms ∩ S : Finset α) : Set α) := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [vertexSet_bondGraph, cutSubmolecule_atoms, Graph.vertexSet_induce]
  · rw [bondGraph_isLink_iff, Graph.induce_isLink, bondGraph_isLink_iff]
    constructor
    · rintro ⟨he, ⟨hc, hp⟩ | ⟨hc, hp⟩⟩
      · obtain ⟨hcM, hx⟩ := (M.cutSubmolecule_edgeChild_eq_some_iff S e x).mp hc
        obtain ⟨hpM, hy⟩ := (M.cutSubmolecule_edgeParent_eq_some_iff S e y).mp hp
        have heM : e ∈ M.edges := by
          have hbe : e ∈ (M.cutSubmolecule S).bonds :=
            mem_bonds_iff.mpr ⟨he, by simp [hc], by simp [hp]⟩
          rw [M.cutSubmolecule_bonds S, Finset.mem_filter, mem_bonds_iff] at hbe
          exact hbe.1.1
        exact ⟨⟨heM, Or.inl ⟨hcM, hpM⟩⟩, hx, hy⟩
      · obtain ⟨hcM, hy⟩ := (M.cutSubmolecule_edgeChild_eq_some_iff S e y).mp hc
        obtain ⟨hpM, hx⟩ := (M.cutSubmolecule_edgeParent_eq_some_iff S e x).mp hp
        have heM : e ∈ M.edges := by
          have hbe : e ∈ (M.cutSubmolecule S).bonds :=
            mem_bonds_iff.mpr ⟨he, by simp [hc], by simp [hp]⟩
          rw [M.cutSubmolecule_bonds S, Finset.mem_filter, mem_bonds_iff] at hbe
          exact hbe.1.1
        exact ⟨⟨heM, Or.inr ⟨hcM, hpM⟩⟩, hx, hy⟩
    · rintro ⟨⟨heM, ⟨hcM, hpM⟩ | ⟨hcM, hpM⟩⟩, hx, hy⟩
      · have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
        have hyS : y ∈ S := (Finset.mem_inter.mp hy).2
        have hbe : e ∈ (M.cutSubmolecule S).bonds := by
          rw [M.cutSubmolecule_bonds S, Finset.mem_filter, mem_bonds_iff]
          exact ⟨⟨heM, by simp [hcM], by simp [hpM]⟩, ⟨x, hxS, hcM⟩, ⟨y, hyS, hpM⟩⟩
        exact ⟨(mem_bonds_iff.mp hbe).1,
          Or.inl ⟨(M.cutSubmolecule_edgeChild_eq_some_iff S e x).mpr ⟨hcM, hx⟩,
            (M.cutSubmolecule_edgeParent_eq_some_iff S e y).mpr ⟨hpM, hy⟩⟩⟩
      · have hyS : y ∈ S := (Finset.mem_inter.mp hy).2
        have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
        have hbe : e ∈ (M.cutSubmolecule S).bonds := by
          rw [M.cutSubmolecule_bonds S, Finset.mem_filter, mem_bonds_iff]
          exact ⟨⟨heM, by simp [hcM], by simp [hpM]⟩, ⟨y, hyS, hcM⟩, ⟨x, hxS, hpM⟩⟩
        exact ⟨(mem_bonds_iff.mp hbe).1,
          Or.inr ⟨(M.cutSubmolecule_edgeChild_eq_some_iff S e y).mpr ⟨hcM, hy⟩,
            (M.cutSubmolecule_edgeParent_eq_some_iff S e x).mpr ⟨hpM, hx⟩⟩⟩

end CutAtoms

/-! ### Non-vacuity witness: `Figure \ref{fig:moleculeexample}` -/

section ExampleTwoAtomMolecule

/-- Vertex labels for the two-atom molecule of `Figure \ref{fig:moleculeexample}`. -/
inductive TwoAtomVertex
  | d
  | u
  deriving DecidableEq

/-- Edge labels for the seven edges of `Figure \ref{fig:moleculeexample}`. -/
inductive TwoAtomEdge
  | e0Minus
  | e1Minus
  | e2Minus
  | e0Plus
  | e1Plus
  | e2Plus
  | b
  deriving DecidableEq

/-- Child incidence function for `exampleTwoAtomMolecule`. -/
@[expose] def twoAtomChild : TwoAtomEdge → Option TwoAtomVertex
  | .e0Minus => none
  | .e1Minus => none
  | .e2Minus => none
  | .e0Plus => some .u
  | .e1Plus => some .d
  | .e2Plus => some .u
  | .b => some .d

/-- Parent incidence function for `exampleTwoAtomMolecule`. -/
@[expose] def twoAtomParent : TwoAtomEdge → Option TwoAtomVertex
  | .e0Minus => some .d
  | .e1Minus => some .d
  | .e2Minus => some .u
  | .e0Plus => none
  | .e1Plus => none
  | .e2Plus => none
  | .b => some .u

/-- Explicit formalization of the two-atom, two-layer molecule of `Figure \ref{fig:moleculeexample}`
(`main.tex` lines 1415–1473), with three particle lines `p₀ = [e₀⁻, b, e₀⁺]`, `p₁ = [e₁⁻, e₁⁺]`,
and `p₂ = [e₂⁻, e₂⁺]`, all free ends, and `ℒ = ∅`. -/
@[expose] def exampleTwoAtomMolecule : Molecule TwoAtomVertex TwoAtomEdge where
  atoms := {.d, .u}
  edges := {.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus, .e2Plus, .b}
  minLayer := 1
  maxLayer := 2
  minLayer_le_maxLayer := by decide
  layer v := match v with | .d => 1 | .u => 2
  layer_mem_Icc a _ := by cases a <;> decide
  edgeChild := twoAtomChild
  edgeParent := twoAtomParent
  edgeFixed _ := false
  edgeChild_mem e _ a ha := by cases e <;> simp_all [twoAtomChild]
  edgeParent_mem e _ a ha := by cases e <;> simp_all [twoAtomParent]
  bond_not_fixed _ _ _ _ := rfl
  emptyEnd_free _ _ _ _ := rfl
  ncard_topEdges a _ := by
    have hset : ({e | e ∈ (({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus,
        .e2Plus, .b} : Finset TwoAtomEdge) : Set TwoAtomEdge) ∧
          twoAtomChild e = some a} : Set TwoAtomEdge) =
        ((({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus, .e2Plus, .b} :
          Finset TwoAtomEdge).filter (fun e ↦ twoAtomChild e = some a)) :
          Finset TwoAtomEdge) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset]
    cases a <;> decide
  ncard_bottomEdges a _ := by
    have hset : ({e | e ∈ (({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus,
        .e2Plus, .b} : Finset TwoAtomEdge) : Set TwoAtomEdge) ∧
          twoAtomParent e = some a} : Set TwoAtomEdge) =
        ((({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus, .e2Plus, .b} :
          Finset TwoAtomEdge).filter (fun e ↦ twoAtomParent e = some a)) :
          Finset TwoAtomEdge) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset]
    cases a <;> decide
  parentDigraph_isAcyclic v hv := by
    have hstep : ∀ x y, (∃ e ∈ ({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus,
        .e2Plus, .b} : Finset TwoAtomEdge), twoAtomChild e = some x ∧ twoAtomParent e = some y) →
        x = .d ∧ y = .u := by
      intro x y ⟨e, _, hc, hp⟩
      cases e <;> simp_all [twoAtomChild, twoAtomParent]
    have htr : ∀ x y, TransGen (fun x y ↦ x ∈ ({TwoAtomVertex.d, .u} : Finset TwoAtomVertex) ∧
        y ∈ ({TwoAtomVertex.d, .u} : Finset TwoAtomVertex) ∧
        ∃ e ∈ ({TwoAtomEdge.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus,
          .e2Plus, .b} : Finset TwoAtomEdge), twoAtomChild e = some x ∧ twoAtomParent e = some y)
        x y → x = .d ∧ y = .u := by
      intro x y h
      induction h with
      | single h1 => exact hstep _ _ h1.2.2
      | tail _ h1 ih =>
        have h2 := hstep _ _ h1.2.2
        rw [ih.2] at h2
        exact absurd h2.1 (by decide)
    obtain ⟨h1, h2⟩ := htr v v hv
    exact absurd (h1.symm.trans h2) (by decide)
  layer_le_of_bond e _ c p hc hp := by
    cases e <;> simp only [twoAtomChild, twoAtomParent, reduceCtorEq] at hc hp
    cases hc; cases hp; decide
  particleLines :=
    {⟨[.e0Minus, .b, .e0Plus], 1, 2⟩,
     ⟨[.e1Minus, .e1Plus], 1, 1⟩,
     ⟨[.e2Minus, .e2Plus], 2, 2⟩}
  particleLines_valid p hp := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨by decide, by decide, ⟨by decide, Or.inr ⟨by decide, by decide, ?_, by decide⟩⟩,
        by decide, by decide, by decide, fun a _ ↦ ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨⟨.d, rfl, rfl⟩,
          List.isChain_cons_cons.mpr ⟨⟨.u, rfl, rfl⟩, List.isChain_singleton _⟩⟩
      · cases a <;> decide
    · refine ⟨by decide, by decide, ⟨by decide, Or.inr ⟨by decide, by decide, ?_, by decide⟩⟩,
        by decide, by decide, by decide, fun a ha ↦ ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨⟨.d, rfl, rfl⟩, List.isChain_singleton _⟩
      · obtain ⟨e, he, hinc⟩ := ha
        fin_cases he <;>
          simp only [twoAtomChild, twoAtomParent, Option.some.injEq, reduceCtorEq,
            or_false, false_or] at hinc <;>
          subst hinc <;> decide
    · refine ⟨by decide, by decide, ⟨by decide, Or.inr ⟨by decide, by decide, ?_, by decide⟩⟩,
        by decide, by decide, by decide, fun a ha ↦ ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨⟨.u, rfl, rfl⟩, List.isChain_singleton _⟩
      · obtain ⟨e, he, hinc⟩ := ha
        fin_cases he <;>
          simp only [twoAtomChild, twoAtomParent, Option.some.injEq, reduceCtorEq,
            or_false, false_or] at hinc <;>
          subst hinc <;> decide
  edge_mem_unique_particleLine e he := by
    fin_cases he <;>
      (first
        | refine ⟨⟨[.e0Minus, .b, .e0Plus], 1, 2⟩, ⟨by decide, by decide⟩, fun q ⟨hqP, hqe⟩ ↦ ?_⟩
        | refine ⟨⟨[.e1Minus, .e1Plus], 1, 1⟩, ⟨by decide, by decide⟩, fun q ⟨hqP, hqe⟩ ↦ ?_⟩
        | refine ⟨⟨[.e2Minus, .e2Plus], 2, 2⟩, ⟨by decide, by decide⟩, fun q ⟨hqP, hqe⟩ ↦ ?_⟩) <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hqP
       rcases hqP with rfl | rfl | rfl <;> first | rfl | (exfalso; revert hqe; decide))
  initialLinks := ∅
  initialLinks_valid _ h := by simp at h

theorem exampleTwoAtomMolecule_atoms :
    exampleTwoAtomMolecule.atoms = {.d, .u} := rfl

theorem exampleTwoAtomMolecule_edges :
    exampleTwoAtomMolecule.edges =
      {.e0Minus, .e1Minus, .e2Minus, .e0Plus, .e1Plus, .e2Plus, .b} := rfl

theorem exampleTwoAtomMolecule_edgeChild :
    exampleTwoAtomMolecule.edgeChild = twoAtomChild := rfl

theorem exampleTwoAtomMolecule_edgeParent :
    exampleTwoAtomMolecule.edgeParent = twoAtomParent := rfl

theorem exampleTwoAtomMolecule_edgeFixed (e : TwoAtomEdge) :
    exampleTwoAtomMolecule.edgeFixed e = false := rfl

theorem exampleTwoAtomMolecule_connected : exampleTwoAtomMolecule.bondGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨.d, by simp [vertexSet_bondGraph, exampleTwoAtomMolecule_atoms]⟩, fun x y hx hy ↦ ?_⟩
  have hadj : exampleTwoAtomMolecule.bondGraph.IsLink .b .d .u :=
    ⟨by simp [exampleTwoAtomMolecule_edges],
      Or.inl ⟨rfl, rfl⟩⟩
  cases x <;> cases y
  · exact .refl hx
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact .refl hy

theorem exampleTwoAtomMolecule_degree_d : exampleTwoAtomMolecule.degree .d = 4 := by
  have hnf : exampleTwoAtomMolecule.nonFixedIncidentEdges .d =
      {.e0Minus, .e1Minus, .e1Plus, .b} := by
    ext e
    simp only [mem_nonFixedIncidentEdges_iff, mem_incidentEdges_iff,
      exampleTwoAtomMolecule_edges, exampleTwoAtomMolecule_edgeChild,
      exampleTwoAtomMolecule_edgeParent, exampleTwoAtomMolecule_edgeFixed]
    cases e <;> decide
  rw [degree_def, hnf]; decide

theorem exampleTwoAtomMolecule_degree_u : exampleTwoAtomMolecule.degree .u = 4 := by
  have hnf : exampleTwoAtomMolecule.nonFixedIncidentEdges .u =
      {.e2Minus, .e0Plus, .e2Plus, .b} := by
    ext e
    simp only [mem_nonFixedIncidentEdges_iff, mem_incidentEdges_iff,
      exampleTwoAtomMolecule_edges, exampleTwoAtomMolecule_edgeChild,
      exampleTwoAtomMolecule_edgeParent, exampleTwoAtomMolecule_edgeFixed]
    cases e <;> decide
  rw [degree_def, hnf]; decide

/-- Cutting `u` in `exampleTwoAtomMolecule` turns `b` into a top fixed end at `d`, lowering
`d`'s degree from `4` to `3`. -/
theorem exampleTwoAtomMolecule_cut_u_degree_d :
    (exampleTwoAtomMolecule.cutAtoms {.u}).degree .d = 3 := by
  have ha : .d ∈ exampleTwoAtomMolecule.atoms \ ({.u} : Finset TwoAtomVertex) := by
    simp [exampleTwoAtomMolecule_atoms]
  have h := exampleTwoAtomMolecule.cutAtoms_degree_add_card_crossBonds (S := {.u}) (a := .d) ha
  have hfilt : (exampleTwoAtomMolecule.incidentEdges .d).filter (fun e ↦
      (exampleTwoAtomMolecule.edgeChild e = some .d ∧ ∃ b ∈ ({.u} : Finset TwoAtomVertex),
        exampleTwoAtomMolecule.edgeParent e = some b) ∨
      (exampleTwoAtomMolecule.edgeParent e = some .d ∧ ∃ b ∈ ({.u} : Finset TwoAtomVertex),
        exampleTwoAtomMolecule.edgeChild e = some b)) = {.b} := by
    ext e
    cases e <;> simp [exampleTwoAtomMolecule_edges, exampleTwoAtomMolecule_edgeChild,
      exampleTwoAtomMolecule_edgeParent, twoAtomChild, twoAtomParent]
  rw [hfilt, Finset.card_singleton, exampleTwoAtomMolecule_degree_d] at h
  omega

end ExampleTwoAtomMolecule

end Molecule

end Papers.arxiv_2609_38061
