module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.Defs

import Papers.arxiv_2602_23401.LinearTALNF
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# General Finite Linear CFG to TALNF Conversion (`O(|N| · totalRhsLength g)`)

This module establishes the sharp general repair for Lemma 3.1 (`lem:talnf`, `main.tex:289-342`)
of Alpay & Sarioglu (`arXiv:2602.23401`):

- `linear_to_talnf_general`: every finite linear CFG `g` admits an equivalent finite-nonterminal
  TALNF grammar `g'` with `numProductions g' ≤ 2 * Fintype.card g.NT * totalRhsLength g + 1`.
-/

namespace Papers.arxiv_2602_23401

public section

private theorem not_derivesIn_zero_nt_terminal_gen {T : Type*} {g : ContextFreeGrammar T}
    (A : g.NT) (w : List T) (h : DerivesIn g 0 [.nonterminal A] (w.map .terminal)) : False := by
  generalize hs : [Symbol.nonterminal A] = s at h
  generalize ht : w.map Symbol.terminal = t at h
  cases h
  rw [← hs] at ht
  cases w <;> simp at ht

private theorem derivesIn_succ_elim_gen {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g (m + 1) u v) :
    ∃ mid, g.Produces u mid ∧ DerivesIn g m mid v := by
  cases h with
  | head hp hr => exact ⟨_, hp, hr⟩

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (w : β → ℕ) :
    ∑ b ∈ s.biUnion f, w b ≤ ∑ a ∈ s, ∑ b ∈ f a, w b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := w)
    omega

private noncomputable def elimUnitEpsRules {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] : Finset (ContextFreeRule T g.NT) := by
  classical
  let nonEpsRules : Finset (ContextFreeRule T g.NT) :=
    (Finset.univ : Finset g.NT).biUnion fun A ↦
      g.rules.biUnion fun r ↦
        if g.Derives [.nonterminal A] [.nonterminal r.input] then
          match splitLinearRhs r.output with
          | .inl x => if x = [] then ∅ else {⟨A, r.output⟩}
          | .inr (x, B, y) =>
            if x = [] ∧ y = [] then ∅
            else if [] ∈ nonterminalLanguage g B then
              {⟨A, r.output⟩, ⟨A, (x ++ y).map .terminal⟩}
            else {⟨A, r.output⟩}
        else ∅
  exact if [] ∈ g.language then insert ⟨g.initial, []⟩ nonEpsRules else nonEpsRules

private noncomputable abbrev eliminateUnitEpsLinear {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := elimUnitEpsRules g

private theorem mem_eliminateUnitEpsLinear_rules {T : Type*} {g : ContextFreeGrammar T}
    [Fintype g.NT] (hlin : IsLinearCFG g) {r' : ContextFreeRule T g.NT} :
    r' ∈ (eliminateUnitEpsLinear g).rules ↔
      (r' = ⟨g.initial, []⟩ ∧ [] ∈ g.language) ∨
      (∃ r ∈ g.rules, g.Derives [.nonterminal r'.input] [.nonterminal r.input] ∧
        ((∃ x : List T, x ≠ [] ∧ r.output = x.map .terminal ∧ r'.output = r.output) ∨
         (∃ (x y : List T) (B : g.NT), (x ≠ [] ∨ y ≠ []) ∧
           r.output = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal ∧
           (r'.output = r.output ∨
             ([] ∈ nonterminalLanguage g B ∧ r'.output = (x ++ y).map .terminal))))) := by
  classical
  change r' ∈ elimUnitEpsRules g ↔ _
  unfold elimUnitEpsRules
  dsimp only
  have hnot_nil : ∀ r : ContextFreeRule T g.NT,
      r ∈ ((Finset.univ : Finset g.NT).biUnion fun A ↦
        g.rules.biUnion fun r0 ↦
          if g.Derives [.nonterminal A] [.nonterminal r0.input] then
            match splitLinearRhs r0.output with
            | .inl x => if x = [] then ∅ else {⟨A, r0.output⟩}
            | .inr (x, B, y) =>
              if x = [] ∧ y = [] then ∅
              else if [] ∈ nonterminalLanguage g B then
                {⟨A, r0.output⟩, ⟨A, (x ++ y).map .terminal⟩}
              else {⟨A, r0.output⟩}
          else ∅) ↔
      ∃ r0 ∈ g.rules, g.Derives [.nonterminal r.input] [.nonterminal r0.input] ∧
        ((∃ x : List T, x ≠ [] ∧ r0.output = x.map .terminal ∧ r.output = r0.output) ∨
         (∃ (x y : List T) (B : g.NT), (x ≠ [] ∨ y ≠ []) ∧
           r0.output = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal ∧
           (r.output = r0.output ∨
             ([] ∈ nonterminalLanguage g B ∧ r.output = (x ++ y).map .terminal)))) := by
    intro r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, r0, hr0, hmem⟩
      split_ifs at hmem with hder
      · have hsp := splitLinearRhs_spec (A := r0.input) (hlin.rule hr0)
        cases hs : splitLinearRhs r0.output with
        | inl x =>
          rw [hs] at hsp hmem
          dsimp only at hsp hmem
          split_ifs at hmem with hx
          · exact absurd hmem (Finset.notMem_empty _)
          · rw [Finset.mem_singleton] at hmem; subst hmem
            exact ⟨r0, hr0, hder, Or.inl ⟨x, hx, hsp, rfl⟩⟩
        | inr p =>
          rcases p with ⟨x, B, y⟩
          rw [hs] at hsp hmem
          dsimp only at hsp hmem
          split_ifs at hmem with hxy hnull
          · exact absurd hmem (Finset.notMem_empty _)
          · have hne : x ≠ [] ∨ y ≠ [] := by tauto
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact ⟨r0, hr0, hder, Or.inr ⟨x, y, B, hne, hsp, Or.inl rfl⟩⟩
            · exact ⟨r0, hr0, hder, Or.inr ⟨x, y, B, hne, hsp, Or.inr ⟨hnull, rfl⟩⟩⟩
          · have hne : x ≠ [] ∨ y ≠ [] := by tauto
            rw [Finset.mem_singleton] at hmem; subst hmem
            exact ⟨r0, hr0, hder, Or.inr ⟨x, y, B, hne, hsp, Or.inl rfl⟩⟩
      · exact absurd hmem (Finset.notMem_empty _)
    · rintro ⟨r0, hr0, hder, hcase⟩
      refine ⟨r.input, r0, hr0, ?_⟩
      simp only [hder, ↓reduceIte]
      have hsp := splitLinearRhs_spec (A := r0.input) (hlin.rule hr0)
      cases hs : splitLinearRhs r0.output with
      | inl x =>
        rw [hs] at hsp; dsimp only at hsp
        rcases hcase with ⟨x', hx', hout, hreq⟩ | ⟨x', y', B', -, hout, -⟩
        · have hx_eq : x = x' :=
            List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) (hsp.symm.trans hout)
          subst hx_eq
          simp only [hx', ↓reduceIte, Finset.mem_singleton]
          rcases r with ⟨inp, out⟩; dsimp only at hreq; subst hreq; rfl
        · exfalso
          have hnt : Symbol.nonterminal B' ∈ x.map (Symbol.terminal (N := g.NT)) := by
            rw [← hsp, hout]; simp
          rcases List.mem_map.mp hnt with ⟨_, _, h⟩; cases h
      | inr p =>
        rcases p with ⟨x, B, y⟩
        rw [hs] at hsp; dsimp only at hsp
        rcases hcase with ⟨x', -, hout, -⟩ | ⟨x', y', B', hne, hout, hreq⟩
        · exfalso
          have hnt : Symbol.nonterminal B ∈ x'.map (Symbol.terminal (N := g.NT)) := by
            rw [← hout, hsp]; simp
          rcases List.mem_map.mp hnt with ⟨_, _, h⟩; cases h
        · have heq_parts : x = x' ∧ B = B' ∧ y = y' := by
            have heq := hsp.symm.trans hout
            have hidx : ∀ (u₁ u₂ : List T) (X₁ X₂ : g.NT) (v₁ v₂ : List T),
                u₁.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal X₁] ++
                  v₁.map Symbol.terminal =
                u₂.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal X₂] ++
                  v₂.map Symbol.terminal →
                u₁ = u₂ ∧ X₁ = X₂ ∧ v₁ = v₂ := by
              intro u₁
              induction u₁ with
              | nil =>
                intro u₂ X₁ X₂ v₁ v₂ h
                cases u₂ with
                | nil =>
                  simp only [List.map_nil, List.nil_append, List.singleton_append,
                    List.cons.injEq, Symbol.nonterminal.injEq] at h
                  exact ⟨rfl, h.1, List.map_injective_iff.mpr
                    (fun _ _ h ↦ Symbol.terminal.inj h) h.2⟩
                | cons _ _ => simp at h
              | cons a u₁' ih =>
                intro u₂ X₁ X₂ v₁ v₂ h
                cases u₂ with
                | nil => simp at h
                | cons b u₂' =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq,
                    Symbol.terminal.injEq] at h
                  obtain ⟨rfl, hrest⟩ := h
                  obtain ⟨rfl, rfl, rfl⟩ := ih u₂' X₁ X₂ v₁ v₂ hrest
                  exact ⟨rfl, rfl, rfl⟩
            exact hidx x x' B B' y y' heq
          rcases heq_parts with ⟨rfl, rfl, rfl⟩
          have hnotboth : ¬ (x = [] ∧ y = []) := by tauto
          simp only [hnotboth, ↓reduceIte]
          rcases hreq with hreq | ⟨hnull, hreq⟩
          · split_ifs
            · rcases r with ⟨inp, out⟩; dsimp only at hreq; subst hreq
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_singleton.mpr (by
                rcases r with ⟨inp, out⟩; dsimp only at hreq; subst hreq; rfl)
          · simp only [hnull, ↓reduceIte]
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_singleton]
            rcases r with ⟨inp, out⟩; dsimp only at hreq; subst hreq; rfl
  split_ifs with hl
  · rw [Finset.mem_insert, hnot_nil]
    constructor
    · rintro (rfl | h)
      · exact Or.inl ⟨rfl, hl⟩
      · exact Or.inr h
    · rintro (⟨rfl, -⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr h
  · rw [hnot_nil]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨-, hnil⟩ | h)
      · exact absurd hnil hl
      · exact h

private theorem eliminateUnitEpsLinear_props {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] (hlin : IsLinearCFG g) :
    IsLinearCFG (eliminateUnitEpsLinear g) ∧
    (∀ r ∈ (eliminateUnitEpsLinear g).rules, ∀ B : g.NT, r.output ≠ [.nonterminal B]) ∧
    (∀ r ∈ (eliminateUnitEpsLinear g).rules, r.output = [] → r.input = g.initial) ∧
    (eliminateUnitEpsLinear g).language = g.language ∧
    totalRhsLength (eliminateUnitEpsLinear g) ≤ 2 * Fintype.card g.NT * totalRhsLength g := by
  classical
  have hlin' : IsLinearCFG (eliminateUnitEpsLinear g) := by
    rw [isLinearCFG_iff]
    intro r' hr'
    rw [isLinearRule_iff]
    rcases (mem_eliminateUnitEpsLinear_rules hlin).mp hr' with
      ⟨rfl, -⟩ | ⟨r, -, -, ⟨x, -, hout, hreq⟩ | ⟨x, y, B, -, hout, hreq | ⟨-, hreq⟩⟩⟩
    · exact Or.inl ⟨[], rfl⟩
    · exact Or.inl ⟨x, hreq.trans hout⟩
    · exact Or.inr ⟨x, y, B, hreq.trans hout⟩
    · exact Or.inl ⟨x ++ y, hreq⟩
  have hunit' : ∀ r' ∈ (eliminateUnitEpsLinear g).rules, ∀ B : g.NT,
      r'.output ≠ [.nonterminal B] := by
    intro r' hr' B' hEq
    rcases (mem_eliminateUnitEpsLinear_rules hlin).mp hr' with
      ⟨rfl, -⟩ | ⟨r, -, -, ⟨x, -, hout, hreq⟩ | ⟨x, y, B, hne, hout, hreq | ⟨-, hreq⟩⟩⟩
    · cases hEq
    · have h1 : [Symbol.nonterminal B'] = x.map .terminal := hEq.symm.trans (hreq.trans hout)
      cases x <;> simp at h1
    · have h1 : [Symbol.nonterminal B'] =
          x.map .terminal ++ [.nonterminal B] ++ y.map .terminal :=
        hEq.symm.trans (hreq.trans hout)
      have hlen := congrArg List.length h1
      simp at hlen
      rcases hne with hx | hy
      · have : x.length ≠ 0 := fun h ↦ hx (List.eq_nil_of_length_eq_zero h)
        omega
      · have : y.length ≠ 0 := fun h ↦ hy (List.eq_nil_of_length_eq_zero h)
        omega
    · have h1 : [Symbol.nonterminal B'] = (x ++ y).map .terminal := hEq.symm.trans hreq
      have hmem : Symbol.nonterminal B' ∈ (x ++ y).map (Symbol.terminal (N := g.NT)) := by
        rw [← h1]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, hc⟩; cases hc
  have heps' : ∀ r' ∈ (eliminateUnitEpsLinear g).rules, r'.output = [] → r'.input = g.initial := by
    intro r' hr' hEq
    rcases (mem_eliminateUnitEpsLinear_rules hlin).mp hr' with
      ⟨rfl, -⟩ | ⟨r, -, -, ⟨x, hx, hout, hreq⟩ | ⟨x, y, B, hne, hout, hreq | ⟨-, hreq⟩⟩⟩
    · rfl
    · have h1 : x.map (Symbol.terminal (N := g.NT)) = [] := hout.symm.trans (hreq.symm.trans hEq)
      exact absurd (List.map_eq_nil_iff.mp h1) hx
    · have h1 : x.map (Symbol.terminal (N := g.NT)) ++ [Symbol.nonterminal B] ++
          y.map Symbol.terminal = [] := hout.symm.trans (hreq.symm.trans hEq)
      have := congrArg List.length h1; simp at this
    · have h1 : (x ++ y).map (Symbol.terminal (N := g.NT)) = [] := hreq.symm.trans hEq
      have h2 := List.map_eq_nil_iff.mp h1
      have h3 := List.append_eq_nil_iff.mp h2
      tauto
  have hsound_rule : ∀ r' ∈ (eliminateUnitEpsLinear g).rules,
      g.Derives [.nonterminal r'.input] r'.output := by
    intro r' hr'
    rcases (mem_eliminateUnitEpsLinear_rules hlin).mp hr' with
      ⟨rfl, hnil⟩ | ⟨r, hr, hder, ⟨x, -, hout, hreq⟩ | ⟨x, y, B, -, hout, hreq | ⟨hnull, hreq⟩⟩⟩
    · rw [ContextFreeGrammar.mem_language_iff] at hnil; exact hnil
    · have hp : g.Produces [.nonterminal r.input] r'.output :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, rfl, hreq⟩
      exact hder.trans (ContextFreeGrammar.Produces.single hp)
    · have hp : g.Produces [.nonterminal r.input] r'.output :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, rfl, hreq⟩
      exact hder.trans (ContextFreeGrammar.Produces.single hp)
    · have hp : g.Produces [.nonterminal r.input]
          (x.map .terminal ++ [.nonterminal B] ++ y.map .terminal) :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, rfl, hout.symm⟩
      have hB : g.Derives [.nonterminal B] [] := (mem_nonterminalLanguage_iff g B []).mp hnull
      have h1 := ContextFreeGrammar.Derives.append
        (ContextFreeGrammar.Derives.append
          (ContextFreeGrammar.Derives.refl (g := g) (x.map .terminal)) hB)
        (ContextFreeGrammar.Derives.refl (g := g) (y.map .terminal))
      rw [hreq, List.map_append]
      exact hder.trans (hp.trans_derives (by simpa [List.append_assoc] using h1))
  have hsound : ∀ {u v : List (Symbol T g.NT)},
      (eliminateUnitEpsLinear g).Derives u v → g.Derives u v := by
    intro u v hd
    induction hd with
    | refl => exact .refl _
    | @tail b c _ hp ih =>
      apply ih.trans
      obtain ⟨r', hr', hrw⟩ := hp
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      exact ContextFreeGrammar.Derives.append
        (ContextFreeGrammar.Derives.append
          (ContextFreeGrammar.Derives.refl (g := g) p) (hsound_rule r' hr'))
        (ContextFreeGrammar.Derives.refl (g := g) q)
  have hcompl_ne : ∀ (k : ℕ) (A : g.NT) (w : List T), w ≠ [] →
      DerivesIn g k [.nonterminal A] (w.map .terminal) →
      (eliminateUnitEpsLinear g).Derives [.nonterminal A] (w.map .terminal) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A w hw hder
      cases k with
      | zero => exact absurd hder (not_derivesIn_zero_nt_terminal_gen A w)
      | succ k' =>
        obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim_gen hder
        obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
        subst hin hout
        rcases (isLinearRule_iff r).mp (hlin.rule hr) with ⟨x, hrout⟩ | ⟨x, y, B, hrout⟩
        · rw [hrout] at hrest
          have hmap :=
            (ContextFreeGrammar.derives_map_terminal_iff (w := x)).mp hrest.to_derives
          have hwx : w = x :=
            List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
          subst hwx
          have hr' : ⟨r.input, r.output⟩ ∈ (eliminateUnitEpsLinear g).rules :=
            (mem_eliminateUnitEpsLinear_rules hlin).mpr
              (Or.inr ⟨r, hr, .refl _, Or.inl ⟨w, hw, hrout, rfl⟩⟩)
          rw [← hrout]
          exact ContextFreeGrammar.Produces.single
            (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
        · by_cases hxy : x = [] ∧ y = []
          · rcases hxy with ⟨rfl, rfl⟩
            simp only [List.map_nil, List.nil_append, List.append_nil] at hrout
            rw [hrout] at hrest
            have hB := ih k' (by omega) B w hw hrest
            obtain ⟨m, hm⟩ := DerivesIn.of_derives hB
            cases m with
            | zero =>
              exact absurd hm (not_derivesIn_zero_nt_terminal_gen
                (g := eliminateUnitEpsLinear g) B w)
            | succ m' =>
              obtain ⟨mid', hp', hrest'⟩ := derivesIn_succ_elim_gen hm
              obtain ⟨r1, hr1, hin1, hout1⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp'
              subst hin1 hout1
              have hAB : g.Derives [.nonterminal r.input] [.nonterminal r1.input] :=
                ContextFreeGrammar.Produces.single
                  (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r, hr, rfl, hrout.symm⟩)
              have hr1_ne : r1.output ≠ [] := by
                intro h0
                rw [h0] at hrest'
                have hmap :=
                  (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest'.to_derives
                exact hw (List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap)
              rcases (mem_eliminateUnitEpsLinear_rules hlin).mp hr1 with
                ⟨heq1, -⟩ | ⟨r0, hr0, hder0, hcase0⟩
              · exfalso; exact hr1_ne (by rw [heq1])
              · have hrA : ⟨r.input, r1.output⟩ ∈ (eliminateUnitEpsLinear g).rules :=
                  (mem_eliminateUnitEpsLinear_rules hlin).mpr
                    (Or.inr ⟨r0, hr0, hAB.trans hder0, hcase0⟩)
                have hpA : (eliminateUnitEpsLinear g).Produces [.nonterminal r.input] r1.output :=
                  ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hrA, rfl, rfl⟩
                exact hpA.trans_derives hrest'.to_derives
          · have hne : x ≠ [] ∨ y ≠ [] := by tauto
            rw [hrout] at hrest
            obtain ⟨k₁, k₂, s₁, s₂, hsum1, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest
            obtain ⟨k₁₁, k₁₂, s₁₁, s₁₂, hsum2, hs₁₁, hs₁₂, h11⟩ := DerivesIn.append_split hs₁
            obtain ⟨w₁, w₂, htr1, rfl, rfl⟩ := List.map_eq_append_iff.mp h12
            obtain ⟨w₁₁, w₁₂, htr2, rfl, rfl⟩ := List.map_eq_append_iff.mp h11
            have hx_eq : w₁₁ = x :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h)
                ((ContextFreeGrammar.derives_map_terminal_iff (w := x)).mp hs₁₁.to_derives)
            have hy_eq : w₂ = y :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h)
                ((ContextFreeGrammar.derives_map_terminal_iff (w := y)).mp hs₂.to_derives)
            rw [hx_eq] at htr2
            rw [hy_eq] at htr1
            by_cases hu : w₁₂ = []
            · subst hu
              have hnull : [] ∈ nonterminalLanguage g B :=
                (mem_nonterminalLanguage_iff g B []).mpr hs₁₂.to_derives
              have hr' : ⟨r.input, (x ++ y).map .terminal⟩ ∈ (eliminateUnitEpsLinear g).rules :=
                (mem_eliminateUnitEpsLinear_rules hlin).mpr
                  (Or.inr ⟨r, hr, .refl _, Or.inr ⟨x, y, B, hne, hrout, Or.inr ⟨hnull, rfl⟩⟩⟩)
              rw [htr1, htr2, List.append_nil]
              exact ContextFreeGrammar.Produces.single
                (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
            · have hB := ih k₁₂ (by omega) B w₁₂ hu hs₁₂
              have hr' : ⟨r.input, r.output⟩ ∈ (eliminateUnitEpsLinear g).rules :=
                (mem_eliminateUnitEpsLinear_rules hlin).mpr
                  (Or.inr ⟨r, hr, .refl _, Or.inr ⟨x, y, B, hne, hrout, Or.inl rfl⟩⟩)
              have hp' : (eliminateUnitEpsLinear g).Produces [.nonterminal r.input]
                  (x.map .terminal ++ [.nonterminal B] ++ y.map .terminal) :=
                ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, hrout.symm⟩
              rw [htr1, htr2, List.map_append, List.map_append]
              exact hp'.trans_derives (ContextFreeGrammar.Derives.append
                (ContextFreeGrammar.Derives.append (.refl _) hB) (.refl _))
  have hlang : (eliminateUnitEpsLinear g).language = g.language := by
    ext w
    constructor
    · intro h
      rw [ContextFreeGrammar.mem_language_iff] at h ⊢
      exact hsound h
    · intro h
      by_cases hw : w = []
      · subst hw
        have hr' : ⟨g.initial, []⟩ ∈ (eliminateUnitEpsLinear g).rules :=
          (mem_eliminateUnitEpsLinear_rules hlin).mpr (Or.inl ⟨rfl, h⟩)
        rw [ContextFreeGrammar.mem_language_iff]
        exact ContextFreeGrammar.Produces.single
          (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩)
      · rw [ContextFreeGrammar.mem_language_iff] at h ⊢
        obtain ⟨k, hk⟩ := DerivesIn.of_derives h
        exact hcompl_ne k g.initial w hw hk
  have hsz : totalRhsLength (eliminateUnitEpsLinear g) ≤
      2 * Fintype.card g.NT * totalRhsLength g := by
    rw [totalRhsLength_eq_sum, totalRhsLength_eq_sum]
    change ∑ r' ∈ elimUnitEpsRules g, r'.output.length ≤
      2 * Fintype.card g.NT * ∑ r ∈ g.rules, r.output.length
    unfold elimUnitEpsRules
    dsimp only
    let perPair : g.NT → ContextFreeRule T g.NT → Finset (ContextFreeRule T g.NT) := fun A r ↦
      if g.Derives [.nonterminal A] [.nonterminal r.input] then
        match splitLinearRhs r.output with
        | .inl x => if x = [] then ∅ else {⟨A, r.output⟩}
        | .inr (x, B, y) =>
          if x = [] ∧ y = [] then ∅
          else if [] ∈ nonterminalLanguage g B then
            {⟨A, r.output⟩, ⟨A, (x ++ y).map .terminal⟩}
          else {⟨A, r.output⟩}
      else ∅
    have hpair_le : ∀ (A : g.NT) (r : ContextFreeRule T g.NT), r ∈ g.rules →
        ∑ r' ∈ perPair A r, r'.output.length ≤ 2 * r.output.length := by
      intro A r hr
      dsimp only [perPair]
      split_ifs with hder
      · have hsp := splitLinearRhs_spec (A := r.input) (hlin.rule hr)
        cases hs : splitLinearRhs r.output with
        | inl x =>
          rw [hs] at hsp; dsimp only at hsp ⊢
          split_ifs <;> simp; omega
        | inr p =>
          rcases p with ⟨x, B, y⟩
          rw [hs] at hsp; dsimp only at hsp ⊢
          have hlen_xy : ((x ++ y).map (Symbol.terminal (N := g.NT))).length ≤ r.output.length := by
            simp [hsp]
          split_ifs
          · simp
          · calc ∑ r' ∈ ({⟨A, r.output⟩, ⟨A, (x ++ y).map .terminal⟩} :
                Finset (ContextFreeRule T g.NT)), r'.output.length
              ≤ r.output.length + ((x ++ y).map (Symbol.terminal (N := g.NT))).length := by
                  by_cases heq : (⟨A, r.output⟩ : ContextFreeRule T g.NT) =
                      ⟨A, (x ++ y).map .terminal⟩
                  · simp [heq]
                  · rw [Finset.sum_pair heq]
              _ ≤ 2 * r.output.length := by omega
          · simp; omega
      · simp
    have hnonEps_le :
        ∑ r' ∈ ((Finset.univ : Finset g.NT).biUnion fun A ↦ g.rules.biUnion (perPair A)),
          r'.output.length ≤ 2 * Fintype.card g.NT * ∑ r ∈ g.rules, r.output.length := by
      calc _ ≤ ∑ A : g.NT, ∑ r' ∈ g.rules.biUnion (perPair A), r'.output.length :=
            finset_sum_biUnion_le _ _ _
        _ ≤ ∑ A : g.NT, ∑ r ∈ g.rules, ∑ r' ∈ perPair A r, r'.output.length :=
            Finset.sum_le_sum fun A _ ↦ finset_sum_biUnion_le _ _ _
        _ ≤ ∑ _A : g.NT, ∑ r ∈ g.rules, (2 * r.output.length) :=
            Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun r hr ↦ hpair_le A r hr
        _ = Fintype.card g.NT * (2 * ∑ r ∈ g.rules, r.output.length) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
        _ = 2 * Fintype.card g.NT * ∑ r ∈ g.rules, r.output.length := by ring
    split_ifs with hl
    · calc ∑ r' ∈ insert ⟨g.initial, []⟩
            ((Finset.univ : Finset g.NT).biUnion fun A ↦ g.rules.biUnion (perPair A)),
            r'.output.length
        ≤ 0 + ∑ r' ∈ ((Finset.univ : Finset g.NT).biUnion fun A ↦ g.rules.biUnion (perPair A)),
            r'.output.length := by
            by_cases hm : (⟨g.initial, []⟩ : ContextFreeRule T g.NT) ∈
                ((Finset.univ : Finset g.NT).biUnion fun A ↦ g.rules.biUnion (perPair A))
            · rw [Finset.insert_eq_of_mem hm]; omega
            · rw [Finset.sum_insert hm]; simp
        _ ≤ 2 * Fintype.card g.NT * ∑ r ∈ g.rules, r.output.length := by omega
    · exact hnonEps_le
  exact ⟨hlin', hunit', heps', hlang, hsz⟩

/-- **Sharp Repair 1 for Lemma 3.1 (`main.tex:289-342`)**: every finite linear CFG `g` admits an
equivalent finite-nonterminal TALNF grammar `g'` with
`numProductions g' ≤ 2 * Fintype.card g.NT * totalRhsLength g + 1`. -/
theorem linear_to_talnf_general {T : Type*} (g : ContextFreeGrammar T) [Fintype g.NT]
    (hlin : IsLinearCFG g) :
    ∃ (g' : ContextFreeGrammar T) (_ : Fintype g'.NT),
      IsTALNF g' ∧ g'.language = g.language ∧
      numProductions g' ≤ 2 * Fintype.card g.NT * totalRhsLength g + 1 := by
  obtain ⟨hlin1, hunit1, heps1, hlang1, hsz1⟩ := eliminateUnitEpsLinear_props g hlin
  obtain ⟨g', hf, htal, hlang2, hnum⟩ :=
    linear_to_talnf_unit_eps_free (eliminateUnitEpsLinear g) hlin1 hunit1 heps1
  exact ⟨g', hf, htal, hlang2.trans hlang1, by omega⟩

end

end Papers.arxiv_2602_23401
