module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.Defs
public import Papers.lipics_icalp_2026_148.WeightBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Depth-Preserving Decision List Reductions (Lemmas 10 & 21; Propositions 22, 23, 25)

This module proves:

* **Proposition 22** (`convert_decisionList_of_depthOne`,
  `convert_decisionList_of_depthOne_negClosed`): depth-preserving conversion via depth-1 reductions;
* **Lemmas 10 and 21** (`normalize_triggers_ltf`, `normalize_triggers_boundedLTF`,
  `normalize_triggers_ltf₂`, `normalize_triggers_rect`, `normalize_triggers_eltf`,
  `normalize_triggers_eltf₂`): normalizing all triggers to `true` while preserving alternation depth
  for `LTF`, `LTF̂`, `Rect`, and `ELTF`;
* **Proposition 23** (`boundedLDL_subset_rectDL`): `LDL̂_k ⊆ Rect-DL_k`;
* **Proposition 25** (`ldl_subset_eldl`, `ldl₂_subset_eldl₂`): `LDL_k ⊆ ELDL_k`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### 4. Proposition 22, Lemmas 10 & 21, Propositions 23 & 25 -/

/-- Replacing each entry `e` of `L` with a non-empty list of entries all having the same
`output = e.output` preserves `altDepth` and `firstOutput`. -/
private theorem flatMap_const_output_altDepth {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (rep : DecisionListEntry α → List (DecisionListEntry α))
    (hrep_ne : ∀ e ∈ es, rep e ≠ [])
    (hrep_out : ∀ e ∈ es, ∀ e' ∈ rep e, e'.output = e.output) :
    DecisionList.countAlternations ((es.flatMap rep).map (·.output) ++ [d]) =
    DecisionList.countAlternations (es.map (·.output) ++ [d]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    have hne : rep e ≠ [] := hrep_ne e List.mem_cons_self
    have hmap : (rep e).map (·.output) = List.replicate (rep e).length e.output := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      rw [List.mem_map] at hb
      obtain ⟨e', he', rfl⟩ := hb
      exact hrep_out e List.mem_cons_self e' he'
    rw [hmap]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
    rw [hm]
    cases htail : (es.flatMap rep).map (·.output) ++ [d] with
    | nil =>
      have := congrArg List.length htail
      simp at this
    | cons c cs =>
      have hc : c = (es.map (·.output) ++ [d]).head (by simp) := by
        cases es with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil, List.nil_append] at htail
          cases htail
          rfl
        | cons e₂ es₂ =>
          have hne₂ : rep e₂ ≠ [] :=
            hrep_ne e₂ (List.mem_cons_of_mem e List.mem_cons_self)
          cases hr2 : rep e₂ with
          | nil => exact absurd hr2 hne₂
          | cons e₂' rest₂ =>
            simp only [List.flatMap_cons, hr2, List.cons_append, List.map_cons] at htail
            have hc1 : c = e₂'.output := (List.cons.inj htail).1.symm
            rw [hc1]
            exact hrep_out e₂ (List.mem_cons_of_mem e List.mem_cons_self) e₂'
              (by rw [hr2]; exact List.mem_cons_self)
      rw [DecisionList.countAlternations_replicate_cons, ← htail]
      rw [ih (fun e' he' => hrep_ne e' (List.mem_cons_of_mem e he'))
             (fun e' he' => hrep_out e' (List.mem_cons_of_mem e he'))]
      cases hes : es.map (·.output) ++ [d] with
      | nil =>
        have := congrArg List.length hes
        simp at this
      | cons c' cs' =>
        simp only [hes, List.head_cons] at hc
        subst hc
        rw [DecisionList.countAlternations_cons_cons]

private theorem flatMap_eval {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (rep : DecisionListEntry α → List (DecisionListEntry α))
    (hrep_out : ∀ e ∈ es, ∀ e' ∈ rep e, e'.output = e.output)
    (hrep_fire : ∀ e ∈ es, ∀ x,
      (∃ e' ∈ rep e, e'.query x = e'.trigger) ↔ e.query x = e.trigger)
    (x : α) :
    DecisionList.evalList (es.flatMap rep) d x = DecisionList.evalList es d x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, DecisionList.evalList_append, DecisionList.evalList_cons]
    by_cases h : e.query x = e.trigger
    · simp only [h, ↓reduceIte]
      exact DecisionList.evalList_eq_of_const_output
        (hrep_out e List.mem_cons_self) ((hrep_fire e List.mem_cons_self x).mpr h)
    · simp only [h, ↓reduceIte]
      have hnone : ∀ e' ∈ rep e, e'.query x ≠ e'.trigger := by
        intro e' he' hf'
        exact h ((hrep_fire e List.mem_cons_self x).mp ⟨e', he', hf'⟩)
      rw [DecisionList.evalList_eq_default_of_not_firesAny hnone]
      exact ih (fun e' he' => hrep_out e' (List.mem_cons_of_mem e he'))
               (fun e' he' => hrep_fire e' (List.mem_cons_of_mem e he'))

private theorem countAlternations_cons_le_cons_cons (b a : Bool) (l : List Bool) :
    DecisionList.countAlternations (b :: l) ≤ DecisionList.countAlternations (b :: a :: l) := by
  cases l with
  | nil =>
    simp only [DecisionList.countAlternations_singleton, DecisionList.countAlternations_cons_cons]
    omega
  | cons c cs =>
    simp only [DecisionList.countAlternations_cons_cons]
    cases b <;> cases a <;> cases c <;> simp <;> omega

private theorem countAlternations_le_cons (a : Bool) (l : List Bool) :
    DecisionList.countAlternations l ≤ DecisionList.countAlternations (a :: l) := by
  cases l with
  | nil =>
    simp [DecisionList.countAlternations_nil, DecisionList.countAlternations_singleton]
  | cons c cs =>
    simp only [DecisionList.countAlternations_cons_cons]
    omega

private theorem flatMap_const_output_altDepth_cons_le {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (rep : DecisionListEntry α → List (DecisionListEntry α))
    (hrep_out : ∀ e ∈ es, ∀ e' ∈ rep e, e'.output = e.output) :
    ∀ b : Bool,
      DecisionList.countAlternations (b :: ((es.flatMap rep).map (·.output) ++ [d])) ≤
      DecisionList.countAlternations (b :: (es.map (·.output) ++ [d])) := by
  induction es with
  | nil => intro _; exact le_refl _
  | cons e es ih =>
    intro b
    have ih' := ih (fun e' he' => hrep_out e' (List.mem_cons_of_mem e he'))
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    cases hre : rep e with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      exact (ih' b).trans (countAlternations_cons_le_cons_cons b e.output _)
    | cons r rs =>
      have hmap : ((r :: rs).map (·.output)) = List.replicate (rs.length + 1) e.output := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, fun c hc => ?_⟩
        rw [List.mem_map] at hc
        obtain ⟨e', he', rfl⟩ := hc
        exact hrep_out e List.mem_cons_self e' (by rw [hre]; exact he')
      rw [hmap]
      have hhead : DecisionList.countAlternations
          (b :: (List.replicate (rs.length + 1) e.output ++
            ((es.flatMap rep).map (·.output) ++ [d]))) =
          (if b ≠ e.output then 1 else 0) +
          DecisionList.countAlternations
            (e.output :: ((es.flatMap rep).map (·.output) ++ [d])) := by
        have hstep : ∀ k : ℕ, ∀ l : List Bool,
            DecisionList.countAlternations (List.replicate (k + 1) e.output ++ l) =
            DecisionList.countAlternations (e.output :: l) := by
          intro k l
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.replicate_succ, List.cons_append]
            have h1 : DecisionList.countAlternations
                (e.output :: (List.replicate (k + 1) e.output ++ l)) =
                DecisionList.countAlternations (List.replicate (k + 1) e.output ++ l) := by
              rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
              simp
            rw [h1, ihk]
        rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
        have h2 : DecisionList.countAlternations
            (e.output :: (List.replicate rs.length e.output ++
              ((es.flatMap rep).map (·.output) ++ [d]))) =
            DecisionList.countAlternations
              (e.output :: ((es.flatMap rep).map (·.output) ++ [d])) := by
          rw [← List.cons_append, ← List.replicate_succ]
          exact hstep rs.length _
        rw [h2]
      rw [hhead]
      conv_rhs => rw [DecisionList.countAlternations_cons_cons]
      exact Nat.add_le_add_left (ih' e.output) _

private theorem flatMap_const_output_altDepth_le {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (rep : DecisionListEntry α → List (DecisionListEntry α))
    (hrep_out : ∀ e ∈ es, ∀ e' ∈ rep e, e'.output = e.output) :
    DecisionList.countAlternations ((es.flatMap rep).map (·.output) ++ [d]) ≤
    DecisionList.countAlternations (es.map (·.output) ++ [d]) := by
  induction es with
  | nil => exact le_refl _
  | cons e es ih =>
    have ih' := ih (fun e' he' => hrep_out e' (List.mem_cons_of_mem e he'))
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    cases hre : rep e with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      exact ih'.trans (countAlternations_le_cons e.output _)
    | cons r rs =>
      have hmap : ((r :: rs).map (·.output)) = List.replicate (rs.length + 1) e.output := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, fun c hc => ?_⟩
        rw [List.mem_map] at hc
        obtain ⟨e', he', rfl⟩ := hc
        exact hrep_out e List.mem_cons_self e' (by rw [hre]; exact he')
      rw [hmap]
      have hstep : ∀ k : ℕ, ∀ l : List Bool,
          DecisionList.countAlternations (List.replicate (k + 1) e.output ++ l) =
          DecisionList.countAlternations (e.output :: l) := by
        intro k l
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, List.cons_append]
          have h1 : DecisionList.countAlternations
              (e.output :: (List.replicate (k + 1) e.output ++ l)) =
              DecisionList.countAlternations (List.replicate (k + 1) e.output ++ l) := by
            rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
            simp
          rw [h1, ihk]
      rw [hstep]
      exact flatMap_const_output_altDepth_cons_le es d rep
        (fun e' he' => hrep_out e' (List.mem_cons_of_mem e he')) e.output

private theorem list_sum_map_le_const {α : Type*} (f : α → ℕ) (c : ℕ) (es : List α)
    (h : ∀ e ∈ es, f e ≤ c) :
    (es.map f).sum ≤ c * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem e he')
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Proposition 22 (general form)**: If every `q ∈ C` has a depth-1 `C'`-decision list of size
at most `p` with output `true` (default `false`) and a depth-1 `C'`-decision list of size at most
`p` with output `false` (default `true`), then every `C`-decision list `L` can be converted into an
equivalent `C'`-decision list of size at most `p * L.size` and alternation depth at most
`L.altDepth`. If the depth-1 lists have all triggers `true`, so does the result. -/
theorem convert_decisionList_of_depthOne {α : Type*}
    {C C' : (α → Bool) → Prop} {p : ℕ}
    (h1 : ∀ q, C q → ∃ M : DecisionList α,
      M.UsesClass C' ∧ M.AllTriggersTrue ∧ M.Computes q ∧ M.size ≤ p ∧
      M.default = false ∧ ∀ e ∈ M.entries, e.output = true)
    (h0 : ∀ q, C q → ∃ M : DecisionList α,
      M.UsesClass C' ∧ M.AllTriggersTrue ∧ M.Computes q ∧ M.size ≤ p ∧
      M.default = true ∧ ∀ e ∈ M.entries, e.output = false)
    (L : DecisionList α) (hL : L.UsesClass C) :
    ∃ L' : DecisionList α,
      L'.UsesClass C' ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ p * L.size ∧ L'.altDepth ≤ L.altDepth := by
  classical
  have hrep : ∀ e : DecisionListEntry α, C e.query →
      ∃ l : List (DecisionListEntry α),
        (∀ e' ∈ l, C' e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
        l.length ≤ p ∧
        ∀ x, (∃ e' ∈ l, e'.query x = e'.trigger) ↔ e.query x = e.trigger := by
    intro e he
    cases htr : e.trigger
    · obtain ⟨M, hMC, hMtrig, hMcomp, hMsize, hMdef, hMout⟩ := h0 e.query he
      refine ⟨M.entries.map (fun r => ⟨r.query, r.trigger, e.output⟩), ?_, ?_, ?_⟩
      · intro e' he'
        rw [List.mem_map] at he'
        obtain ⟨r, hr, rfl⟩ := he'
        exact ⟨hMC r hr, hMtrig r hr, rfl⟩
      · simpa [DecisionList.size_eq_length] using hMsize
      · intro x
        constructor
        · rintro ⟨e', he', hf'⟩
          rw [List.mem_map] at he'
          obtain ⟨r, hr, rfl⟩ := he'
          rw [← hMcomp x]
          exact DecisionList.evalList_eq_of_const_output hMout ⟨r, hr, hf'⟩
        · intro hq0
          by_contra hnone
          push Not at hnone
          have hnone' : ∀ r ∈ M.entries, r.query x ≠ r.trigger := by
            intro r hr hf
            exact hnone ⟨r.query, r.trigger, e.output⟩ (List.mem_map.mpr ⟨r, hr, rfl⟩) hf
          have htrue : M.eval x = true := by
            rw [DecisionList.eval_eq_evalList,
              DecisionList.evalList_eq_default_of_not_firesAny hnone', hMdef]
          rw [hMcomp x] at htrue
          rw [htrue] at hq0
          cases hq0
    · obtain ⟨M, hMC, hMtrig, hMcomp, hMsize, hMdef, hMout⟩ := h1 e.query he
      refine ⟨M.entries.map (fun r => ⟨r.query, r.trigger, e.output⟩), ?_, ?_, ?_⟩
      · intro e' he'
        rw [List.mem_map] at he'
        obtain ⟨r, hr, rfl⟩ := he'
        exact ⟨hMC r hr, hMtrig r hr, rfl⟩
      · simpa [DecisionList.size_eq_length] using hMsize
      · intro x
        constructor
        · rintro ⟨e', he', hf'⟩
          rw [List.mem_map] at he'
          obtain ⟨r, hr, rfl⟩ := he'
          rw [← hMcomp x]
          exact DecisionList.evalList_eq_of_const_output hMout ⟨r, hr, hf'⟩
        · intro hq1
          by_contra hnone
          push Not at hnone
          have hnone' : ∀ r ∈ M.entries, r.query x ≠ r.trigger := by
            intro r hr hf
            exact hnone ⟨r.query, r.trigger, e.output⟩ (List.mem_map.mpr ⟨r, hr, rfl⟩) hf
          have hfalse : M.eval x = false := by
            rw [DecisionList.eval_eq_evalList,
              DecisionList.evalList_eq_default_of_not_firesAny hnone', hMdef]
          rw [hMcomp x] at hfalse
          rw [hfalse] at hq1
          cases hq1
  let rep (e : DecisionListEntry α) : List (DecisionListEntry α) :=
    if h : C e.query then (hrep e h).choose else []
  have hrep_spec : ∀ e ∈ L.entries,
      (∀ e' ∈ rep e, C' e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
      (rep e).length ≤ p ∧
      ∀ x, (∃ e' ∈ rep e, e'.query x = e'.trigger) ↔ e.query x = e.trigger := by
    intro e he
    dsimp only [rep]
    simp only [hL e he, ↓reduceDIte]
    exact (hrep e (hL e he)).choose_spec
  let L' : DecisionList α := ⟨L.entries.flatMap rep, L.default⟩
  refine ⟨L', ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).1 e' he').1
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).1 e' he').2.1
  · intro x
    exact flatMap_eval L.entries L.default rep
      (fun e he e' he' => ((hrep_spec e he).1 e' he').2.2)
      (fun e he => (hrep_spec e he).2.2) x
  · calc L'.size = (L.entries.map fun e => (rep e).length).sum := by
          simp [L', DecisionList.size_eq_length, List.length_flatMap]
      _ ≤ p * L.size := by
          rw [DecisionList.size_eq_length]
          exact list_sum_map_le_const (fun e => (rep e).length) p L.entries
            (fun e he => (hrep_spec e he).2.1)
  · exact flatMap_const_output_altDepth_le L.entries L.default rep
      (fun e he e' he' => ((hrep_spec e he).1 e' he').2.2)

/-- **Proposition 22 (negation-closed form)**: If `C` is closed under negation, then
`C ⊆ C'_{1,1}` alone suffices for depth-preserving conversion. -/
theorem convert_decisionList_of_depthOne_negClosed {α : Type*}
    {C C' : (α → Bool) → Prop} {p : ℕ}
    (hneg : ∀ q, C q → C (fun x => !(q x)))
    (h1 : ∀ q, C q → ∃ M : DecisionList α,
      M.UsesClass C' ∧ M.AllTriggersTrue ∧ M.Computes q ∧ M.size ≤ p ∧
      M.default = false ∧ ∀ e ∈ M.entries, e.output = true)
    (L : DecisionList α) (hL : L.UsesClass C) :
    ∃ L' : DecisionList α,
      L'.UsesClass C' ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ p * L.size ∧ L'.altDepth ≤ L.altDepth := by
  refine convert_decisionList_of_depthOne h1 ?_ L hL
  intro q hq
  obtain ⟨M, hMC, hMtrig, hMcomp, hMsize, hMdef, hMout⟩ := h1 (fun x => !(q x)) (hneg q hq)
  refine ⟨M.negateOutputs, M.negateOutputs_usesClass hMC, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [DecisionList.negateOutputs_entries, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hMtrig e' he'
  · intro x
    rw [M.negateOutputs_eval, hMcomp x]
    simp
  · simpa [DecisionList.negateOutputs_size] using hMsize
  · simp [hMdef]
  · intro e he
    simp only [DecisionList.negateOutputs_entries, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simp [hMout e' he']

private theorem normalize_triggers_of_negClosed {α : Type*}
    {C C' : (α → Bool) → Prop}
    (hpos : ∀ q, C q → C' q) (hneg : ∀ q, C q → C' (fun x => !(q x)))
    (L : DecisionList α) (hL : L.UsesClass C) :
    ∃ L' : DecisionList α,
      L'.UsesClass C' ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size = L.size ∧ L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput := by
  let L' : DecisionList α :=
    ⟨L.entries.map fun e => ⟨if e.trigger then e.query else fun x => !(e.query x), true, e.output⟩,
     L.default⟩
  refine ⟨L', ?_, ?_, ?_, by simp [L', DecisionList.size_eq_length], ?_, ?_⟩
  · intro e' he'
    simp only [L', List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    dsimp only
    split_ifs
    · exact hpos e.query (hL e he)
    · exact hneg e.query (hL e he)
  · intro e' he'
    simp only [L', List.mem_map] at he'
    obtain ⟨_, _, rfl⟩ := he'
    rfl
  · intro x
    simp only [L', DecisionList.eval_eq_evalList]
    generalize L.entries = es
    generalize L.default = d
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, DecisionList.evalList_cons]
      cases htr : e.trigger <;> cases hq : e.query x <;> simp [hq, ih]
  · simp [L', DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map, Function.comp_def]
  · simp only [L', DecisionList.firstOutput_eq_head]
    cases h : L.entries <;> simp

/-- **Lemmas 10 and 21 for `LTF`**: Every `LTF`-decision list can be converted to an equivalent
all-true-trigger `LTF`-decision list of the SAME size, SAME alternation depth, and SAME first
output. -/
theorem normalize_triggers_ltf {ι : Type*} [Fintype ι]
    (L : DecisionList (ι → Bool)) (hL : L.UsesClass IsLTF) :
    ∃ L' : DecisionList (ι → Bool),
      L'.UsesClass IsLTF ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size = L.size ∧ L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput :=
  normalize_triggers_of_negClosed (fun _ h => h) (fun _ h => h.not) L hL

/-- **Lemmas 10 and 21 for `LTF̂`**: Every `IsBoundedLTF W` decision list can be converted to an
all-true-trigger `IsBoundedLTF (W + 1)` decision list of the same size and alternation depth. -/
theorem normalize_triggers_boundedLTF {ι : Type*} [Fintype ι] {W : ℕ}
    (L : DecisionList (ι → Bool)) (hL : L.UsesClass (IsBoundedLTF W)) :
    ∃ L' : DecisionList (ι → Bool),
      L'.UsesClass (IsBoundedLTF (W + 1)) ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size = L.size ∧ L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput :=
  normalize_triggers_of_negClosed (fun _ h => h.mono (Nat.le_succ W)) (fun _ h => h.not) L hL

/-- **Lemmas 10 and 21 for two-party `LTF₂`**: Same-size, same-depth trigger normalization. -/
theorem normalize_triggers_ltf₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L : DecisionList ((ι₁ → Bool) × (ι₂ → Bool))) (hL : L.UsesClass IsLTF₂) :
    ∃ L' : DecisionList ((ι₁ → Bool) × (ι₂ → Bool)),
      L'.UsesClass IsLTF₂ ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size = L.size ∧ L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput :=
  normalize_triggers_of_negClosed (fun _ h => h) (fun _ h => h.not) L hL

/-- **Lemmas 10 and 21 for `Rect`**: Every `Rect`-decision list of size `s` and depth `d` can be
converted into an all-true-trigger `Rect`-decision list of size at most `2 * s`, exact depth `d`,
and exact same first output. -/
theorem normalize_triggers_rect {X Y : Type*}
    (L : DecisionList (X × Y)) (hL : L.UsesClass IsRect) :
    ∃ L' : DecisionList (X × Y),
      L'.UsesClass IsRect ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ 2 * L.size ∧ L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput := by
  classical
  have hrep : ∀ e : DecisionListEntry (X × Y), IsRect e.query →
      ∃ l : List (DecisionListEntry (X × Y)),
        l ≠ [] ∧ l.length ≤ 2 ∧
        (∀ e' ∈ l, IsRect e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
        ∀ p, (∃ e' ∈ l, e'.query p = e'.trigger) ↔ e.query p = e.trigger := by
    intro e he
    cases htr : e.trigger
    · obtain ⟨A, B, hAB⟩ := he
      let q1 : X × Y → Bool := fun p => decide (p.1 ∉ A)
      let q2 : X × Y → Bool := fun p => decide (p.2 ∉ B)
      refine ⟨[⟨q1, true, e.output⟩, ⟨q2, true, e.output⟩], by simp, by simp, ?_, ?_⟩
      · intro e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · exact ⟨⟨Aᶜ, Set.univ, fun p => by simp [q1]⟩, rfl, rfl⟩
        · exact ⟨⟨Set.univ, Bᶜ, fun p => by simp [q2]⟩, rfl, rfl⟩
      · intro p
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          q1, q2, decide_eq_true_eq]
        rw [Bool.eq_false_iff, ne_eq, hAB p, not_and_or]
    · refine ⟨[⟨e.query, true, e.output⟩], by simp, by simp, ?_, ?_⟩
      · intro e' he'
        simp only [List.mem_singleton] at he'
        subst he'
        exact ⟨he, rfl, rfl⟩
      · intro p
        simp
  let rep (e : DecisionListEntry (X × Y)) : List (DecisionListEntry (X × Y)) :=
    if h : IsRect e.query then (hrep e h).choose else [e]
  have hrep_spec : ∀ e ∈ L.entries,
      rep e ≠ [] ∧ (rep e).length ≤ 2 ∧
      (∀ e' ∈ rep e, IsRect e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
      ∀ p, (∃ e' ∈ rep e, e'.query p = e'.trigger) ↔ e.query p = e.trigger := by
    intro e he
    dsimp only [rep]
    simp only [hL e he, ↓reduceDIte]
    exact (hrep e (hL e he)).choose_spec
  let L' : DecisionList (X × Y) := ⟨L.entries.flatMap rep, L.default⟩
  refine ⟨L', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).2.2.1 e' he').1
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).2.2.1 e' he').2.1
  · intro p
    exact flatMap_eval L.entries L.default rep
      (fun e he e' he' => ((hrep_spec e he).2.2.1 e' he').2.2)
      (fun e he => (hrep_spec e he).2.2.2) p
  · calc L'.size = (L.entries.map fun e => (rep e).length).sum := by
          simp [L', DecisionList.size_eq_length, List.length_flatMap]
      _ ≤ 2 * L.size := by
          rw [DecisionList.size_eq_length]
          exact list_sum_map_le_const (fun e => (rep e).length) 2 L.entries
            (fun e he => (hrep_spec e he).2.1)
  · exact flatMap_const_output_altDepth L.entries L.default rep
      (fun e he => (hrep_spec e he).1)
      (fun e he e' he' => ((hrep_spec e he).2.2.1 e' he').2.2)
  · simp only [L', DecisionList.firstOutput_eq_head]
    cases h : L.entries with
    | nil => simp
    | cons e es =>
      have hne : rep e ≠ [] := (hrep_spec e (by rw [h]; exact List.mem_cons_self)).1
      cases hr : rep e with
      | nil => exact absurd hr hne
      | cons r rs =>
        have hout := ((hrep_spec e (by rw [h]; exact List.mem_cons_self)).2.2.1 r
          (by rw [hr]; exact List.mem_cons_self)).2.2
        simp [hr, hout]

/-- **Lemmas 10 and 21 for `ELTF`**: Every `ELTF`-decision list of size `s` and depth `d` on
`ι → Bool` can be converted into an all-true-trigger `ELTF`-decision list of size at most
`2 * ltfToEltfBound (Fintype.card ι) * s` (which is `O(s · n^2 log n)`), exact depth `d`,
and exact same first output. -/
theorem normalize_triggers_eltf {ι : Type*} [Fintype ι]
    (L : DecisionList (ι → Bool)) (hL : L.UsesClass IsELTF) :
    ∃ L' : DecisionList (ι → Bool),
      L'.UsesClass IsELTF ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ 2 * ltfToEltfBound (Fintype.card ι) * L.size ∧
      L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput := by
  classical
  let B : ℕ := ltfToEltfBound (Fintype.card ι)
  have hB_pos : 0 < B := ltfToEltfBound_pos (Fintype.card ι)
  have hrep : ∀ e : DecisionListEntry (ι → Bool), IsELTF e.query →
      ∃ l : List (DecisionListEntry (ι → Bool)),
        l ≠ [] ∧ l.length ≤ 2 * B ∧
        (∀ e' ∈ l, IsELTF e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
        ∀ x, (∃ e' ∈ l, e'.query x = e'.trigger) ↔ e.query x = e.trigger := by
    intro e he
    cases htr : e.trigger
    · -- `e.query x = false ↔ w₀ + ∑ w_i x_i > 0 ∨ -w₀ + ∑ (-w_i) x_i > 0`, OR of two LTFs!
      obtain ⟨w₀, w, hq⟩ := he
      let fPos : (ι → Bool) → Bool := fun x => sgnInt (w₀ + ∑ i, w i * bitInt (x i))
      let fNeg : (ι → Bool) → Bool := fun x => sgnInt (-w₀ + ∑ i, (-w i) * bitInt (x i))
      have hfPos : IsLTF fPos := ⟨w₀, w, fun _ => rfl⟩
      have hfNeg : IsLTF fNeg := ⟨-w₀, fun i => -w i, fun _ => rfl⟩
      obtain ⟨M₁, hM₁C, hM₁tr, hM₁comp, hM₁sz, _, hM₁def, hM₁out⟩ := isLTF_subset_eldl_one hfPos
      obtain ⟨M₂, hM₂C, hM₂tr, hM₂comp, hM₂sz, _, hM₂def, hM₂out⟩ := isLTF_subset_eldl_one hfNeg
      let l : List (DecisionListEntry (ι → Bool)) :=
        (M₁.entries ++ M₂.entries).map fun r => ⟨r.query, r.trigger, e.output⟩
      have hlen : l.length = 2 * B := by
        simp only [l, List.length_map, List.length_append]
        have h1 : M₁.entries.length = B := hM₁sz
        have h2 : M₂.entries.length = B := hM₂sz
        omega
      refine ⟨l, List.ne_nil_of_length_pos (by omega), le_of_eq hlen, ?_, ?_⟩
      · intro e' he'
        simp only [l, List.mem_map, List.mem_append] at he'
        obtain ⟨r, hr | hr, rfl⟩ := he'
        · exact ⟨hM₁C r hr, hM₁tr r hr, rfl⟩
        · exact ⟨hM₂C r hr, hM₂tr r hr, rfl⟩
      · intro x
        have hfire1 : (∃ r ∈ M₁.entries, r.query x = r.trigger) ↔ fPos x = true := by
          constructor
          · intro h
            rw [← hM₁comp x]
            exact DecisionList.evalList_eq_of_const_output hM₁out h
          · intro h
            by_contra hnone
            push Not at hnone
            have : M₁.eval x = false := by
              rw [DecisionList.eval_eq_evalList,
                DecisionList.evalList_eq_default_of_not_firesAny hnone, hM₁def]
            rw [hM₁comp x] at this
            rw [h] at this; cases this
        have hfire2 : (∃ r ∈ M₂.entries, r.query x = r.trigger) ↔ fNeg x = true := by
          constructor
          · intro h
            rw [← hM₂comp x]
            exact DecisionList.evalList_eq_of_const_output hM₂out h
          · intro h
            by_contra hnone
            push Not at hnone
            have : M₂.eval x = false := by
              rw [DecisionList.eval_eq_evalList,
                DecisionList.evalList_eq_default_of_not_firesAny hnone, hM₂def]
            rw [hM₂comp x] at this
            rw [h] at this; cases this
        have hl_iff : (∃ e' ∈ l, e'.query x = e'.trigger) ↔
            (∃ r ∈ M₁.entries, r.query x = r.trigger) ∨
            (∃ r ∈ M₂.entries, r.query x = r.trigger) := by
          simp only [l, List.mem_map, List.mem_append]
          constructor
          · rintro ⟨_, ⟨r, hr | hr, rfl⟩, hf⟩
            · exact Or.inl ⟨r, hr, hf⟩
            · exact Or.inr ⟨r, hr, hf⟩
          · rintro (⟨r, hr, hf⟩ | ⟨r, hr, hf⟩)
            · exact ⟨⟨r.query, r.trigger, e.output⟩, ⟨r, Or.inl hr, rfl⟩, hf⟩
            · exact ⟨⟨r.query, r.trigger, e.output⟩, ⟨r, Or.inr hr, rfl⟩, hf⟩
        rw [hl_iff, hfire1, hfire2, hq x]
        simp only [fPos, fNeg, sgnInt_def, decide_eq_true_eq, decide_eq_false_iff_not, neg_mul,
          Finset.sum_neg_distrib]
        omega
    · refine ⟨[⟨e.query, true, e.output⟩], by simp, by simp; omega, ?_, ?_⟩
      · intro e' he'
        simp only [List.mem_singleton] at he'
        subst he'
        exact ⟨he, rfl, rfl⟩
      · intro x; simp
  let rep (e : DecisionListEntry (ι → Bool)) : List (DecisionListEntry (ι → Bool)) :=
    if h : IsELTF e.query then (hrep e h).choose else [e]
  have hrep_spec : ∀ e ∈ L.entries,
      rep e ≠ [] ∧ (rep e).length ≤ 2 * B ∧
      (∀ e' ∈ rep e, IsELTF e'.query ∧ e'.trigger = true ∧ e'.output = e.output) ∧
      ∀ x, (∃ e' ∈ rep e, e'.query x = e'.trigger) ↔ e.query x = e.trigger := by
    intro e he
    dsimp only [rep]
    simp only [hL e he, ↓reduceDIte]
    exact (hrep e (hL e he)).choose_spec
  let L' : DecisionList (ι → Bool) := ⟨L.entries.flatMap rep, L.default⟩
  refine ⟨L', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).2.2.1 e' he').1
  · intro e' he'
    simp only [L', List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    exact ((hrep_spec e he).2.2.1 e' he').2.1
  · intro x
    exact flatMap_eval L.entries L.default rep
      (fun e he e' he' => ((hrep_spec e he).2.2.1 e' he').2.2)
      (fun e he => (hrep_spec e he).2.2.2) x
  · calc L'.size = (L.entries.map fun e => (rep e).length).sum := by
          simp [L', DecisionList.size_eq_length, List.length_flatMap]
      _ ≤ 2 * B * L.size := by
          rw [DecisionList.size_eq_length]
          exact list_sum_map_le_const (fun e => (rep e).length) (2 * B) L.entries
            (fun e he => (hrep_spec e he).2.1)
  · exact flatMap_const_output_altDepth L.entries L.default rep
      (fun e he => (hrep_spec e he).1)
      (fun e he e' he' => ((hrep_spec e he).2.2.1 e' he').2.2)
  · simp only [L', DecisionList.firstOutput_eq_head]
    cases h : L.entries with
    | nil => simp
    | cons e es =>
      have hne : rep e ≠ [] := (hrep_spec e (by rw [h]; exact List.mem_cons_self)).1
      cases hr : rep e with
      | nil => exact absurd hr hne
      | cons r rs =>
        have hout := ((hrep_spec e (by rw [h]; exact List.mem_cons_self)).2.2.1 r
          (by rw [hr]; exact List.mem_cons_self)).2.2
        simp [hr, hout]

/-- **Lemmas 10 and 21 for two-party `ELTF₂`**: Trigger normalization preserving depth and
first output on `(ι₁ → Bool) × (ι₂ → Bool)`. -/
theorem normalize_triggers_eltf₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L : DecisionList ((ι₁ → Bool) × (ι₂ → Bool))) (hL : L.UsesClass IsELTF₂) :
    ∃ L' : DecisionList ((ι₁ → Bool) × (ι₂ → Bool)),
      L'.UsesClass IsELTF₂ ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ 2 * ltfToEltfBound (Fintype.card ι₁ + Fintype.card ι₂) * L.size ∧
      L'.altDepth = L.altDepth ∧ L'.firstOutput = L.firstOutput := by
  let toSum (p : (ι₁ → Bool) × (ι₂ → Bool)) : ι₁ ⊕ ι₂ → Bool := Sum.elim p.1 p.2
  let ofSum (z : ι₁ ⊕ ι₂ → Bool) : (ι₁ → Bool) × (ι₂ → Bool) := (z ∘ Sum.inl, z ∘ Sum.inr)
  have hof_to : ∀ p, ofSum (toSum p) = p := fun ⟨x, y⟩ => by
    ext i <;> rfl
  let Lsum : DecisionList (ι₁ ⊕ ι₂ → Bool) :=
    ⟨L.entries.map fun e => ⟨fun z => e.query (ofSum z), e.trigger, e.output⟩, L.default⟩
  have hLsum : Lsum.UsesClass IsELTF := by
    intro e he
    simp only [Lsum, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact (isELTF₂_iff_isELTF_sum e₀.query).mp (hL e₀ he₀)
  obtain ⟨M, hMC, hMtr, hMcomp, hMsz, hMdepth, hMfirst⟩ := normalize_triggers_eltf Lsum hLsum
  let L' : DecisionList ((ι₁ → Bool) × (ι₂ → Bool)) :=
    ⟨M.entries.map fun e => ⟨fun p => e.query (toSum p), e.trigger, e.output⟩, M.default⟩
  refine ⟨L', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L', List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [isELTF₂_iff_isELTF_sum]
    have hfun : (fun z : ι₁ ⊕ ι₂ → Bool => e₀.query (toSum (ofSum z))) = e₀.query := by
      funext z
      congr 1
      funext s
      cases s <;> rfl
    simpa [ofSum] using hfun ▸ hMC e₀ he₀
  · intro e he
    simp only [L', List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hMtr e₀ he₀
  · intro p
    have hL'_eval : L'.eval p = M.eval (toSum p) := by
      simp only [L', DecisionList.eval_eq_evalList]
      generalize M.entries = es
      generalize M.default = d
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, DecisionList.evalList_cons]
        split_ifs
        · rfl
        · exact ih
    have hLsum_eval : Lsum.eval (toSum p) = L.eval p := by
      simp only [Lsum, DecisionList.eval_eq_evalList]
      generalize L.entries = es
      generalize L.default = d
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, DecisionList.evalList_cons, hof_to]
        split_ifs
        · rfl
        · exact ih
    rw [hL'_eval, hMcomp (toSum p), hLsum_eval]
  · simpa [L', Lsum, DecisionList.size_eq_length, Fintype.card_sum] using hMsz
  · have h1 : L'.altDepth = M.altDepth := by
      simp [L', DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map, Function.comp_def]
    have h2 : Lsum.altDepth = L.altDepth := by
      simp [Lsum, DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map,
        Function.comp_def]
    omega
  · have h1 : L'.firstOutput = M.firstOutput := by
      simp only [L', DecisionList.firstOutput_eq_head]
      cases h : M.entries <;> simp
    have h2 : Lsum.firstOutput = L.firstOutput := by
      simp only [Lsum, DecisionList.firstOutput_eq_head]
      cases h : L.entries <;> simp
    rw [h1, hMfirst, h2]

/-- **Proposition 23**: Any bounded-weight `LDL` (`IsBoundedLTF₂ W`) of size `s` and depth `k` on
`BitString n × BitString n` is computable by an all-true-trigger `Rect-DL` of size at most
`(2 * n * W + 1) * s` and alternation depth at most `k`. -/
theorem boundedLDL_subset_rectDL {n W : ℕ}
    (L : DecisionList (BitString n × BitString n)) (hL : L.UsesClass (IsBoundedLTF₂ W)) :
    ∃ L' : DecisionList (BitString n × BitString n),
      L'.UsesClass IsRect ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ (2 * n * W + 1) * L.size ∧ L'.altDepth ≤ L.altDepth := by
  classical
  -- First, any `IsBoundedLTF₂ W` query is an OR of at most `2 * n * W + 1` rectangles,
  -- and its negation is also an OR of at most `2 * n * W + 1` rectangles!
  have hsingle : ∀ (w₀ : ℤ) (u v : Fin n → ℤ),
      (∀ i, |u i| ≤ W) →
      ∃ M : DecisionList (BitString n × BitString n),
        M.UsesClass IsRect ∧ M.AllTriggersTrue ∧
        M.Computes (fun p => sgnInt (w₀ + (∑ i, u i * bitInt (p.1 i)) +
          ∑ j, v j * bitInt (p.2 j))) ∧
        M.size = 2 * n * W + 1 ∧ M.default = false ∧ ∀ e ∈ M.entries, e.output = true := by
    intro w₀ u v hu
    let U (x : BitString n) : ℤ := ∑ i : Fin n, u i * bitInt (x i)
    have hU_bdd : ∀ x, |U x| ≤ ((n * W : ℕ) : ℤ) := by
      intro x
      calc |U x|
          ≤ ∑ i : Fin n, |u i * bitInt (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (W : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (bitInt_nonneg (x i))]
            calc |u i| * bitInt (x i) ≤ |u i| * 1 :=
                  mul_le_mul_of_nonneg_left (bitInt_le_one _) (abs_nonneg _)
              _ = |u i| := mul_one _
              _ ≤ W := hu i
        _ = ((n * W : ℕ) : ℤ) := by simp
    let mkRect (k : ℕ) : BitString n × BitString n → Bool :=
      let c : ℤ := (k : ℤ) - ((n * W : ℕ) : ℤ)
      fun p => decide (U p.1 = c ∧ 0 < w₀ + c + ∑ j, v j * bitInt (p.2 j))
    let entries : List (DecisionListEntry (BitString n × BitString n)) :=
      (List.range (2 * n * W + 1)).map fun k => ⟨mkRect k, true, true⟩
    let M : DecisionList (BitString n × BitString n) := ⟨entries, false⟩
    refine ⟨M, ?_, ?_, ?_, by simp [M, entries, DecisionList.size_eq_length], rfl, ?_⟩
    · intro e he
      simp only [M, entries, List.mem_map] at he
      obtain ⟨k, _, rfl⟩ := he
      let c : ℤ := (k : ℤ) - ((n * W : ℕ) : ℤ)
      exact ⟨{x | U x = c}, {y | 0 < w₀ + c + ∑ j, v j * bitInt (y j)},
        fun p => by simp [mkRect, c]⟩
    · intro e he
      simp only [M, entries, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
    · intro p
      have hout : ∀ e ∈ M.entries, e.output = true := by
        intro e he
        simp only [M, entries, List.mem_map] at he
        obtain ⟨_, _, rfl⟩ := he
        rfl
      by_cases hpos : 0 < w₀ + U p.1 + ∑ j, v j * bitInt (p.2 j)
      · have hUb := abs_le.mp (hU_bdd p.1)
        let k : ℕ := (U p.1 + ((n * W : ℕ) : ℤ)).toNat
        have hmul_eq : 2 * n * W = 2 * (n * W) := by ring
        have hk_lt : k < 2 * n * W + 1 := by rw [hmul_eq]; omega
        have hk_eq : (k : ℤ) - ((n * W : ℕ) : ℤ) = U p.1 := by omega
        have hfire : ∃ e ∈ M.entries, e.query p = e.trigger := by
          refine ⟨⟨mkRect k, true, true⟩,
            List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩, ?_⟩
          simp only [mkRect, decide_eq_true_eq]
          exact ⟨hk_eq.symm, by rw [hk_eq]; exact hpos⟩
        rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_of_const_output hout hfire]
        simp [sgnInt_def, U, hpos]
      · have hnone : ∀ e ∈ M.entries, e.query p ≠ e.trigger := by
          intro e he hf
          simp only [M, entries, List.mem_map] at he
          obtain ⟨k, _, rfl⟩ := he
          simp only [mkRect, decide_eq_true_eq] at hf
          rw [← hf.1] at hf
          exact hpos hf.2
        rw [DecisionList.eval_eq_evalList, DecisionList.evalList_eq_default_of_not_firesAny hnone]
        simp [M, sgnInt_def, U, hpos]
    · intro e he
      simp only [M, entries, List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
  refine convert_decisionList_of_depthOne (C := IsBoundedLTF₂ W) (C' := IsRect)
    (p := 2 * n * W + 1) ?_ ?_ L hL
  · intro q hq
    obtain ⟨w₀, u, v, _, hu, _, hqeq⟩ := hq
    obtain ⟨M, hMC, hMtr, hMcomp, hMsz, hMdef, hMout⟩ := hsingle w₀ u v hu
    exact ⟨M, hMC, hMtr, fun p => (hMcomp p).trans (hqeq p).symm, le_of_eq hMsz, hMdef, hMout⟩
  · intro q hq
    obtain ⟨w₀, u, v, _, hu, _, hqeq⟩ := hq
    have hneg_u : ∀ i, |-u i| ≤ W := fun i => by rw [abs_neg]; exact hu i
    obtain ⟨M, hMC, hMtr, hMcomp, hMsz, hMdef, hMout⟩ :=
      hsingle (1 - w₀) (fun i => -u i) (fun j => -v j) hneg_u
    refine ⟨M.negateOutputs, M.negateOutputs_usesClass hMC, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [DecisionList.negateOutputs_entries, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact hMtr e' he'
    · intro p
      rw [M.negateOutputs_eval, hMcomp p, hqeq p]
      simp only [sgnInt_def, neg_mul, Finset.sum_neg_distrib]
      by_cases h : 0 < w₀ + (∑ i, u i * bitInt (p.1 i)) + ∑ j, v j * bitInt (p.2 j)
      · simp [h, show ¬ (0 < 1 - w₀ + (-∑ i, u i * bitInt (p.1 i)) +
          -∑ j, v j * bitInt (p.2 j)) by omega]
      · simp [h, show 0 < 1 - w₀ + (-∑ i, u i * bitInt (p.1 i)) +
          -∑ j, v j * bitInt (p.2 j) by omega]
    · simp [DecisionList.negateOutputs_size, hMsz]
    · simp [hMdef]
    · intro e he
      simp only [DecisionList.negateOutputs_entries, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      simp [hMout e' he']

/-- **Proposition 25**: Any `LDL` of size `s` and alternation depth `d` on `ι → Bool` can be
converted into an equivalent all-true-trigger `ELDL` of size at most
`ltfToEltfBound (Fintype.card ι) * s` (`O(s · n^2 log n)`) and alternation depth at most `d`. -/
theorem ldl_subset_eldl {ι : Type*} [Fintype ι]
    (L : DecisionList (ι → Bool)) (hL : L.UsesClass IsLTF) :
    ∃ L' : DecisionList (ι → Bool),
      L'.UsesClass IsELTF ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ ltfToEltfBound (Fintype.card ι) * L.size ∧ L'.altDepth ≤ L.altDepth := by
  refine convert_decisionList_of_depthOne_negClosed (fun _ h => h.not) ?_ L hL
  intro q hq
  obtain ⟨M, hMC, hMtr, hMcomp, hMsz, _, hMdef, hMout⟩ := isLTF_subset_eldl_one hq
  exact ⟨M, hMC, hMtr, hMcomp, le_of_eq hMsz, hMdef, hMout⟩

/-- **Proposition 25 (two-party form)**: Any two-party `LDL` on `(ι₁ → Bool) × (ι₂ → Bool)` of
size `s` and depth `d` can be converted into an equivalent `ELDL` of size at most
`ltfToEltfBound (Fintype.card ι₁ + Fintype.card ι₂) * s` and depth at most `d`. -/
theorem ldl₂_subset_eldl₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L : DecisionList ((ι₁ → Bool) × (ι₂ → Bool))) (hL : L.UsesClass IsLTF₂) :
    ∃ L' : DecisionList ((ι₁ → Bool) × (ι₂ → Bool)),
      L'.UsesClass IsELTF₂ ∧ L'.AllTriggersTrue ∧ L'.Computes L.eval ∧
      L'.size ≤ ltfToEltfBound (Fintype.card ι₁ + Fintype.card ι₂) * L.size ∧
      L'.altDepth ≤ L.altDepth := by
  let toSum (p : (ι₁ → Bool) × (ι₂ → Bool)) : ι₁ ⊕ ι₂ → Bool := Sum.elim p.1 p.2
  let ofSum (z : ι₁ ⊕ ι₂ → Bool) : (ι₁ → Bool) × (ι₂ → Bool) := (z ∘ Sum.inl, z ∘ Sum.inr)
  have hof_to : ∀ p, ofSum (toSum p) = p := fun ⟨x, y⟩ => by ext i <;> rfl
  let Lsum : DecisionList (ι₁ ⊕ ι₂ → Bool) :=
    ⟨L.entries.map fun e => ⟨fun z => e.query (ofSum z), e.trigger, e.output⟩, L.default⟩
  have hLsum : Lsum.UsesClass IsLTF := by
    intro e he
    simp only [Lsum, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact (isLTF₂_iff_isLTF_sum e₀.query).mp (hL e₀ he₀)
  obtain ⟨M, hMC, hMtr, hMcomp, hMsz, hMdepth⟩ := ldl_subset_eldl Lsum hLsum
  let L' : DecisionList ((ι₁ → Bool) × (ι₂ → Bool)) :=
    ⟨M.entries.map fun e => ⟨fun p => e.query (toSum p), e.trigger, e.output⟩, M.default⟩
  refine ⟨L', ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [L', List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [isELTF₂_iff_isELTF_sum]
    have hfun : (fun z : ι₁ ⊕ ι₂ → Bool => e₀.query (toSum (ofSum z))) = e₀.query := by
      funext z; congr 1; funext s; cases s <;> rfl
    simpa [ofSum] using hfun ▸ hMC e₀ he₀
  · intro e he
    simp only [L', List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact hMtr e₀ he₀
  · intro p
    have hL'_eval : L'.eval p = M.eval (toSum p) := by
      simp only [L', DecisionList.eval_eq_evalList]
      generalize M.entries = es
      generalize M.default = d
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, DecisionList.evalList_cons]
        split_ifs
        · rfl
        · exact ih
    have hLsum_eval : Lsum.eval (toSum p) = L.eval p := by
      simp only [Lsum, DecisionList.eval_eq_evalList]
      generalize L.entries = es
      generalize L.default = d
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, DecisionList.evalList_cons, hof_to]
        split_ifs
        · rfl
        · exact ih
    rw [hL'_eval, hMcomp (toSum p), hLsum_eval]
  · simpa [L', Lsum, DecisionList.size_eq_length, Fintype.card_sum] using hMsz
  · have h1 : L'.altDepth = M.altDepth := by
      simp [L', DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map, Function.comp_def]
    have h2 : Lsum.altDepth = L.altDepth := by
      simp [Lsum, DecisionList.altDepth_eq, DecisionList.outputs_eq, List.map_map,
        Function.comp_def]
    omega

end Papers.lipics_icalp_2026_148
