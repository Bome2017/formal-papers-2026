module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.MultiHeadSimulations

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.FinCases

/-!
# Witness Languages `L_rc` and `L_rcc` and `2-DFA` Recognizer for `L_rc`

Formalization of the five-symbol alphabet `{a, b, c, #, $}`, the witness languages `L_rc`
(`main.tex:534`) and `L_rcc` (`main.tex:545`), unique decomposition lemmas, determinism/halting
utilities for `PCFA` and `MultiHeadFA`, and the `2-DFA` recognizer for `L_rc` used for the
degree-2 separation.

## Main definitions

* `Sym5`: five-symbol alphabet `{a, b, c, #, $}`.
* `IsABWord`: predicate for words over `{a, b}*`.
* `langLrc`: `L_rc = { u # c^x v $ u # v | u, v ∈ {a, b}*, x ≥ 0 }`.
* `langLrcc`: `L_rcc = { u # c^x v $ v c^y # u | u, v ∈ {a, b}*, x, y ≥ 0 }`.
* `twoDFALrc`: explicit deterministic `2-DFA` recognizing `L_rc`.

## Main results

* `PCFA.Step.deterministic`, `PCFA.accepts_iff_of_reach_halt`,
  `MultiHeadFA.accepts_iff_of_reach_halt`.
* `wordLrcGen_mem_langLrc_iff`, `wordLrccGen_mem_langLrcc_iff`: unique decomposition lemmas.
* `lrc_mem_twoDFA`: `L_rc ∈ ℒ(2-DFA)`.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Determinism & halting helpers for `PCFA` and `MultiHeadFA` -/

/-- In a deterministic classical `PCFA(k)`, the step relation is functional. -/
theorem PCFA.Step.deterministic {k : ℕ} {α : Type u} {S : Type v}
    {A : PCFA k α S} (hdet : A.IsDeterministic) (ret : Bool)
    {c c₁ c₂ : PCFAConfig k α S} (h1 : A.Step ret c c₁) (h2 : A.Step ret c c₂) :
    c₁ = c₂ := by
  rw [PCFA.isDeterministic_iff] at hdet
  cases h1 with
  | ordinary hinn hstep1 =>
    cases h2 with
    | comm hres _ _ =>
      rcases hres with ⟨j, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, i, _, hqi⟩
      rcases hinn i with ⟨si, hsi⟩
      rw [hsi] at hqi; cases hqi
    | ordinary _ hstep2 =>
      apply PCFAConfig.ext <;> funext i
      · rcases hstep1 i with ⟨s1, hs1, h1'⟩
        rcases hstep2 i with ⟨s2, hs2, h2'⟩
        rw [hs1] at hs2
        cases PCFAState.state.inj hs2
        rcases hdet i s1 with ⟨heps, hsym, hexcl⟩
        rcases h1' with ⟨h1e, _⟩ | ⟨h1s, _⟩ <;> rcases h2' with ⟨h2e, _⟩ | ⟨h2s, _⟩
        · exact heps h1e h2e
        · rw [hexcl _ ⟨_, h1e⟩] at h2s; exact False.elim h2s
        · rw [hexcl _ ⟨_, h2e⟩] at h1s; exact False.elim h1s
        · exact hsym _ h1s h2s
      · rcases hstep1 i with ⟨s1, hs1, h1'⟩
        rcases hstep2 i with ⟨s2, hs2, h2'⟩
        rw [hs1] at hs2
        cases PCFAState.state.inj hs2
        rcases hdet i s1 with ⟨_, _, hexcl⟩
        rcases h1' with ⟨h1e, ht1⟩ | ⟨h1s, ht1⟩ <;> rcases h2' with ⟨h2e, ht2⟩ | ⟨h2s, ht2⟩
        · rw [ht1, ht2]
        · rw [hexcl _ ⟨_, h1e⟩] at h2s; exact False.elim h2s
        · rw [hexcl _ ⟨_, h2e⟩] at h1s; exact False.elim h1s
        · rw [ht1, ht2]
  | comm hres htape1 hst1 =>
    cases h2 with
    | ordinary hinn _ =>
      rcases hres with ⟨j, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, i, _, hqi⟩
      rcases hinn i with ⟨si, hsi⟩
      rw [hsi] at hqi; cases hqi
    | comm _ htape2 hst2 =>
      apply PCFAConfig.ext
      · funext i
        by_cases hr : ret = true ∧ c.IsAnsweredTarget i
        · rw [(hst1 i).1 hr, (hst2 i).1 hr]
        · have h1' := (hst1 i).2 hr
          have h2' := (hst2 i).2 hr
          cases hc : c.state i with
          | state s => simp only [hc] at h1' h2'; rw [h1', h2']
          | query j hne =>
            simp only [hc] at h1' h2'
            cases hcj : c.state j with
            | state sj => simp only [hcj] at h1' h2'; rw [h1', h2']
            | query _ _ => simp only [hcj] at h1' h2'; rw [h1', h2']
      · rw [htape1, htape2]

/-- An accepting configuration of a classical `PCFA` has no outgoing steps. -/
theorem PCFA.not_step_of_isAcceptingConfig {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) {c c' : PCFAConfig k α S}
    (hacc : A.IsAcceptingConfig c) (hstep : A.Step ret c c') : False := by
  rw [PCFA.isAcceptingConfig_iff] at hacc
  rcases hacc with ⟨hinn, i, s, hsi, _, heps, hsym⟩
  cases hstep with
  | ordinary _ hord =>
    rcases hord i with ⟨s', hs', h1 | h2⟩
    · rw [hsi] at hs'; cases PCFAState.state.inj hs'; rw [heps] at h1; exact h1.1
    · rw [hsi] at hs'; cases PCFAState.state.inj hs'; rw [hsym] at h2; exact h2.1
  | comm hres _ _ =>
    rcases hres with ⟨_, hj⟩
    rw [PCFAConfig.isAnsweredTarget_iff] at hj
    rcases hj with ⟨_, m, _, hqm⟩
    rcases hinn m with ⟨sm, hsm⟩
    rw [hsm] at hqm; cases hqm

/-- If a deterministic `PCFA` reaches a halting configuration `cEnd` from `initConfig w`, then
it accepts `w` iff `cEnd` is accepting. -/
theorem PCFA.accepts_iff_of_reach_halt {k : ℕ} {α : Type u} {S : Type v}
    {A : PCFA k α S} (hdet : A.IsDeterministic) (ret : Bool) {w : List α}
    {cEnd : PCFAConfig k α S}
    (hreach : Relation.ReflTransGen (A.Step ret) (A.initConfig w) cEnd)
    (hhalt : ∀ c', ¬ A.Step ret cEnd c') :
    A.Accepts ret w ↔ A.IsAcceptingConfig cEnd := by
  rw [PCFA.accepts_iff]
  constructor
  · rintro ⟨cAcc, hAccReach, hAcc⟩
    have hdet_eq : ∀ {x y z : PCFAConfig k α S},
        Relation.ReflTransGen (A.Step ret) x y →
        Relation.ReflTransGen (A.Step ret) x z →
        (∀ u, ¬ A.Step ret y u) →
        (∀ u, ¬ A.Step ret z u) →
        y = z := by
      intro x y z hxy hxz hy hz
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
        cases hxz using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hs _ => exact False.elim (hy _ hs)
      | head hs1 _ ih =>
        cases hxz using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (hz _ hs1)
        | head hs2 hrest2 =>
          rw [PCFA.Step.deterministic hdet ret hs1 hs2] at ih
          exact ih hrest2
    have heq := hdet_eq hreach hAccReach hhalt
      (fun _ hs => A.not_step_of_isAcceptingConfig ret hAcc hs)
    exact heq ▸ hAcc
  · intro hacc
    exact ⟨cEnd, hreach, hacc⟩

/-- An accepting configuration of a `MultiHeadFA` has no outgoing steps. -/
theorem MultiHeadFA.not_step_of_isAcceptingConfig {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) {c c' : MultiHeadFAConfig k α S}
    (hacc : M.IsAcceptingConfig c) (hstep : M.Step c c') : False := by
  rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
  rw [MultiHeadFA.step_iff] at hstep
  rcases hstep with ⟨d, hm, _⟩
  rw [hacc.2] at hm
  exact hm

/-- If a deterministic `MultiHeadFA` reaches a halting configuration `cEnd` from `initConfig w`,
then it accepts `w` iff `cEnd` is accepting. -/
theorem MultiHeadFA.accepts_iff_of_reach_halt {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} (hdet : M.IsDeterministic) {w : List α}
    {cEnd : MultiHeadFAConfig k α S}
    (hreach : Relation.ReflTransGen M.Step (M.initConfig w) cEnd)
    (hhalt : ∀ c', ¬ M.Step cEnd c') :
    M.Accepts w ↔ M.IsAcceptingConfig cEnd := by
  rw [MultiHeadFA.accepts_iff]
  constructor
  · rintro ⟨cAcc, hAccReach, hAcc⟩
    have hdet_eq : ∀ {x y z : MultiHeadFAConfig k α S},
        Relation.ReflTransGen M.Step x y →
        Relation.ReflTransGen M.Step x z →
        (∀ u, ¬ M.Step y u) →
        (∀ u, ¬ M.Step z u) →
        y = z := by
      intro x y z hxy hxz hy hz
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
        cases hxz using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hs _ => exact False.elim (hy _ hs)
      | head hs1 _ ih =>
        cases hxz using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (hz _ hs1)
        | head hs2 hrest2 =>
          rw [MultiHeadFA.Step.deterministic hdet hs1 hs2] at ih
          exact ih hrest2
    have heq := hdet_eq hreach hAccReach hhalt
      (fun _ hs => M.not_step_of_isAcceptingConfig hAcc hs)
    exact heq ▸ hAcc
  · intro hacc
    exact ⟨cEnd, hreach, hacc⟩

/-! ### Five-symbol alphabet and witness languages `L_rc` and `L_rcc` -/

/-- The five-symbol alphabet `{a, b, c, #, $}` used in Section 4 (`main.tex:534, 545`). -/
inductive Sym5 : Type
  | a
  | b
  | c
  | hash
  | dollar
  deriving DecidableEq, Repr

instance instFintypeSym5 : Fintype Sym5 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.val with
        | 0 => .a
        | 1 => .b
        | 2 => .c
        | 3 => .hash
        | _ => .dollar
      invFun := fun s => match s with
        | .a => ⟨0, by decide⟩
        | .b => ⟨1, by decide⟩
        | .c => ⟨2, by decide⟩
        | .hash => ⟨3, by decide⟩
        | .dollar => ⟨4, by decide⟩
      left_inv := fun i => by
        fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Predicate for words over `{a, b}*`. -/
def IsABWord (w : List Sym5) : Prop :=
  ∀ s ∈ w, s = .a ∨ s = .b

theorem isABWord_iff (w : List Sym5) :
    IsABWord w ↔ ∀ s ∈ w, s = .a ∨ s = .b := Iff.rfl

theorem isABWord_nil : IsABWord [] := fun _ h => False.elim (List.not_mem_nil h)

theorem isABWord_cons {s : Sym5} {w : List Sym5} :
    IsABWord (s :: w) ↔ (s = .a ∨ s = .b) ∧ IsABWord w := by
  simp only [IsABWord, List.mem_cons, forall_eq_or_imp]

theorem isABWord_append {u v : List Sym5} :
    IsABWord (u ++ v) ↔ IsABWord u ∧ IsABWord v := by
  simp only [IsABWord, List.mem_append, or_imp, forall_and]

theorem hash_not_mem_of_isABWord {w : List Sym5} (hw : IsABWord w) : Sym5.hash ∉ w := by
  intro h; rcases hw .hash h with h1 | h1 <;> cases h1

theorem dollar_not_mem_of_isABWord {w : List Sym5} (hw : IsABWord w) : Sym5.dollar ∉ w := by
  intro h; rcases hw .dollar h with h1 | h1 <;> cases h1

theorem c_not_mem_of_isABWord {w : List Sym5} (hw : IsABWord w) : Sym5.c ∉ w := by
  intro h; rcases hw .c h with h1 | h1 <;> cases h1

/-- Convert a Boolean word into a word over `{a, b}*`. -/
@[expose]
def ofBoolWord (bs : List Bool) : List Sym5 :=
  bs.map fun b => if b then .b else .a

theorem isABWord_ofBoolWord (bs : List Bool) : IsABWord (ofBoolWord bs) := by
  intro s hs
  rw [ofBoolWord, List.mem_map] at hs
  rcases hs with ⟨b, _, rfl⟩
  cases b <;> simp

theorem ofBoolWord_injective : Function.Injective ofBoolWord := by
  intro bs₁ bs₂ h
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp [ofBoolWord] at h
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp [ofBoolWord] at h
    | cons b₂ t₂ =>
      simp only [ofBoolWord, List.map_cons, List.cons.injEq] at h
      rcases h with ⟨hb, ht⟩
      have hbeq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      rw [hbeq, ih ht]

theorem length_ofBoolWord (bs : List Bool) : (ofBoolWord bs).length = bs.length := by
  simp [ofBoolWord]

/-- Canonical formatted word `u # c^x v $ u' # v'` for `L_rc`. -/
@[expose]
def wordLrcGen (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) : List Sym5 :=
  u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ [.hash] ++ v'

@[simp]
theorem length_wordLrcGen (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    (wordLrcGen u v x u' v').length =
      u.length + 1 + x + v.length + 1 + u'.length + 1 + v'.length := by
  simp only [wordLrcGen, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]

theorem wordLrcGen_eq_append_u (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    wordLrcGen u v x u' v' =
      u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v')))))) := by
  simp [wordLrcGen, List.append_assoc]

theorem wordLrcGen_split_u (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    wordLrcGen u v x u' v' =
      [] ++ u ++ ([.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ [.hash] ++ v') := by
  simp [wordLrcGen, List.append_assoc]

theorem wordLrcGen_split_v (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    wordLrcGen u v x u' v' =
      (u ++ [.hash] ++ List.replicate x .c) ++ v ++ ([.dollar] ++ u' ++ [.hash] ++ v') := by
  simp [wordLrcGen, List.append_assoc]

theorem wordLrcGen_split_u' (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    wordLrcGen u v x u' v' =
      (u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar]) ++ u' ++ ([.hash] ++ v') := by
  simp [wordLrcGen, List.append_assoc]

theorem wordLrcGen_split_v' (u v : List Sym5) (x : ℕ) (u' v' : List Sym5) :
    wordLrcGen u v x u' v' =
      (u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ [.hash]) ++ v' ++ [] := by
  simp [wordLrcGen, List.append_assoc]

/-- Canonical member word `u # c^x v $ u # v` of `L_rc`. -/
@[expose]
def wordLrc (u v : List Sym5) (x : ℕ) : List Sym5 :=
  wordLrcGen u v x u v

/-- The language `L_rc = { u # c^x v $ u # v | u, v ∈ {a, b}*, x ≥ 0 }` (`main.tex:534`). -/
def langLrc : Language Sym5 :=
  { w | ∃ u v x, IsABWord u ∧ IsABWord v ∧ w = wordLrc u v x }

theorem mem_langLrc_iff (w : List Sym5) :
    w ∈ langLrc ↔ ∃ u v x, IsABWord u ∧ IsABWord v ∧ w = wordLrc u v x := Iff.rfl

/-- Canonical formatted word `u # c^x v $ v' c^y # u'` for `L_rcc`. -/
@[expose]
def wordLrccGen (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ) (u' : List Sym5) :
    List Sym5 :=
  u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ v' ++ List.replicate y .c ++
    [.hash] ++ u'

@[simp]
theorem length_wordLrccGen (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ) (u' : List Sym5) :
    (wordLrccGen u v x v' y u').length =
      u.length + 1 + x + v.length + 1 + v'.length + y + 1 + u'.length := by
  simp only [wordLrccGen, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]

theorem wordLrccGen_eq_append_u (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ)
    (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      u ++ (.hash :: (List.replicate x .c ++
        (v ++ (.dollar :: (v' ++ (List.replicate y .c ++ (.hash :: u'))))))) := by
  simp [wordLrccGen, List.append_assoc]

theorem wordLrccGen_split_u (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ) (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      [] ++ u ++ ([.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ v' ++
        List.replicate y .c ++ [.hash] ++ u') := by
  simp [wordLrccGen, List.append_assoc]

theorem wordLrccGen_split_c1 (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ)
    (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      (u ++ [.hash]) ++ List.replicate x .c ++
        (v ++ [.dollar] ++ v' ++ List.replicate y .c ++ [.hash] ++ u') := by
  simp [wordLrccGen, List.append_assoc]

theorem wordLrccGen_split_v (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ) (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      (u ++ [.hash] ++ List.replicate x .c) ++ v ++
        ([.dollar] ++ v' ++ List.replicate y .c ++ [.hash] ++ u') := by
  simp [wordLrccGen, List.append_assoc]

theorem wordLrccGen_split_v' (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ)
    (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      (u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar]) ++ v' ++
        (List.replicate y .c ++ [.hash] ++ u') := by
  simp [wordLrccGen, List.append_assoc]

theorem wordLrccGen_split_u' (u v : List Sym5) (x : ℕ) (v' : List Sym5) (y : ℕ)
    (u' : List Sym5) :
    wordLrccGen u v x v' y u' =
      (u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ v' ++
        List.replicate y .c ++ [.hash]) ++ u' ++ [] := by
  simp [wordLrccGen, List.append_assoc]

/-- Canonical member word `u # c^x v $ v c^y # u` of `L_rcc`. -/
@[expose]
def wordLrcc (u v : List Sym5) (x y : ℕ) : List Sym5 :=
  wordLrccGen u v x v y u

/-- The language `L_rcc = { u # c^x v $ v c^y # u | u, v ∈ {a, b}*, x, y ≥ 0 }`
(`main.tex:545`). -/
def langLrcc : Language Sym5 :=
  { w | ∃ u v x y, IsABWord u ∧ IsABWord v ∧ w = wordLrcc u v x y }

theorem mem_langLrcc_iff (w : List Sym5) :
    w ∈ langLrcc ↔ ∃ u v x y, IsABWord u ∧ IsABWord v ∧ w = wordLrcc u v x y := Iff.rfl

/-! ### Unique decomposition lemmas for `wordLrcGen` and `wordLrccGen` -/

private theorem split_at_delim {α : Type*} {d : α} {l₁ l₂ r₁ r₂ : List α}
    (h1 : d ∉ l₁) (h2 : d ∉ l₂) (heq : l₁ ++ d :: r₁ = l₂ ++ d :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons b t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h2 (heq.1 ▸ List.mem_cons_self))
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h1 (heq.1.symm ▸ List.mem_cons_self))
    | cons b t₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have h1' : d ∉ t₁ := fun hm => h1 (List.mem_cons_of_mem _ hm)
      have h2' : d ∉ t₂ := fun hm => h2 (List.mem_cons_of_mem _ hm)
      rcases ih h1' h2' htail with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem split_replicate_c {x₁ x₂ : ℕ} {v₁ v₂ r₁ r₂ : List Sym5}
    (h1 : Sym5.c ∉ v₁) (h2 : Sym5.c ∉ v₂)
    (heq : List.replicate x₁ .c ++ v₁ ++ .dollar :: r₁ =
      List.replicate x₂ .c ++ v₂ ++ .dollar :: r₂) :
    x₁ = x₂ ∧ v₁ ++ .dollar :: r₁ = v₂ ++ .dollar :: r₂ := by
  induction x₁ generalizing x₂ with
  | zero =>
    cases x₂ with
    | zero => exact ⟨rfl, by simpa using heq⟩
    | succ x₂' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      cases v₁ with
      | nil => cases heq
      | cons s₁ t =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact False.elim (h1 (heq.1 ▸ List.mem_cons_self))
  | succ x₁' ih =>
    cases x₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      cases v₂ with
      | nil => cases heq
      | cons s₂ t =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact False.elim (h2 (heq.1.symm ▸ List.mem_cons_self))
    | succ x₂' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      rcases ih heq.2 with ⟨rfl, hrest⟩
      exact ⟨rfl, hrest⟩

private theorem split_ab_before_c_or_hash {v₁ v₂ : List Sym5} {y₁ y₂ : ℕ} {u₁ u₂ : List Sym5}
    (hv₁ : IsABWord v₁) (hv₂ : IsABWord v₂)
    (heq : v₁ ++ List.replicate y₁ .c ++ .hash :: u₁ =
      v₂ ++ List.replicate y₂ .c ++ .hash :: u₂) :
    v₁ = v₂ ∧ y₁ = y₂ ∧ u₁ = u₂ := by
  have hv : v₁ = v₂ ∧
      List.replicate y₁ .c ++ .hash :: u₁ = List.replicate y₂ .c ++ .hash :: u₂ := by
    induction v₁ generalizing v₂ with
    | nil =>
      cases v₂ with
      | nil => exact ⟨rfl, by simpa using heq⟩
      | cons s₂ t =>
        simp only [List.nil_append, List.cons_append] at heq
        have hb := (isABWord_cons.1 hv₂).1
        cases y₁ with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
          rcases hb with hb | hb <;> rw [hb] at heq <;> cases heq.1
        | succ y₁' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
          rcases hb with hb | hb <;> rw [hb] at heq <;> cases heq.1
    | cons s₁ t₁ ih =>
      cases v₂ with
      | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        have ha := (isABWord_cons.1 hv₁).1
        cases y₂ with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
          rcases ha with ha | ha <;> rw [ha] at heq <;> cases heq.1
        | succ y₂' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
          rcases ha with ha | ha <;> rw [ha] at heq <;> cases heq.1
      | cons s₂ t₂ =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        rcases ih (isABWord_cons.1 hv₁).2 (isABWord_cons.1 hv₂).2 htail with ⟨rfl, hrest⟩
        exact ⟨rfl, hrest⟩
  rcases hv with ⟨rfl, hrest⟩
  clear heq
  have hyu : y₁ = y₂ ∧ u₁ = u₂ := by
    induction y₁ generalizing y₂ with
    | zero =>
      cases y₂ with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at hrest
        exact ⟨rfl, hrest⟩
      | succ y₂' =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append, List.cons.injEq] at hrest
        cases hrest.1
    | succ y₁' ih =>
      cases y₂ with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append, List.cons.injEq] at hrest
        cases hrest.1
      | succ y₂' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hrest
        rcases ih hrest.2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  exact ⟨rfl, hyu⟩

/-- Unique decomposition for `wordLrcGen`: if two formatted words over `{a, b}*` are equal,
then all five components `(u, v, x, u', v')` coincide. -/
theorem wordLrcGen_inj {u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' : List Sym5} {x₁ x₂ : ℕ}
    (hu₁ : IsABWord u₁) (hv₁ : IsABWord v₁) (hu₁' : IsABWord u₁')
    (hu₂ : IsABWord u₂) (hv₂ : IsABWord v₂) (hu₂' : IsABWord u₂')
    (heq : wordLrcGen u₁ v₁ x₁ u₁' v₁' = wordLrcGen u₂ v₂ x₂ u₂' v₂') :
    u₁ = u₂ ∧ v₁ = v₂ ∧ x₁ = x₂ ∧ u₁' = u₂' ∧ v₁' = v₂' := by
  simp only [wordLrcGen, List.append_assoc, List.singleton_append] at heq
  rcases split_at_delim (hash_not_mem_of_isABWord hu₁) (hash_not_mem_of_isABWord hu₂) heq with
    ⟨rfl, h1⟩
  have h1' : List.replicate x₁ .c ++ v₁ ++ .dollar :: (u₁' ++ .hash :: v₁') =
      List.replicate x₂ .c ++ v₂ ++ .dollar :: (u₂' ++ .hash :: v₂') := by
    simpa [List.append_assoc] using h1
  rcases split_replicate_c (c_not_mem_of_isABWord hv₁) (c_not_mem_of_isABWord hv₂) h1' with
    ⟨rfl, h2⟩
  rcases split_at_delim (dollar_not_mem_of_isABWord hv₁) (dollar_not_mem_of_isABWord hv₂) h2 with
    ⟨rfl, h3⟩
  rcases split_at_delim (hash_not_mem_of_isABWord hu₁') (hash_not_mem_of_isABWord hu₂') h3 with
    ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Membership of a formatted word `u # c^x v $ u' # v'` in `langLrc` iff `u = u' ∧ v = v'`. -/
theorem wordLrcGen_mem_langLrc_iff {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') (hv' : IsABWord v') :
    wordLrcGen u v x u' v' ∈ langLrc ↔ u = u' ∧ v = v' := by
  rw [mem_langLrc_iff]
  constructor
  · rintro ⟨u₀, v₀, x₀, hu₀, hv₀, heq⟩
    rcases wordLrcGen_inj hu hv hu' hu₀ hv₀ hu₀ heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨u, v, x, hu, hv, rfl⟩

/-- Unique decomposition for `wordLrccGen`: if two formatted words over `{a, b}*` are equal,
then all six components `(u, v, x, v', y, u')` coincide. -/
theorem wordLrccGen_inj {u₁ v₁ v₁' u₁' u₂ v₂ v₂' u₂' : List Sym5} {x₁ y₁ x₂ y₂ : ℕ}
    (hu₁ : IsABWord u₁) (hv₁ : IsABWord v₁) (hv₁' : IsABWord v₁')
    (hu₂ : IsABWord u₂) (hv₂ : IsABWord v₂) (hv₂' : IsABWord v₂')
    (heq : wordLrccGen u₁ v₁ x₁ v₁' y₁ u₁' = wordLrccGen u₂ v₂ x₂ v₂' y₂ u₂') :
    u₁ = u₂ ∧ v₁ = v₂ ∧ x₁ = x₂ ∧ v₁' = v₂' ∧ y₁ = y₂ ∧ u₁' = u₂' := by
  simp only [wordLrccGen, List.append_assoc, List.singleton_append] at heq
  rcases split_at_delim (hash_not_mem_of_isABWord hu₁) (hash_not_mem_of_isABWord hu₂) heq with
    ⟨rfl, h1⟩
  have h1' : List.replicate x₁ .c ++ v₁ ++ .dollar ::
        (v₁' ++ List.replicate y₁ .c ++ .hash :: u₁') =
      List.replicate x₂ .c ++ v₂ ++ .dollar ::
        (v₂' ++ List.replicate y₂ .c ++ .hash :: u₂') := by
    simpa [List.append_assoc] using h1
  rcases split_replicate_c (c_not_mem_of_isABWord hv₁) (c_not_mem_of_isABWord hv₂) h1' with
    ⟨rfl, h2⟩
  rcases split_at_delim (dollar_not_mem_of_isABWord hv₁) (dollar_not_mem_of_isABWord hv₂) h2 with
    ⟨rfl, h3⟩
  rcases split_ab_before_c_or_hash hv₁' hv₂' h3 with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Membership of `u # c^x v $ v' c^y # u'` in `langLrcc` iff `u = u' ∧ v = v'`. -/
theorem wordLrccGen_mem_langLrcc_iff {u v v' u' : List Sym5} {x y : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hv' : IsABWord v') (hu' : IsABWord u') :
    wordLrccGen u v x v' y u' ∈ langLrcc ↔ u = u' ∧ v = v' := by
  rw [mem_langLrcc_iff]
  constructor
  · rintro ⟨u₀, v₀, x₀, y₀, hu₀, hv₀, heq⟩
    rcases wordLrccGen_inj hu hv hv' hu₀ hv₀ hv₀ heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨u, v, x, y, hu, hv, rfl⟩

/-! ### Explicit `2-DFA` recognizing `L_rc` (for the degree-2 strict inclusion) -/

section TwoDFALrc

/-- Control states for the deterministic 2-head FA recognizing `L_rc`. -/
inductive TwoLrcState : Type
  | scanU
  | scanC
  | scanV
  | cmpU
  | skipC
  | cmpV
  | accept
  deriving DecidableEq

instance instFiniteTwoLrcState : Finite TwoLrcState := by
  refine Finite.of_equiv (Fin 7) ?_
  exact
    { toFun := fun i => match i.val with
        | 0 => .scanU | 1 => .scanC | 2 => .scanV | 3 => .cmpU
        | 4 => .skipC | 5 => .cmpV | _ => .accept
      invFun := fun s => match s with
        | .scanU => ⟨0, by decide⟩ | .scanC => ⟨1, by decide⟩
        | .scanV => ⟨2, by decide⟩ | .cmpU => ⟨3, by decide⟩
        | .skipC => ⟨4, by decide⟩ | .cmpV => ⟨5, by decide⟩
        | .accept => ⟨6, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def mv2 (m0 m1 : Move) : Fin 2 → Move := fun i =>
  match i.val with
  | 0 => m0
  | _ => m1

/-- Deterministic 2-head finite automaton recognizing `L_rc`. -/
def twoDFALrc : MultiHeadFA 2 Sym5 TwoLrcState where
  δ := fun st syms =>
    let s0 := syms 0
    let s1 := syms 1
    match st with
    | .scanU =>
      match s1 with
      | .sym .a | .sym .b => {(.scanU, mv2 .stay .right)}
      | .sym .hash => {(.scanC, mv2 .stay .right)}
      | _ => ∅
    | .scanC =>
      match s1 with
      | .sym .c => {(.scanC, mv2 .stay .right)}
      | .sym .a | .sym .b => {(.scanV, mv2 .stay .right)}
      | .sym .dollar => {(.cmpU, mv2 .stay .right)}
      | _ => ∅
    | .scanV =>
      match s1 with
      | .sym .a | .sym .b => {(.scanV, mv2 .stay .right)}
      | .sym .dollar => {(.cmpU, mv2 .stay .right)}
      | _ => ∅
    | .cmpU =>
      match s0, s1 with
      | .sym .a, .sym .a => {(.cmpU, mv2 .right .right)}
      | .sym .b, .sym .b => {(.cmpU, mv2 .right .right)}
      | .sym .hash, .sym .hash => {(.skipC, mv2 .right .right)}
      | _, _ => ∅
    | .skipC =>
      match s0 with
      | .sym .c => {(.skipC, mv2 .right .stay)}
      | .sym .a | .sym .b | .sym .dollar => {(.cmpV, mv2 .stay .stay)}
      | _ => ∅
    | .cmpV =>
      match s0, s1 with
      | .sym .a, .sym .a => {(.cmpV, mv2 .right .right)}
      | .sym .b, .sym .b => {(.cmpV, mv2 .right .right)}
      | .sym .dollar, .eoi => {(.accept, mv2 .stay .stay)}
      | _, _ => ∅
    | .accept => ∅
  init := .scanU
  accept := {.accept}

theorem twoDFALrc_isDeterministic : twoDFALrc.IsDeterministic := by
  rw [MultiHeadFA.isDeterministic_iff]
  intro st syms
  cases st <;> dsimp only [twoDFALrc]
  · cases syms 1 with
    | eoi => exact Set.subsingleton_empty
    | sym s => cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases syms 1 with
    | eoi => exact Set.subsingleton_empty
    | sym s => cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases syms 1 with
    | eoi => exact Set.subsingleton_empty
    | sym s => cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases syms 0 with
    | eoi => exact Set.subsingleton_empty
    | sym s0 =>
      cases syms 1 with
      | eoi => cases s0 <;> exact Set.subsingleton_empty
      | sym s1 =>
        cases s0 <;> cases s1 <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases syms 0 with
    | eoi => exact Set.subsingleton_empty
    | sym s => cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases syms 0 with
    | eoi => exact Set.subsingleton_empty
    | sym s0 =>
      cases syms 1 with
      | eoi =>
        cases s0 <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
      | sym s1 =>
        cases s0 <;> cases s1 <;>
          first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · exact Set.subsingleton_empty

private def mk2Cfg (st : TwoLrcState) (t0 t1 : List Sym5) :
    MultiHeadFAConfig 2 Sym5 TwoLrcState where
  state := st
  tape := fun i => match i.val with | 0 => t0 | _ => t1

private theorem mv2_zero (m0 m1 : Move) : mv2 m0 m1 0 = m0 := rfl
private theorem mv2_one (m0 m1 : Move) : mv2 m0 m1 1 = m1 := rfl

private theorem twoDFALrc_step_mk {st st' : TwoLrcState} {t0 t1 : List Sym5} {m0 m1 : Move}
    (hmem : (st', mv2 m0 m1) ∈ twoDFALrc.δ st
      (fun i => headSym (match i.val with | 0 => t0 | _ => t1))) :
    twoDFALrc.Step (mk2Cfg st t0 t1)
      (mk2Cfg st' (advanceTape t0 m0) (advanceTape t1 m1)) := by
  refine (MultiHeadFA.step_iff _ _ _).2 ⟨mv2 m0 m1, hmem, fun i => ?_⟩
  fin_cases i <;> rfl

theorem twoDFALrc_language : twoDFALrc.language = langLrc := by
  ext w
  rw [MultiHeadFA.mem_language_iff, MultiHeadFA.accepts_iff, mem_langLrc_iff]
  constructor
  · -- Soundness: maintain exact prefix decomposition along any run of `twoDFALrc`
    rintro ⟨cEnd, hreach, hacc⟩
    rw [MultiHeadFA.isAcceptingConfig_iff] at hacc
    let Inv (c : MultiHeadFAConfig 2 Sym5 TwoLrcState) : Prop :=
      match c.state with
      | .scanU =>
        ∃ p, IsABWord p ∧ c.tape 0 = w ∧ w = p ++ c.tape 1
      | .scanC =>
        ∃ u x, IsABWord u ∧ c.tape 0 = w ∧
          w = u ++ [.hash] ++ List.replicate x .c ++ c.tape 1
      | .scanV =>
        ∃ u x v, IsABWord u ∧ IsABWord v ∧ c.tape 0 = w ∧
          w = u ++ [.hash] ++ List.replicate x .c ++ v ++ c.tape 1
      | .cmpU =>
        ∃ u₁ u₂ x v, IsABWord u₁ ∧ IsABWord u₂ ∧ IsABWord v ∧
          c.tape 0 = u₂ ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++
            u₁ ++ c.tape 1 ∧
          w = u₁ ++ u₂ ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++
            u₁ ++ c.tape 1
      | .skipC =>
        ∃ u x₁ x₂ v, IsABWord u ∧ IsABWord v ∧
          c.tape 0 = List.replicate x₂ .c ++ v ++ [.dollar] ++
            u ++ [.hash] ++ c.tape 1 ∧
          w = u ++ [.hash] ++ List.replicate (x₁ + x₂) .c ++ v ++ [.dollar] ++
            u ++ [.hash] ++ c.tape 1
      | .cmpV =>
        ∃ u x v₁ v₂, IsABWord u ∧ IsABWord v₁ ∧ IsABWord v₂ ∧
          c.tape 0 = v₂ ++ [.dollar] ++ u ++ [.hash] ++ v₁ ++ c.tape 1 ∧
          w = u ++ [.hash] ++ List.replicate x .c ++ v₁ ++ v₂ ++ [.dollar] ++
            u ++ [.hash] ++ v₁ ++ c.tape 1
      | .accept => ∃ u v x, IsABWord u ∧ IsABWord v ∧ w = wordLrc u v x
    have hinv : ∀ c₁ c₂, Relation.ReflTransGen twoDFALrc.Step c₁ c₂ → Inv c₁ → Inv c₂ := by
      intro c₁ c₂ hr
      induction hr with
      | refl => exact id
      | @tail cm cn _ hstep ih =>
        intro h1
        have hm := ih h1
        rw [MultiHeadFA.step_iff] at hstep
        rcases hstep with ⟨d, hδ, htp⟩
        have htp0 : cn.tape 0 = advanceTape (cm.tape 0) (d 0) :=
          htp 0
        have htp1 : cn.tape 1 = advanceTape (cm.tape 1) (d 1) :=
          htp 1
        cases hst : cm.state with
        | scanU =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨p, hp, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases h1t : cm.tape 1 with
          | nil => simp [h1t] at hδ
          | cons sym rest =>
            simp only [h1t, headSym_cons] at hδ
            cases sym with
            | a =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨p ++ [.a], isABWord_append.2 ⟨hp, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | b =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨p ++ [.b], isABWord_append.2 ⟨hp, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | hash =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨p, 0, hp, by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | c | dollar => exact False.elim hδ
        | scanC =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨u, x, hu, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases h1t : cm.tape 1 with
          | nil => simp [h1t] at hδ
          | cons sym rest =>
            simp only [h1t, headSym_cons] at hδ
            cases sym with
            | c =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x + 1, hu, by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t, mv2_one]
              simp only [advanceTape_cons_right, List.replicate_succ', List.append_assoc,
                List.singleton_append]
              rw [h1t] at hw
              simpa [List.append_assoc] using hw
            | a =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x, [.a], hu, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | b =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x, [.b], hu, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | dollar =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨[], u, x, [], isABWord_nil, hu, isABWord_nil, ?_, ?_⟩
              · rw [htp0, htp1, h1t]; simp [mv2_zero, mv2_one, ht0, hw, h1t,
                List.append_assoc]
              · rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | hash => exact False.elim hδ
        | scanV =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨u, x, v, hu, hv, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases h1t : cm.tape 1 with
          | nil => simp [h1t] at hδ
          | cons sym rest =>
            simp only [h1t, headSym_cons] at hδ
            cases sym with
            | a =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x, v ++ [.a], hu,
                isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | b =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x, v ++ [.b], hu,
                isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                by simpa [mv2_zero, ht0] using htp0, ?_⟩
              rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | dollar =>
              simp only [Set.mem_singleton_iff] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨[], u, x, v, isABWord_nil, hu, hv, ?_, ?_⟩
              · rw [htp0, htp1, h1t]; simp [mv2_zero, mv2_one, ht0, hw, h1t,
                List.append_assoc]
              · rw [htp1, h1t]; simp [mv2_one, hw, h1t, List.append_assoc]
            | c | hash => exact False.elim hδ
        | cmpU =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨u₁, u₂, x, v, hu₁, hu₂, hv, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases h1t : cm.tape 1 with
          | nil =>
            cases h0t : cm.tape 0 with
            | nil => simp [h0t, h1t] at hδ
            | cons s0 _ => cases s0 <;> simp [h0t, h1t] at hδ
          | cons s1 r1 =>
            cases hu2c : u₂ with
            | nil =>
              simp only [hu2c, List.nil_append, List.singleton_append] at ht0
              simp only [ht0, h1t, headSym_cons] at hδ
              cases s1 with
              | hash =>
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u₁, 0, x, v, hu₁, hv, ?_, ?_⟩
                · rw [htp0, htp1, ht0, h1t]; simp [mv2_zero, mv2_one,
                  List.append_assoc]
                · rw [htp1, h1t]; simp [mv2_one, hw, hu2c, h1t, List.append_assoc]
              | a | b | c | dollar => exact False.elim hδ
            | cons s0 t2 =>
              simp only [hu2c, List.cons_append] at ht0
              simp only [ht0, h1t, headSym_cons] at hδ
              have hs0 := (isABWord_cons.1 (hu2c ▸ hu₂)).1
              have ht2 := (isABWord_cons.1 (hu2c ▸ hu₂)).2
              rcases hs0 with rfl | rfl <;> cases s1 <;> try exact False.elim hδ
              · simp only [Set.mem_singleton_iff] at hδ
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u₁ ++ [.a], t2, x, v,
                  isABWord_append.2 ⟨hu₁, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩, ht2, hv,
                  ?_, ?_⟩
                · rw [htp0, htp1, ht0, h1t]; simp [mv2_zero, mv2_one,
                  List.append_assoc]
                · rw [htp1, h1t]; simp [mv2_one, hw, hu2c, h1t, List.append_assoc]
              · simp only [Set.mem_singleton_iff] at hδ
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u₁ ++ [.b], t2, x, v,
                  isABWord_append.2 ⟨hu₁, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩, ht2, hv,
                  ?_, ?_⟩
                · rw [htp0, htp1, ht0, h1t]; simp [mv2_zero, mv2_one,
                  List.append_assoc]
                · rw [htp1, h1t]; simp [mv2_one, hw, hu2c, h1t, List.append_assoc]
        | skipC =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨u, x₁, x₂, v, hu, hv, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases x₂ with
          | succ x₂' =>
            simp only [List.replicate_succ, List.cons_append] at ht0
            simp only [ht0, headSym_cons, Set.mem_singleton_iff] at hδ
            rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
            simp only [Inv, hcn]
            refine ⟨u, x₁ + 1, x₂', v, hu, hv, ?_, ?_⟩
            · rw [htp0, htp1, ht0]; simp [mv2_zero, mv2_one, List.append_assoc]
            · rw [htp1]; simp only [mv2_one, advanceTape_stay]
              have hadd : x₁ + 1 + x₂' = x₁ + (x₂' + 1) := by omega
              rw [hadd]; exact hw
          | zero =>
            simp only [List.replicate_zero, List.nil_append] at ht0
            cases hvc : v with
            | nil =>
              simp only [hvc, List.nil_append, List.singleton_append] at ht0
              simp only [ht0] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, x₁, [], [], hu, isABWord_nil, isABWord_nil, ?_, ?_⟩
              · rw [htp0, htp1, ht0]; simp [mv2_zero, mv2_one, List.append_assoc]
              · rw [htp1]; simpa [mv2_one, hvc] using hw
            | cons sv tv =>
              simp only [hvc, List.cons_append] at ht0
              have hsv := (isABWord_cons.1 (hvc ▸ hv)).1
              rcases hsv with rfl | rfl <;>
              · simp only [ht0, headSym_cons, Set.mem_singleton_iff] at hδ
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u, x₁, [], _ :: tv, hu, isABWord_nil, hvc ▸ hv, ?_, ?_⟩
                · rw [htp0, htp1, ht0]; simp [mv2_zero, mv2_one, List.append_assoc]
                · rw [htp1]; simpa [mv2_one, hvc] using hw
        | cmpV =>
          simp only [Inv, hst] at hm
          rcases hm with ⟨u, x, v₁, v₂, hu, hv₁, hv₂, ht0, hw⟩
          simp only [hst, twoDFALrc] at hδ
          cases hv2c : v₂ with
          | nil =>
            simp only [hv2c, List.nil_append, List.singleton_append] at ht0
            simp only [ht0] at hδ
            cases h1t : cm.tape 1 with
            | nil =>
              simp only [h1t] at hδ
              rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
              simp only [Inv, hcn]
              refine ⟨u, v₁, x, hu, hv₁, ?_⟩
              simpa [wordLrc, wordLrcGen, hv2c, h1t, List.append_assoc] using hw
            | cons s1 r1 =>
              simp only [h1t] at hδ
              cases s1 <;> exact False.elim hδ
          | cons s0 t2 =>
            simp only [hv2c, List.cons_append] at ht0
            have hs0 := (isABWord_cons.1 (hv2c ▸ hv₂)).1
            have ht2 := (isABWord_cons.1 (hv2c ▸ hv₂)).2
            cases h1t : cm.tape 1 with
            | nil =>
              simp only [ht0, h1t, headSym_cons, headSym_nil] at hδ
              rcases hs0 with rfl | rfl <;> exact False.elim hδ
            | cons s1 r1 =>
              simp only [ht0, h1t, headSym_cons] at hδ
              cases s0 <;> cases s1 <;> try exact False.elim hδ
              · simp only [Set.mem_singleton_iff] at hδ
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u, x, v₁ ++ [.a], t2, hu,
                  isABWord_append.2 ⟨hv₁, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩, ht2,
                  ?_, ?_⟩
                · rw [htp0, htp1, ht0, h1t]; simp [mv2_zero, mv2_one,
                  List.append_assoc]
                · rw [htp1, h1t]; simp [mv2_one, hw, hv2c, h1t, List.append_assoc]
              · simp only [Set.mem_singleton_iff] at hδ
                rcases Prod.mk.inj hδ with ⟨hcn, rfl⟩
                simp only [Inv, hcn]
                refine ⟨u, x, v₁ ++ [.b], t2, hu,
                  isABWord_append.2 ⟨hv₁, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩, ht2,
                  ?_, ?_⟩
                · rw [htp0, htp1, ht0, h1t]; simp [mv2_zero, mv2_one,
                  List.append_assoc]
                · rw [htp1, h1t]; simp [mv2_one, hw, hv2c, h1t, List.append_assoc]
        | accept => simp [hst, twoDFALrc] at hδ
    have hEnd := hinv _ _ hreach ⟨[], isABWord_nil, rfl, rfl⟩
    have hst : cEnd.state = .accept := hacc.1
    simpa [Inv, hst] using hEnd
  · -- Completeness: directly simulate `twoDFALrc` on `w = u # c^x v $ u # v`
    rintro ⟨u, v, x, hu, hv, rfl⟩
    let w := wordLrc u v x
    -- Phase 1a: scan `u`
    have hScanU : ∀ u₁ r, IsABWord u₁ →
        Relation.ReflTransGen twoDFALrc.Step (mk2Cfg .scanU w (u₁ ++ r)) (mk2Cfg .scanU w r) := by
      intro u₁ r hu₁
      induction u₁ with
      | nil => exact .refl
      | cons s t ih =>
        rcases (isABWord_cons.1 hu₁) with ⟨rfl | rfl, ht⟩
        · exact .head (twoDFALrc_step_mk (m0 := .stay) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
        · exact .head (twoDFALrc_step_mk (m0 := .stay) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
    -- Phase 1b: scan `c^x`
    have hScanC : ∀ x' r,
        Relation.ReflTransGen twoDFALrc.Step
          (mk2Cfg .scanC w (List.replicate x' .c ++ r)) (mk2Cfg .scanC w r) := by
      intro x' r
      induction x' with
      | zero => exact .refl
      | succ x' ih =>
        exact .head (twoDFALrc_step_mk (m0 := .stay) (m1 := .right)
          (by simp [twoDFALrc, List.replicate_succ])) ih
    -- Phase 1c: scan `v` from `scanC` or `scanV`
    have hScanV : ∀ v₁ r, IsABWord v₁ →
        Relation.ReflTransGen twoDFALrc.Step (mk2Cfg .scanV w (v₁ ++ r)) (mk2Cfg .scanV w r) := by
      intro v₁ r hv₁
      induction v₁ with
      | nil => exact .refl
      | cons s t ih =>
        rcases (isABWord_cons.1 hv₁) with ⟨rfl | rfl, ht⟩
        · exact .head (twoDFALrc_step_mk (m0 := .stay) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
        · exact .head (twoDFALrc_step_mk (m0 := .stay) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
    -- Phase 2: compare `u`
    have hCmpU : ∀ u₁ r₀ r₁, IsABWord u₁ →
        Relation.ReflTransGen twoDFALrc.Step
          (mk2Cfg .cmpU (u₁ ++ r₀) (u₁ ++ r₁)) (mk2Cfg .cmpU r₀ r₁) := by
      intro u₁ r₀ r₁ hu₁
      induction u₁ with
      | nil => exact .refl
      | cons s t ih =>
        rcases (isABWord_cons.1 hu₁) with ⟨rfl | rfl, ht⟩
        · exact .head (twoDFALrc_step_mk (m0 := .right) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
        · exact .head (twoDFALrc_step_mk (m0 := .right) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
    -- Phase 3: skip `c^x`
    have hSkipC : ∀ x' r₀ r₁,
        Relation.ReflTransGen twoDFALrc.Step
          (mk2Cfg .skipC (List.replicate x' .c ++ r₀) r₁) (mk2Cfg .skipC r₀ r₁) := by
      intro x' r₀ r₁
      induction x' with
      | zero => exact .refl
      | succ x' ih =>
        exact .head (twoDFALrc_step_mk (m0 := .right) (m1 := .stay)
          (by simp [twoDFALrc, List.replicate_succ])) ih
    -- Phase 4: compare `v`
    have hCmpV : ∀ v₁ r₀ r₁, IsABWord v₁ →
        Relation.ReflTransGen twoDFALrc.Step
          (mk2Cfg .cmpV (v₁ ++ r₀) (v₁ ++ r₁)) (mk2Cfg .cmpV r₀ r₁) := by
      intro v₁ r₀ r₁ hv₁
      induction v₁ with
      | nil => exact .refl
      | cons s t ih =>
        rcases (isABWord_cons.1 hv₁) with ⟨rfl | rfl, ht⟩
        · exact .head (twoDFALrc_step_mk (m0 := .right) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
        · exact .head (twoDFALrc_step_mk (m0 := .right) (m1 :=
          .right) (by simp [twoDFALrc]))
            (ih ht)
    have hinit : twoDFALrc.initConfig w = mk2Cfg .scanU w w := by
      apply MultiHeadFAConfig.ext
      · rfl
      · funext i; fin_cases i <;> rfl
    have htoCmpU : Relation.ReflTransGen twoDFALrc.Step
        (mk2Cfg .scanU w w) (mk2Cfg .cmpU w (u ++ [.hash] ++ v)) := by
      have hw1 : w =
        u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u ++ [.hash] ++ v))))) := by
        simp [w, wordLrc, wordLrcGen, List.append_assoc]
      have h1 : Relation.ReflTransGen twoDFALrc.Step
          (mk2Cfg .scanU w w)
          (mk2Cfg .scanC w (List.replicate x .c ++ (v ++ (.dollar :: (u ++ [.hash] ++ v))))) := by
        rw [show mk2Cfg .scanU w w =
          mk2Cfg .scanU w
            (u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u ++ [.hash] ++ v))))))
          from by rw [← hw1]]
        exact (hScanU u _ hu).tail
          (twoDFALrc_step_mk (m0 := .stay) (m1 := .right) (by simp [twoDFALrc]))
      have h2 := h1.trans (hScanC x (v ++ (.dollar :: (u ++ [.hash] ++ v))))
      cases hvc : v with
      | nil =>
        rw [hvc] at h2
        simp only [List.nil_append] at h2
        exact h2.tail (twoDFALrc_step_mk (m0 := .stay) (m1 :=
          .right) (by simp [twoDFALrc]))
      | cons sv tv =>
        rw [hvc] at h2
        have hstep1 : twoDFALrc.Step
            (mk2Cfg .scanC w (sv :: (tv ++ .dollar :: (u ++ [.hash] ++ (sv :: tv)))))
            (mk2Cfg .scanV w (tv ++ .dollar :: (u ++ [.hash] ++ (sv :: tv)))) := by
          rcases (isABWord_cons.1 (hvc ▸ hv)).1 with rfl | rfl <;>
            exact twoDFALrc_step_mk (m0 := .stay) (m1 := .right) (by simp [twoDFALrc])
        have h3 := (h2.tail hstep1).trans
          (hScanV tv (.dollar :: (u ++ [.hash] ++ (sv :: tv))) (isABWord_cons.1 (hvc ▸ hv)).2)
        have h4 : Relation.ReflTransGen twoDFALrc.Step (mk2Cfg .scanU w w)
            (mk2Cfg .cmpU w (u ++ [.hash] ++ (sv :: tv))) :=
          h3.tail (twoDFALrc_step_mk (st' := .cmpU) (m0 := .stay) (m1 := .right)
            (by simp [twoDFALrc]))
        simpa [hvc] using h4
    have htoSkipC : Relation.ReflTransGen twoDFALrc.Step
        (mk2Cfg .cmpU w (u ++ [.hash] ++ v))
        (mk2Cfg .skipC (List.replicate x .c ++ (v ++ .dollar :: (u ++ [.hash] ++ v))) v) := by
      have hw2 : w =
        u ++ (.hash :: (List.replicate x .c ++ (v ++ .dollar :: (u ++ [.hash] ++ v)))) := by
        simp [w, wordLrc, wordLrcGen, List.append_assoc]
      rw [show mk2Cfg .cmpU w (u ++ [.hash] ++ v) =
        mk2Cfg .cmpU
          (u ++ (.hash :: (List.replicate x .c ++ (v ++ .dollar :: (u ++ [.hash] ++ v)))))
          (u ++ (.hash :: v)) from by rw [← hw2]; simp [List.append_assoc]]
      exact (hCmpU u _ _ hu).tail
        (twoDFALrc_step_mk (m0 := .right) (m1 := .right) (by simp [twoDFALrc]))
    have htoCmpV : Relation.ReflTransGen twoDFALrc.Step
        (mk2Cfg .skipC (List.replicate x .c ++ (v ++ .dollar :: (u ++ [.hash] ++ v))) v)
        (mk2Cfg .cmpV (v ++ .dollar :: (u ++ [.hash] ++ v)) v) := by
      refine (hSkipC x _ _).tail ?_
      cases hvc : v with
      | nil =>
        exact twoDFALrc_step_mk (m0 := .stay) (m1 := .stay) (by simp [twoDFALrc])
      | cons sv tv =>
        rcases (isABWord_cons.1 (hvc ▸ hv)).1 with rfl | rfl <;>
          exact twoDFALrc_step_mk (m0 := .stay) (m1 := .stay) (by simp [twoDFALrc])
    have htoAcc : Relation.ReflTransGen twoDFALrc.Step
        (mk2Cfg .cmpV (v ++ .dollar :: (u ++ [.hash] ++ v)) v)
        (mk2Cfg .accept (.dollar :: (u ++ [.hash] ++ v)) []) := by
      have hcmp := hCmpV v (.dollar :: (u ++ [.hash] ++ v)) [] hv
      simp only [List.append_nil] at hcmp
      exact hcmp.tail (twoDFALrc_step_mk (m0 := .stay) (m1 := .stay) (by simp [twoDFALrc]))
    refine ⟨mk2Cfg .accept (.dollar :: (u ++ [.hash] ++ v)) [],
      hinit ▸ ((htoCmpU.trans htoSkipC).trans htoCmpV).trans htoAcc, ?_⟩
    rw [MultiHeadFA.isAcceptingConfig_iff]
    exact ⟨rfl, rfl⟩

/-- `L_rc ∈ ℒ(2-DFA)` (witnessing the strict inclusion `ℒ(nfDCPCFA(2)) ⊂ ℒ(2-DFA)`). -/
theorem lrc_mem_twoDFA : langLrc ∈ kDFALang 2 Sym5 := by
  rw [mem_kDFALang_iff]
  exact ⟨TwoLrcState, inferInstance, twoDFALrc, twoDFALrc_isDeterministic, twoDFALrc_language⟩

end TwoDFALrc

/-! ### Proposition 1 (`main.tex:536-542`): `L_rc ∈ ℒ(DCPCFA(k))` for all `k ≥ 3` -/

end Papers.arxiv_2606_26684
