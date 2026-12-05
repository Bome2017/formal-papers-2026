module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.List.Basic

/-!
# Crossing-String Rewriting Lower Bound

This module formalizes the crossing-string rewriting system and its monotonicity and normal-form
theorems from Section 3.2 (`main.tex:278-380`) of Guilherme D. da Fonseca, Fabien Feschet, and
Yan Gerard, *Shadoks Approach to Parallel Reconfiguration of Triangulations* (`arXiv:2603.21293`):

* Theorem (`\label{temp0}`, `main.tex:312-314`): subword monotonicity `b(s) ≤ b(s')`.
* Corollary (`\label{temp1}`, `main.tex:353-355`): shortest rewriting sequences need no
  length-increasing replacement.
* Corollary (`\label{temp2}`, `main.tex:360-362`): disproof of the literal all-steps two-extreme
  statement (which fails at length `3`, where the two extreme left-hand sides overlap, and at the
  final step `◁▷ → ∅`) together with the sharp repaired normal-form theorem (two extreme
  replacements whenever length `≥ 4`, one when length `= 3`, and `◁▷ → ∅` when length `= 2`).

## Main definitions

* `Papers.arxiv_2603_21293.CrossingSym`: the 4-symbol alphabet `{◁, ▷, ▼, ▲}`.
* `Papers.arxiv_2603_21293.IsWellFormed`: valid crossing strings `∅` or `◁ w ▷`.
* `Papers.arxiv_2603_21293.IsSubword`: deleting interior `▼, ▲` symbols in order.
* `Papers.arxiv_2603_21293.RewriteRule`, `StepChunk`, `ParallelRewrite`, `RewriteSeq`,
  `minRewriteLen` (`b(s)`).

## Main results

* `Papers.arxiv_2603_21293.minRewriteLen_le_of_isSubword`.
* `Papers.arxiv_2603_21293.exists_shortest_noIncreasing`.
* `Papers.arxiv_2603_21293.not_hasTwoExtremeStep_len_three` and
  `Papers.arxiv_2603_21293.not_allTwoExtreme_of_ne_nil` (disproof of literal `\label{temp2}`).
* `Papers.arxiv_2603_21293.exists_shortest_extreme_normalForm` (sharp repair of `\label{temp2}`).
-/

public section

namespace Papers.arxiv_2603_21293

/-! ### Alphabet, Well-Formed Strings, and Subwords -/

/-- The four-symbol crossing-string alphabet `{◁, ▷, ▼, ▲}` (`main.tex:278`). -/
inductive CrossingSym where
  | left
  | right
  | up
  | down
  deriving DecidableEq, Repr

/-- Predicate characterizing interior triangle symbols `▼` (`up`) and `▲` (`down`). -/
@[expose] def CrossingSym.isInterior : CrossingSym → Bool
  | .up => true
  | .down => true
  | .left => false
  | .right => false

/-- A string is **well-formed** if it is empty (`∅`) or of the form `◁ w ▷` with all symbols
of `w` in `{▼, ▲}`. -/
def IsWellFormed (s : List CrossingSym) : Prop :=
  s = [] ∨ ∃ w : List CrossingSym, (∀ c ∈ w, c.isInterior = true) ∧ s = .left :: w ++ [.right]

/-- The empty string is well-formed. -/
theorem isWellFormed_nil : IsWellFormed [] := Or.inl rfl

/-- Any string `◁ w ▷` whose interior symbols all lie in `{▼, ▲}` is well-formed. -/
theorem isWellFormed_of_interior {w : List CrossingSym} (hw : ∀ c ∈ w, c.isInterior = true) :
    IsWellFormed (.left :: w ++ [.right]) :=
  Or.inr ⟨w, hw, rfl⟩

/-- `s` is a **subword** of `s'` (`main.tex:309`) if `s` is obtained from `s'` by deleting
zero or more `▼, ▲` symbols without changing the order of the remaining symbols. -/
inductive IsSubword : List CrossingSym → List CrossingSym → Prop
  | nil : IsSubword [] []
  | keep (c : CrossingSym) {s s' : List CrossingSym} :
      IsSubword s s' → IsSubword (c :: s) (c :: s')
  | dropUp {s s' : List CrossingSym} :
      IsSubword s s' → IsSubword s (.up :: s')
  | dropDown {s s' : List CrossingSym} :
      IsSubword s s' → IsSubword s (.down :: s')

/-- Reflexivity of `IsSubword`. -/
theorem IsSubword.refl (s : List CrossingSym) : IsSubword s s := by
  induction s with
  | nil => exact .nil
  | cons c s ih => exact .keep c ih

/-- Transitivity of `IsSubword`. -/
theorem IsSubword.trans {s₁ s₂ s₃ : List CrossingSym}
    (h₁ : IsSubword s₁ s₂) (h₂ : IsSubword s₂ s₃) : IsSubword s₁ s₃ := by
  induction h₂ generalizing s₁ with
  | nil => exact h₁
  | keep c _ ih =>
    cases h₁ with
    | keep _ h => exact .keep c (ih h)
    | dropUp h => exact .dropUp (ih h)
    | dropDown h => exact .dropDown (ih h)
  | dropUp _ ih => exact .dropUp (ih h₁)
  | dropDown _ ih => exact .dropDown (ih h₁)

/-- Concatenation preserves `IsSubword`. -/
theorem IsSubword.append {s₁ s₂ t₁ t₂ : List CrossingSym}
    (hs : IsSubword s₁ s₂) (ht : IsSubword t₁ t₂) : IsSubword (s₁ ++ t₁) (s₂ ++ t₂) := by
  induction hs with
  | nil => simpa using ht
  | keep c _ ih => exact .keep c ih
  | dropUp _ ih => exact .dropUp ih
  | dropDown _ ih => exact .dropDown ih

/-- Only the empty string is a subword of `[]`. -/
@[simp]
theorem isSubword_nil_right_iff {s : List CrossingSym} : IsSubword s [] ↔ s = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

/-- Splitting a subword along an append decomposition of the ambient string. -/
theorem isSubword_append_right_iff {s u v : List CrossingSym} :
    IsSubword s (u ++ v) ↔ ∃ s₁ s₂, s = s₁ ++ s₂ ∧ IsSubword s₁ u ∧ IsSubword s₂ v := by
  induction u generalizing s with
  | nil =>
    refine ⟨fun h ↦ ⟨[], s, rfl, .nil, h⟩, ?_⟩
    rintro ⟨s₁, s₂, rfl, h1, h2⟩
    rcases isSubword_nil_right_iff.mp h1 with rfl
    exact h2
  | cons c u ih =>
    constructor
    · intro h
      cases h with
      | keep _ h' =>
        obtain ⟨s₁, s₂, rfl, h1, h2⟩ := ih.mp h'
        exact ⟨c :: s₁, s₂, rfl, .keep c h1, h2⟩
      | dropUp h' =>
        obtain ⟨s₁, s₂, rfl, h1, h2⟩ := ih.mp h'
        exact ⟨s₁, s₂, rfl, .dropUp h1, h2⟩
      | dropDown h' =>
        obtain ⟨s₁, s₂, rfl, h1, h2⟩ := ih.mp h'
        exact ⟨s₁, s₂, rfl, .dropDown h1, h2⟩
    · rintro ⟨s₁, s₂, rfl, h1, h2⟩
      exact h1.append h2

/-! ### Rewriting Rules and Parallel Rewritings -/

/-- The single-flip replacement rules of Section 3.2 (`main.tex:288-301`), including both
forward (non-increasing) rules and reverse (length-increasing) rules. -/
inductive RewriteRule where
  | extLeftDown | extLeftUp | extDownRight | extUpRight
  | mergeDown | mergeUp | swapUpDown | swapDownUp | finalInsert
  | revLeftDown | revLeftUp | revDownRight | revUpRight | revMergeDown | revMergeUp
  deriving DecidableEq, Repr

/-- Left-hand side substring of a replacement rule. -/
@[expose] def RewriteRule.lhs : RewriteRule → List CrossingSym
  | .extLeftDown => [.left, .down]
  | .extLeftUp => [.left, .up]
  | .extDownRight => [.down, .right]
  | .extUpRight => [.up, .right]
  | .mergeDown => [.down, .down]
  | .mergeUp => [.up, .up]
  | .swapUpDown => [.up, .down]
  | .swapDownUp => [.down, .up]
  | .finalInsert => [.left, .right]
  | .revLeftDown => [.left]
  | .revLeftUp => [.left]
  | .revDownRight => [.right]
  | .revUpRight => [.right]
  | .revMergeDown => [.down]
  | .revMergeUp => [.up]

/-- Right-hand side substring of a replacement rule. -/
@[expose] def RewriteRule.rhs : RewriteRule → List CrossingSym
  | .extLeftDown => [.left]
  | .extLeftUp => [.left]
  | .extDownRight => [.right]
  | .extUpRight => [.right]
  | .mergeDown => [.down]
  | .mergeUp => [.up]
  | .swapUpDown => [.down, .up]
  | .swapDownUp => [.up, .down]
  | .finalInsert => []
  | .revLeftDown => [.left, .down]
  | .revLeftUp => [.left, .up]
  | .revDownRight => [.down, .right]
  | .revUpRight => [.up, .right]
  | .revMergeDown => [.down, .down]
  | .revMergeUp => [.up, .up]

/-- Whether a replacement rule is one of the four extreme replacements (`main.tex:288-291`). -/
@[expose] def RewriteRule.isExtreme : RewriteRule → Bool
  | .extLeftDown | .extLeftUp | .extDownRight | .extUpRight => true
  | _ => false

/-- Whether a replacement rule is a left extreme replacement (`◁▼ → ◁` or `◁▲ → ◁`). -/
@[expose] def RewriteRule.isLeftExtreme : RewriteRule → Bool
  | .extLeftDown | .extLeftUp => true
  | _ => false

/-- Whether a replacement rule has RHS strictly longer than LHS (`main.tex:354`). -/
@[expose] def RewriteRule.isIncreasing (r : RewriteRule) : Bool :=
  decide (r.lhs.length < r.rhs.length)

/-- An atomic unit of a parallel rewriting step: either an untouched symbol or a rule. -/
inductive StepChunk where
  | stay (c : CrossingSym)
  | rule (r : RewriteRule)
  deriving DecidableEq, Repr

/-- Input substring consumed by a `StepChunk`. -/
@[expose] def StepChunk.lhs : StepChunk → List CrossingSym
  | .stay c => [c]
  | .rule r => r.lhs

/-- Output substring produced by a `StepChunk`. -/
@[expose] def StepChunk.rhs : StepChunk → List CrossingSym
  | .stay c => [c]
  | .rule r => r.rhs

/-- Whether a chunk is an extreme replacement. -/
@[expose] def StepChunk.isExtreme : StepChunk → Bool
  | .stay _ => false
  | .rule r => r.isExtreme

/-- Whether a chunk is a length-increasing replacement. -/
@[expose] def StepChunk.isIncreasing : StepChunk → Bool
  | .stay _ => false
  | .rule r => r.isIncreasing

/-- Input string of a parallel rewriting decomposition. -/
@[expose] def stepInput (chunks : List StepChunk) : List CrossingSym :=
  chunks.flatMap StepChunk.lhs

/-- Output string of a parallel rewriting decomposition. -/
@[expose] def stepOutput (chunks : List StepChunk) : List CrossingSym :=
  chunks.flatMap StepChunk.rhs

/-- Input substring of a `stay` chunk. -/
@[simp] theorem StepChunk.lhs_stay (c : CrossingSym) : (StepChunk.stay c).lhs = [c] := rfl

/-- Input substring of a `rule` chunk. -/
@[simp] theorem StepChunk.lhs_rule (r : RewriteRule) : (StepChunk.rule r).lhs = r.lhs := rfl

/-- Output substring of a `stay` chunk. -/
@[simp] theorem StepChunk.rhs_stay (c : CrossingSym) : (StepChunk.stay c).rhs = [c] := rfl

/-- Output substring of a `rule` chunk. -/
@[simp] theorem StepChunk.rhs_rule (r : RewriteRule) : (StepChunk.rule r).rhs = r.rhs := rfl

/-- Input string of the empty chunk list. -/
@[simp] theorem stepInput_nil : stepInput [] = [] := rfl

/-- Input string of a cons chunk list. -/
@[simp] theorem stepInput_cons (ch : StepChunk) (rest : List StepChunk) :
    stepInput (ch :: rest) = ch.lhs ++ stepInput rest := rfl

/-- Input string distributes over list concatenation. -/
@[simp] theorem stepInput_append (cs₁ cs₂ : List StepChunk) :
    stepInput (cs₁ ++ cs₂) = stepInput cs₁ ++ stepInput cs₂ :=
  List.flatMap_append

/-- Input string of a singleton chunk list. -/
theorem stepInput_singleton (ch : StepChunk) : stepInput [ch] = ch.lhs := by
  simp [stepInput]

/-- Output string of the empty chunk list. -/
@[simp] theorem stepOutput_nil : stepOutput [] = [] := rfl

/-- Output string of a cons chunk list. -/
@[simp] theorem stepOutput_cons (ch : StepChunk) (rest : List StepChunk) :
    stepOutput (ch :: rest) = ch.rhs ++ stepOutput rest := rfl

/-- Output string distributes over list concatenation. -/
@[simp] theorem stepOutput_append (cs₁ cs₂ : List StepChunk) :
    stepOutput (cs₁ ++ cs₂) = stepOutput cs₁ ++ stepOutput cs₂ :=
  List.flatMap_append

/-- Output string of a singleton chunk list. -/
theorem stepOutput_singleton (ch : StepChunk) : stepOutput [ch] = ch.rhs := by
  simp [stepOutput]

/-- Parallel rewriting `s ⇒ s'` (`main.tex:303`): applying a disjoint collection of replacements
simultaneously to `s` to obtain `s'`. -/
def ParallelRewrite (s s' : List CrossingSym) : Prop :=
  ∃ chunks : List StepChunk, stepInput chunks = s ∧ stepOutput chunks = s'

/-- Constructor for `ParallelRewrite` from an explicit chunk decomposition. -/
theorem parallelRewrite_intro {s s' : List CrossingSym} (chunks : List StepChunk)
    (hin : stepInput chunks = s) (hout : stepOutput chunks = s') :
    ParallelRewrite s s' :=
  ⟨chunks, hin, hout⟩

/-- Parallel rewriting using no length-increasing replacement (`main.tex:354`). -/
def NonIncRewrite (s s' : List CrossingSym) : Prop :=
  ∃ chunks : List StepChunk,
    (∀ ch ∈ chunks, ch.isIncreasing = false) ∧
    stepInput chunks = s ∧ stepOutput chunks = s'

/-- Parallel rewriting containing at least two extreme replacements. -/
def HasTwoExtremeStep (s s' : List CrossingSym) : Prop :=
  ∃ chunks : List StepChunk,
    2 ≤ (chunks.filter StepChunk.isExtreme).length ∧
    stepInput chunks = s ∧ stepOutput chunks = s'

/-- Non-increasing parallel rewriting containing at least two extreme replacements. -/
def NonIncTwoExtremeStep (s s' : List CrossingSym) : Prop :=
  ∃ chunks : List StepChunk,
    (∀ ch ∈ chunks, ch.isIncreasing = false) ∧
    2 ≤ (chunks.filter StepChunk.isExtreme).length ∧
    stepInput chunks = s ∧ stepOutput chunks = s'

/-- Non-increasing parallel rewriting containing at least one extreme replacement. -/
def NonIncOneExtremeStep (s s' : List CrossingSym) : Prop :=
  ∃ chunks : List StepChunk,
    (∀ ch ∈ chunks, ch.isIncreasing = false) ∧
    1 ≤ (chunks.filter StepChunk.isExtreme).length ∧
    stepInput chunks = s ∧ stepOutput chunks = s'

/-- A rewriting sequence of length `ℓ` from `s` ending at `∅` (`main.tex:304`). -/
inductive RewriteSeq : List CrossingSym → ℕ → Prop
  | nil : RewriteSeq [] 0
  | step {s s' : List CrossingSym} {ℓ : ℕ} :
      ParallelRewrite s s' → RewriteSeq s' ℓ → RewriteSeq s (ℓ + 1)

/-- A rewriting sequence of length `ℓ` from `s` to `∅` using no length-increasing replacements. -/
inductive NonIncRewriteSeq : List CrossingSym → ℕ → Prop
  | nil : NonIncRewriteSeq [] 0
  | step {s s' : List CrossingSym} {ℓ : ℕ} :
      NonIncRewrite s s' → NonIncRewriteSeq s' ℓ → NonIncRewriteSeq s (ℓ + 1)

/-- A rewriting sequence of length `ℓ` from `s` to `∅` in which every rewriting contains at least
two extreme replacements (the literal condition of Corollary `\label{temp2}`, `main.tex:361`). -/
inductive AllTwoExtremeSeq : List CrossingSym → ℕ → Prop
  | nil : AllTwoExtremeSeq [] 0
  | step {s s' : List CrossingSym} {ℓ : ℕ} :
      HasTwoExtremeStep s s' → AllTwoExtremeSeq s' ℓ → AllTwoExtremeSeq s (ℓ + 1)

/-- Sharp normal-form rewriting sequence: no length-increasing replacements, two extreme
replacements whenever `4 ≤ s.length`, one extreme replacement whenever `s.length = 3`, and
the final insertion `◁▷ → ∅` whenever `s.length = 2`. -/
inductive ExtremeNormalSeq : List CrossingSym → ℕ → Prop
  | nil : ExtremeNormalSeq [] 0
  | step_two : ExtremeNormalSeq [.left, .right] 1
  | step_three {s s' : List CrossingSym} {ℓ : ℕ} :
      s.length = 3 → NonIncOneExtremeStep s s' → ExtremeNormalSeq s' ℓ →
      ExtremeNormalSeq s (ℓ + 1)
  | step_ge_four {s s' : List CrossingSym} {ℓ : ℕ} :
      4 ≤ s.length → NonIncTwoExtremeStep s s' → ExtremeNormalSeq s' ℓ →
      ExtremeNormalSeq s (ℓ + 1)

/-- Every `NonIncRewriteSeq` is a `RewriteSeq`. -/
theorem NonIncRewriteSeq.toRewriteSeq {s : List CrossingSym} {ℓ : ℕ}
    (h : NonIncRewriteSeq s ℓ) : RewriteSeq s ℓ := by
  induction h with
  | nil => exact .nil
  | step hr _ ih =>
    rcases hr with ⟨chunks, _, hin, hout⟩
    exact .step ⟨chunks, hin, hout⟩ ih

/-- Every `ExtremeNormalSeq` is a `NonIncRewriteSeq`. -/
theorem ExtremeNormalSeq.toNonIncRewriteSeq {s : List CrossingSym} {ℓ : ℕ}
    (h : ExtremeNormalSeq s ℓ) : NonIncRewriteSeq s ℓ := by
  induction h with
  | nil => exact .nil
  | step_two =>
    refine .step ⟨[.rule .finalInsert], ?_, rfl, rfl⟩ .nil
    intro ch hch; simp only [List.mem_singleton] at hch; subst hch; rfl
  | step_three _ hr _ ih =>
    rcases hr with ⟨chunks, hni, _, hin, hout⟩
    exact .step ⟨chunks, hni, hin, hout⟩ ih
  | step_ge_four _ hr _ ih =>
    rcases hr with ⟨chunks, hni, _, hin, hout⟩
    exact .step ⟨chunks, hni, hin, hout⟩ ih

/-- `b(s)` (`main.tex:305`): the length of the shortest rewriting sequence from `s` to `∅`. -/
noncomputable def minRewriteLen (s : List CrossingSym) : ℕ :=
  sInf { ℓ : ℕ | RewriteSeq s ℓ }

/-- Upper bound on `minRewriteLen` from any witnessing rewriting sequence. -/
theorem minRewriteLen_le {s : List CrossingSym} {ℓ : ℕ} (h : RewriteSeq s ℓ) :
    minRewriteLen s ≤ ℓ :=
  Nat.sInf_le h

/-- The empty string has minimum rewriting length `0`. -/
@[simp]
theorem minRewriteLen_nil : minRewriteLen [] = 0 :=
  Nat.eq_zero_of_le_zero (minRewriteLen_le .nil)

/-- Attainment of `minRewriteLen` whenever a rewriting sequence exists. -/
theorem exists_shortest_rewriteSeq {s : List CrossingSym} (h : ∃ ℓ, RewriteSeq s ℓ) :
    RewriteSeq s (minRewriteLen s) :=
  Nat.sInf_mem (s := { ℓ : ℕ | RewriteSeq s ℓ }) h

/-- Every well-formed string admits a rewriting sequence to `∅`. -/
theorem exists_rewriteSeq_of_isWellFormed {s : List CrossingSym} (hs : IsWellFormed s) :
    ∃ ℓ, RewriteSeq s ℓ := by
  rcases hs with rfl | ⟨w, hw, rfl⟩
  · exact ⟨0, .nil⟩
  · induction w with
    | nil => exact ⟨1, .step ⟨[.rule .finalInsert], rfl, rfl⟩ .nil⟩
    | cons c w ih =>
      have hc : c.isInterior = true := hw c (List.mem_cons_self ..)
      obtain ⟨ℓ, hℓ⟩ := ih (fun x hx ↦ hw x (List.mem_cons_of_mem c hx))
      have hstay : ∀ l : List CrossingSym,
          stepInput (l.map StepChunk.stay) = l ∧ stepOutput (l.map StepChunk.stay) = l := by
        intro l
        induction l with
        | nil => exact ⟨rfl, rfl⟩
        | cons a l ihl =>
          exact ⟨by simp [StepChunk.lhs, ihl.1], by simp [StepChunk.rhs, ihl.2]⟩
      have hstep : ParallelRewrite (.left :: c :: w ++ [.right]) (.left :: w ++ [.right]) := by
        have hs' := hstay w
        cases c with
        | up =>
          refine ⟨.rule .extLeftUp :: (w ++ [CrossingSym.right]).map StepChunk.stay, ?_, ?_⟩
          · simp [StepChunk.lhs, RewriteRule.lhs, hs'.1]
          · simp [StepChunk.rhs, RewriteRule.rhs, hs'.2]
        | down =>
          refine ⟨.rule .extLeftDown :: (w ++ [CrossingSym.right]).map StepChunk.stay, ?_, ?_⟩
          · simp [StepChunk.lhs, RewriteRule.lhs, hs'.1]
          · simp [StepChunk.rhs, RewriteRule.rhs, hs'.2]
        | left | right => simp [CrossingSym.isInterior] at hc
      exact ⟨ℓ + 1, .step hstep hℓ⟩

/-! ### Theorem 4 and Corollary 5 -/

private lemma subword_step_chunk {ch : StepChunk} {u : List CrossingSym}
    (hu : IsSubword u ch.lhs) :
    ∃ chunks' : List StepChunk,
      (∀ c ∈ chunks', c.isIncreasing = false) ∧
      stepInput chunks' = u ∧ IsSubword (stepOutput chunks') ch.rhs := by
  cases ch with
  | stay c =>
    cases hu with
    | keep _ h =>
      rcases isSubword_nil_right_iff.mp h with rfl
      exact ⟨[.stay c], by simp [StepChunk.isIncreasing], rfl, IsSubword.refl [c]⟩
    | dropUp h =>
      rcases isSubword_nil_right_iff.mp h with rfl
      exact ⟨[], by simp, rfl, .dropUp .nil⟩
    | dropDown h =>
      rcases isSubword_nil_right_iff.mp h with rfl
      exact ⟨[], by simp, rfl, .dropDown .nil⟩
  | rule r =>
    cases r with
    | extLeftDown =>
      cases hu with | keep _ h1 => cases h1 with
      | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.rule .extLeftDown], by decide, rfl, IsSubword.refl _⟩
      | dropDown h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.stay .left], by decide, rfl, IsSubword.refl _⟩
    | extLeftUp =>
      cases hu with | keep _ h1 => cases h1 with
      | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.rule .extLeftUp], by decide, rfl, IsSubword.refl _⟩
      | dropUp h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.stay .left], by decide, rfl, IsSubword.refl _⟩
    | extDownRight =>
      cases hu with
      | keep _ h1 => cases h1 with | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.rule .extDownRight], by decide, rfl, IsSubword.refl _⟩
      | dropDown h1 => cases h1 with | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.stay .right], by decide, rfl, IsSubword.refl _⟩
    | extUpRight =>
      cases hu with
      | keep _ h1 => cases h1 with | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.rule .extUpRight], by decide, rfl, IsSubword.refl _⟩
      | dropUp h1 => cases h1 with | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.stay .right], by decide, rfl, IsSubword.refl _⟩
    | mergeDown =>
      cases hu with
      | keep _ h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.rule .mergeDown], by decide, rfl, IsSubword.refl _⟩
        | dropDown h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .down], by decide, rfl, IsSubword.refl _⟩
      | dropDown h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .down], by decide, rfl, IsSubword.refl _⟩
        | dropDown h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[], by simp, rfl, .dropDown .nil⟩
    | mergeUp =>
      cases hu with
      | keep _ h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.rule .mergeUp], by decide, rfl, IsSubword.refl _⟩
        | dropUp h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .up], by decide, rfl, IsSubword.refl _⟩
      | dropUp h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .up], by decide, rfl, IsSubword.refl _⟩
        | dropUp h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[], by simp, rfl, .dropUp .nil⟩
    | swapUpDown =>
      cases hu with
      | keep _ h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.rule .swapUpDown], by decide, rfl, IsSubword.refl _⟩
        | dropDown h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .up], by decide, rfl, .dropDown (.keep .up .nil)⟩
      | dropUp h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .down], by decide, rfl, .keep .down (.dropUp .nil)⟩
        | dropDown h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[], by simp, rfl, .dropDown (.dropUp .nil)⟩
    | swapDownUp =>
      cases hu with
      | keep _ h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.rule .swapDownUp], by decide, rfl, IsSubword.refl _⟩
        | dropUp h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .down], by decide, rfl, .dropUp (.keep .down .nil)⟩
      | dropDown h1 => cases h1 with
        | keep _ h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[.stay .up], by decide, rfl, .keep .up (.dropDown .nil)⟩
        | dropUp h2 =>
          rcases isSubword_nil_right_iff.mp h2 with rfl
          exact ⟨[], by simp, rfl, .dropUp (.dropDown .nil)⟩
    | finalInsert =>
      cases hu with | keep _ h1 => cases h1 with | keep _ h2 =>
        rcases isSubword_nil_right_iff.mp h2 with rfl
        exact ⟨[.rule .finalInsert], by decide, rfl, .nil⟩
    | revLeftDown =>
      cases hu with | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .left], by decide, rfl, .keep .left (.dropDown .nil)⟩
    | revLeftUp =>
      cases hu with | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .left], by decide, rfl, .keep .left (.dropUp .nil)⟩
    | revDownRight =>
      cases hu with | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .right], by decide, rfl, .dropDown (.keep .right .nil)⟩
    | revUpRight =>
      cases hu with | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .right], by decide, rfl, .dropUp (.keep .right .nil)⟩
    | revMergeDown =>
      cases hu with
      | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .down], by decide, rfl, .keep .down (.dropDown .nil)⟩
      | dropDown h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[], by simp, rfl, .dropDown (.dropDown .nil)⟩
    | revMergeUp =>
      cases hu with
      | keep _ h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[.stay .up], by decide, rfl, .keep .up (.dropUp .nil)⟩
      | dropUp h1 =>
        rcases isSubword_nil_right_iff.mp h1 with rfl
        exact ⟨[], by simp, rfl, .dropUp (.dropUp .nil)⟩

/-- Single-step subword simulation producing a non-increasing parallel rewriting. -/
theorem parallelRewrite_subword_nonInc {s s' t' : List CrossingSym}
    (hsub : IsSubword s s') (hstep : ParallelRewrite s' t') :
    ∃ t : List CrossingSym, NonIncRewrite s t ∧ IsSubword t t' := by
  rcases hstep with ⟨chunks, rfl, rfl⟩
  induction chunks generalizing s with
  | nil =>
    rcases isSubword_nil_right_iff.mp hsub with rfl
    exact ⟨[], ⟨[], by simp, rfl, rfl⟩, .nil⟩
  | cons ch rest ih =>
    simp only [stepInput, List.flatMap_cons] at hsub
    obtain ⟨u, v, rfl, hu, hv⟩ := isSubword_append_right_iff.mp hsub
    obtain ⟨c₁, hni₁, hin₁, hout₁⟩ := subword_step_chunk hu
    obtain ⟨t₂, ⟨c₂, hni₂, hin₂, hout₂⟩, hsub₂⟩ := ih hv
    refine ⟨stepOutput c₁ ++ t₂, ⟨c₁ ++ c₂, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hni₁ x hx
      · exact hni₂ x hx
    · simp only [stepInput, List.flatMap_append]
      exact congrArg₂ (· ++ ·) hin₁ hin₂
    · simp only [stepOutput, List.flatMap_append]
      exact congrArg₂ (· ++ ·) rfl hout₂
    · simp only [stepOutput, List.flatMap_cons]
      exact hout₁.append hsub₂

/-- Multi-step subword simulation producing a non-increasing sequence of equal length. -/
theorem nonIncRewriteSeq_of_isSubword {s s' : List CrossingSym} {ℓ : ℕ}
    (hsub : IsSubword s s') (hseq : RewriteSeq s' ℓ) : NonIncRewriteSeq s ℓ := by
  induction hseq generalizing s with
  | nil =>
    rcases isSubword_nil_right_iff.mp hsub with rfl
    exact .nil
  | step hstep _ ih =>
    obtain ⟨t, hni, hsub_t⟩ := parallelRewrite_subword_nonInc hsub hstep
    exact .step hni (ih hsub_t)

/-- **Theorem 4 (`\label{temp0}`, `main.tex:312-314`)**: if `s` is a subword of `s'` (and `s'`
admits a rewriting sequence to `∅`), then `b(s) ≤ b(s')`. -/
theorem minRewriteLen_le_of_isSubword {s s' : List CrossingSym}
    (hsub : IsSubword s s') (hreach : ∃ ℓ, RewriteSeq s' ℓ) :
    minRewriteLen s ≤ minRewriteLen s' :=
  minRewriteLen_le (nonIncRewriteSeq_of_isSubword hsub
    (exists_shortest_rewriteSeq hreach)).toRewriteSeq

/-- **Theorem 4** specialized to well-formed strings. -/
theorem minRewriteLen_le_of_isSubword_wellFormed {s s' : List CrossingSym}
    (hsub : IsSubword s s') (hwf : IsWellFormed s') :
    minRewriteLen s ≤ minRewriteLen s' :=
  minRewriteLen_le_of_isSubword hsub (exists_rewriteSeq_of_isWellFormed hwf)

/-- **Corollary 5 (`\label{temp1}`, `main.tex:353-355`)**: for every string `s` admitting a
rewriting sequence to `∅`, there exists a shortest rewriting sequence from `s` that uses no
replacement with right-hand side longer than left-hand side. -/
theorem exists_shortest_noIncreasing {s : List CrossingSym} (hreach : ∃ ℓ, RewriteSeq s ℓ) :
    NonIncRewriteSeq s (minRewriteLen s) :=
  nonIncRewriteSeq_of_isSubword (IsSubword.refl s) (exists_shortest_rewriteSeq hreach)

/-! ### Corollary 6: Literal Disproof and Sharp Repair -/

private lemma extreme_chunk_lhs_length {ch : StepChunk} (h : ch.isExtreme = true) :
    ch.lhs.length = 2 := by
  cases ch with
  | stay _ => simp [StepChunk.isExtreme] at h
  | rule r => cases r <;> simp [StepChunk.isExtreme, RewriteRule.isExtreme, StepChunk.lhs,
      RewriteRule.lhs] at h ⊢

private lemma stepInput_length_ge_two_mul_extreme (chunks : List StepChunk) :
    2 * (chunks.filter StepChunk.isExtreme).length ≤ (stepInput chunks).length := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [stepInput_cons, List.length_append, List.filter_cons]
    split_ifs with h
    · have h2 := extreme_chunk_lhs_length h
      simp only [List.length_cons]
      omega
    · omega

/-- **Disproof of literal Corollary 6 (`\label{temp2}`, `main.tex:360-362`) at length `3`**:
on `[◁, ▼, ▷]` (well-formed, length `3`), no single parallel rewriting can contain two extreme
replacements. -/
theorem not_hasTwoExtremeStep_len_three :
    ¬ ∃ s', HasTwoExtremeStep [.left, .up, .right] s' := by
  rintro ⟨s', chunks, h2, hin, -⟩
  have hlen := stepInput_length_ge_two_mul_extreme chunks
  rw [hin] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- No parallel rewriting ending at `[]` can contain two extreme replacements. -/
theorem not_hasTwoExtremeStep_to_nil {s : List CrossingSym} :
    ¬ HasTwoExtremeStep s [] := by
  rintro ⟨chunks, h2, -, hout⟩
  have hno_ext : ∀ ch ∈ chunks, ch.isExtreme = false := by
    intro ch hch
    have hmem : ∀ x ∈ ch.rhs, x ∈ stepOutput chunks :=
      fun x hx ↦ List.mem_flatMap.mpr ⟨ch, hch, hx⟩
    have hrhs : ch.rhs = [] := by
      cases h : ch.rhs with
      | nil => rfl
      | cons a l =>
        have ha := hmem a (by simp [h])
        rw [hout] at ha; simp at ha
    cases ch with
    | stay _ => rfl
    | rule r =>
      cases r <;> simp [StepChunk.rhs, RewriteRule.rhs] at hrhs
      simp [StepChunk.isExtreme, RewriteRule.isExtreme]
  have hfilt : chunks.filter StepChunk.isExtreme = [] := by
    rw [List.filter_eq_nil_iff]
    intro ch hch; simp [hno_ext ch hch]
  rw [hfilt] at h2; simp at h2

/-- **Disproof of literal Corollary 6 (`\label{temp2}`, `main.tex:360-362`) for every nonempty
string**: no rewriting sequence from any nonempty string `s` to `∅` can use two extreme
replacements at every step. -/
theorem not_allTwoExtreme_of_ne_nil {s : List CrossingSym} (hne : s ≠ []) :
    ¬ ∃ ℓ, AllTwoExtremeSeq s ℓ := by
  rintro ⟨ℓ, hseq⟩
  induction hseq with
  | nil => exact hne rfl
  | @step s s' ℓ hstep hrest ih =>
    cases hrest with
    | nil => exact not_hasTwoExtremeStep_to_nil hstep
    | step hstep' _ =>
      exact ih (by
        rintro rfl
        rcases hstep' with ⟨chunks, h2, hin, -⟩
        have hlen := stepInput_length_ge_two_mul_extreme chunks
        rw [hin] at hlen; simp at hlen; omega)

/-- Non-vacuity witness for the literal Corollary 6 disproof. -/
theorem len_three_wellFormed_witness :
    IsWellFormed [.left, .up, .right] ∧ ([CrossingSym.left, .up, .right]).length = 3 ∧
      ¬ ∃ ℓ, AllTwoExtremeSeq [.left, .up, .right] ℓ :=
  ⟨Or.inr ⟨[.up], by simp [CrossingSym.isInterior], rfl⟩, rfl,
    not_allTwoExtreme_of_ne_nil (by decide)⟩

/-! ### Sharp Repair of Corollary 6 via Mirror Symmetry -/

private lemma chunk_lhs_ne_nil (ch : StepChunk) : ch.lhs ≠ [] := by
  cases ch with
  | stay _ => simp [StepChunk.lhs]
  | rule r => cases r <;> simp [StepChunk.lhs, RewriteRule.lhs]

private lemma stepInput_eq_nil_iff (cs : List StepChunk) : stepInput cs = [] ↔ cs = [] := by
  cases cs with
  | nil => simp [stepInput]
  | cons ch rest =>
    simp only [stepInput, List.flatMap_cons, List.append_eq_nil_iff, List.cons_ne_nil, iff_false]
    exact fun h ↦ chunk_lhs_ne_nil ch h.1

private lemma nonInc_tail_wf {cs : List StepChunk} {u : List CrossingSym}
    (hcs : ∀ ch ∈ cs, ch.isIncreasing = false)
    (hu : ∀ c ∈ u, c.isInterior = true)
    (hin : stepInput cs = u ++ [.right]) :
    ∃ u' : List CrossingSym, (∀ c ∈ u', c.isInterior = true) ∧
      stepOutput cs = u' ++ [.right] := by
  induction cs generalizing u with
  | nil =>
    simp [stepInput] at hin
  | cons ch cs' ih =>
    have hch_ni := hcs ch (List.mem_cons_self ..)
    have hcs'_ni : ∀ x ∈ cs', x.isIncreasing = false :=
      fun x hx ↦ hcs x (List.mem_cons_of_mem ch hx)
    rw [stepInput_cons] at hin
    cases ch with
    | stay a =>
      simp only [StepChunk.lhs, List.singleton_append] at hin
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hin
        rcases hin with ⟨rfl, hcs0⟩
        rcases (stepInput_eq_nil_iff cs').mp hcs0 with rfl
        exact ⟨[], by simp, by simp [StepChunk.rhs]⟩
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at hin
        rcases hin with ⟨rfl, hrest_eq⟩
        obtain ⟨v', hv', hv'_eq⟩ :=
          ih hcs'_ni (fun c hc ↦ hu c (List.mem_cons_of_mem a hc)) hrest_eq
        refine ⟨a :: v', ?_, by simp [StepChunk.rhs, hv'_eq]⟩
        intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · exact hu c (List.mem_cons_self ..)
        · exact hv' c hc
    | rule r =>
      cases r with
      | revLeftDown | revLeftUp | revDownRight | revUpRight | revMergeDown | revMergeUp =>
        simp [StepChunk.isIncreasing, RewriteRule.isIncreasing, RewriteRule.lhs,
          RewriteRule.rhs] at hch_ni
      | extLeftDown | extLeftUp | finalInsert =>
        cases u with
        | nil => simp [StepChunk.lhs, RewriteRule.lhs] at hin
        | cons b u' =>
          simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.cons.injEq] at hin
          have := hu b (List.mem_cons_self ..)
          rw [← hin.1] at this; simp [CrossingSym.isInterior] at this
      | extDownRight | extUpRight =>
        cases u with
        | nil => simp [StepChunk.lhs, RewriteRule.lhs] at hin
        | cons b u' =>
          cases u' with
          | nil =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hin
            rcases (stepInput_eq_nil_iff cs').mp hin.2.2 with rfl
            exact ⟨[], by simp, by simp [StepChunk.rhs, RewriteRule.rhs]⟩
          | cons c u'' =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hin
            have := hu c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [← hin.2.1] at this; simp [CrossingSym.isInterior] at this
      | mergeDown | mergeUp | swapUpDown | swapDownUp =>
        cases u with
        | nil => simp [StepChunk.lhs, RewriteRule.lhs] at hin
        | cons b u' =>
          cases u' with
          | nil => simp [StepChunk.lhs, RewriteRule.lhs] at hin
          | cons c u'' =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hin
            obtain ⟨v', hv', hv'_eq⟩ := ih hcs'_ni
              (fun x hx ↦ hu x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hin.2.2
            solve
            | exact ⟨.down :: v', fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ rfl) (hv' x),
                by simp only [stepOutput_cons, StepChunk.rhs, RewriteRule.rhs, hv'_eq]; rfl⟩
            | exact ⟨.up :: v', fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ rfl) (hv' x),
                by simp only [stepOutput_cons, StepChunk.rhs, RewriteRule.rhs, hv'_eq]; rfl⟩
            | exact ⟨.down :: .up :: v', fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · rfl
                  · exact (List.mem_cons.mp hx).elim (· ▸ rfl) (hv' x),
                by simp only [stepOutput_cons, StepChunk.rhs, RewriteRule.rhs, hv'_eq]; rfl⟩
            | exact ⟨.up :: .down :: v', fun x hx ↦ by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · rfl
                  · exact (List.mem_cons.mp hx).elim (· ▸ rfl) (hv' x),
                by simp only [stepOutput_cons, StepChunk.rhs, RewriteRule.rhs, hv'_eq]; rfl⟩

private lemma nonInc_preserves_wellFormed {s s' : List CrossingSym}
    (hwf : IsWellFormed s) (hstep : NonIncRewrite s s') : IsWellFormed s' := by
  rcases hstep with ⟨chunks, hni, hin, hout⟩
  rcases hwf with rfl | ⟨w, hw, hs⟩
  · rcases (stepInput_eq_nil_iff chunks).mp hin with rfl
    left; exact hout.symm
  · cases chunks with
    | nil => rw [hs] at hin; simp at hin
    | cons ch₁ rest =>
      have h1_ni := hni ch₁ (List.mem_cons_self ..)
      have hrest_ni : ∀ ch ∈ rest, ch.isIncreasing = false :=
        fun ch hch ↦ hni ch (List.mem_cons_of_mem ch₁ hch)
      rw [stepInput_cons, hs] at hin
      cases ch₁ with
      | stay a =>
        simp only [StepChunk.lhs, List.cons_append, List.cons.injEq] at hin
        rcases hin with ⟨rfl, hrest⟩
        obtain ⟨u', hu', hu'_eq⟩ := nonInc_tail_wf hrest_ni hw hrest
        exact Or.inr ⟨u', hu', by rw [← hout]; simp [StepChunk.rhs, hu'_eq]⟩
      | rule r =>
        cases r with
        | revLeftDown | revLeftUp | revDownRight | revUpRight | revMergeDown | revMergeUp =>
          simp [StepChunk.isIncreasing, RewriteRule.isIncreasing, RewriteRule.lhs,
            RewriteRule.rhs] at h1_ni
        | extDownRight | extUpRight | mergeDown | mergeUp | swapUpDown | swapDownUp =>
          simp [StepChunk.lhs, RewriteRule.lhs] at hin
        | finalInsert =>
          cases w with
          | nil =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hin
            rcases (stepInput_eq_nil_iff rest).mp hin with rfl
            left; rw [← hout]; simp [StepChunk.rhs, RewriteRule.rhs]
          | cons b w' =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hin
            have := hw b (List.mem_cons_self ..)
            rw [← hin.1] at this; simp [CrossingSym.isInterior] at this
        | extLeftDown | extLeftUp =>
          cases w with
          | nil => simp [StepChunk.lhs, RewriteRule.lhs] at hin
          | cons b w' =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hin
            obtain ⟨u', hu', hu'_eq⟩ := nonInc_tail_wf hrest_ni
              (fun c hc ↦ hw c (List.mem_cons_of_mem _ hc)) hin.2
            exact Or.inr ⟨u', hu', by rw [← hout]; simp [StepChunk.rhs, RewriteRule.rhs, hu'_eq]⟩

/-- Mirror involution on symbols swapping `◁ ↔ ▷`. -/
private def symMirror : CrossingSym → CrossingSym
  | .left => .right
  | .right => .left
  | .up => .up
  | .down => .down

private def ruleMirror : RewriteRule → RewriteRule
  | .extLeftDown => .extDownRight
  | .extLeftUp => .extUpRight
  | .extDownRight => .extLeftDown
  | .extUpRight => .extLeftUp
  | .mergeDown => .mergeDown
  | .mergeUp => .mergeUp
  | .swapUpDown => .swapDownUp
  | .swapDownUp => .swapUpDown
  | .finalInsert => .finalInsert
  | .revLeftDown => .revDownRight
  | .revLeftUp => .revUpRight
  | .revDownRight => .revLeftDown
  | .revUpRight => .revLeftUp
  | .revMergeDown => .revMergeDown
  | .revMergeUp => .revMergeUp

private def chunkMirror : StepChunk → StepChunk
  | .stay c => .stay (symMirror c)
  | .rule r => .rule (ruleMirror r)

private def strMirror (s : List CrossingSym) : List CrossingSym :=
  (s.map symMirror).reverse

private def chunksMirror (cs : List StepChunk) : List StepChunk :=
  (cs.map chunkMirror).reverse

private lemma symMirror_invol (c : CrossingSym) : symMirror (symMirror c) = c := by
  cases c <;> rfl

private lemma strMirror_invol (s : List CrossingSym) : strMirror (strMirror s) = s := by
  simp [strMirror, List.map_reverse, List.map_map, Function.comp_def, symMirror_invol]

private lemma chunkMirror_lhs (ch : StepChunk) :
    (chunkMirror ch).lhs = strMirror ch.lhs := by
  cases ch with
  | stay c => cases c <;> rfl
  | rule r => cases r <;> rfl

private lemma chunkMirror_rhs (ch : StepChunk) :
    (chunkMirror ch).rhs = strMirror ch.rhs := by
  cases ch with
  | stay c => cases c <;> rfl
  | rule r => cases r <;> rfl

private lemma chunkMirror_isIncreasing (ch : StepChunk) :
    (chunkMirror ch).isIncreasing = ch.isIncreasing := by
  cases ch with
  | stay c => rfl
  | rule r => cases r <;> rfl

private lemma chunkMirror_isExtreme (ch : StepChunk) :
    (chunkMirror ch).isExtreme = ch.isExtreme := by
  cases ch with
  | stay c => rfl
  | rule r => cases r <;> rfl

private lemma stepInput_chunksMirror (cs : List StepChunk) :
    stepInput (chunksMirror cs) = strMirror (stepInput cs) := by
  induction cs with
  | nil => rfl
  | cons ch rest ih =>
    simp only [chunksMirror, List.map_cons, List.reverse_cons, stepInput_append, stepInput_cons,
      stepInput_nil, List.append_nil, chunkMirror_lhs]
    change stepInput (chunksMirror rest) ++ strMirror ch.lhs = strMirror (ch.lhs ++ stepInput rest)
    rw [ih]
    simp [strMirror]

private lemma stepOutput_chunksMirror (cs : List StepChunk) :
    stepOutput (chunksMirror cs) = strMirror (stepOutput cs) := by
  induction cs with
  | nil => rfl
  | cons ch rest ih =>
    simp only [chunksMirror, List.map_cons, List.reverse_cons, stepOutput_append, stepOutput_cons,
      stepOutput_nil, List.append_nil, chunkMirror_rhs]
    change stepOutput (chunksMirror rest) ++ strMirror ch.rhs =
      strMirror (ch.rhs ++ stepOutput rest)
    rw [ih]
    simp [strMirror]

private lemma isSubword_strMirror {s₁ s₂ : List CrossingSym} (h : IsSubword s₁ s₂) :
    IsSubword (strMirror s₁) (strMirror s₂) := by
  induction h with
  | nil => exact .nil
  | keep c _ ih =>
    simp only [strMirror, List.map_cons, List.reverse_cons]
    exact ih.append (.keep (symMirror c) .nil)
  | dropUp _ ih =>
    simpa [strMirror, symMirror] using ih.append (.dropUp .nil)
  | dropDown _ ih =>
    simpa [strMirror, symMirror] using ih.append (.dropDown .nil)

private lemma filter_extreme_chunksMirror (cs : List StepChunk) :
    ((chunksMirror cs).filter StepChunk.isExtreme).length =
      (cs.filter StepChunk.isExtreme).length := by
  simp [chunksMirror, List.filter_reverse, List.filter_map, Function.comp_def,
    chunkMirror_isExtreme]

/-- Pass 1 (left end): any non-increasing chunk list with input `◁ :: a :: u` (`a` interior)
can be modified at the left end to begin with a left extreme chunk while producing a subword of
the original output. -/
private lemma fix_left_extreme {a : CrossingSym} (ha : a.isInterior = true)
    {u : List CrossingSym} {chunks : List StepChunk}
    (hni : ∀ ch ∈ chunks, ch.isIncreasing = false)
    (hin : stepInput chunks = .left :: a :: u) :
    ∃ r : RewriteRule, r.isLeftExtreme = true ∧
      ∃ rest : List StepChunk,
        (∀ ch ∈ StepChunk.rule r :: rest, ch.isIncreasing = false) ∧
        stepInput (StepChunk.rule r :: rest) = .left :: a :: u ∧
        IsSubword (stepOutput (StepChunk.rule r :: rest)) (stepOutput chunks) := by
  cases chunks with
  | nil => simp [stepInput] at hin
  | cons ch₁ rest =>
    have h1_ni := hni ch₁ (List.mem_cons_self ..)
    have hrest_ni : ∀ ch ∈ rest, ch.isIncreasing = false :=
      fun ch hch ↦ hni ch (List.mem_cons_of_mem ch₁ hch)
    simp only [stepInput, List.flatMap_cons] at hin
    cases ch₁ with
    | rule r =>
      cases r with
      | extLeftUp =>
        exact ⟨.extLeftUp, rfl, rest, hni, by simpa [stepInput] using hin, IsSubword.refl _⟩
      | extLeftDown =>
        exact ⟨.extLeftDown, rfl, rest, hni, by simpa [stepInput] using hin, IsSubword.refl _⟩
      | finalInsert =>
        simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at hin
        rw [← hin.1] at ha; simp [CrossingSym.isInterior] at ha
      | extDownRight | extUpRight | mergeDown | mergeUp | swapUpDown | swapDownUp =>
        simp [StepChunk.lhs, RewriteRule.lhs] at hin
      | revLeftDown | revLeftUp | revDownRight | revUpRight | revMergeDown | revMergeUp =>
        simp [StepChunk.isIncreasing, RewriteRule.isIncreasing, RewriteRule.lhs,
          RewriteRule.rhs] at h1_ni
    | stay c =>
      simp only [StepChunk.lhs, List.singleton_append, List.cons.injEq] at hin
      rcases hin with ⟨rfl, hrest_in⟩
      cases rest with
      | nil => simp at hrest_in
      | cons ch₂ rest' =>
        have h2_ni := hrest_ni ch₂ (List.mem_cons_self ..)
        have hrest'_ni : ∀ ch ∈ rest', ch.isIncreasing = false :=
          fun ch hch ↦ hrest_ni ch (List.mem_cons_of_mem ch₂ hch)
        simp only [List.flatMap_cons] at hrest_in
        cases ch₂ with
        | stay b =>
          simp only [StepChunk.lhs, List.singleton_append, List.cons.injEq] at hrest_in
          rcases hrest_in with ⟨rfl, hrest'_in⟩
          cases b with
          | up =>
            refine ⟨.extLeftUp, rfl, rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, hrest'_in]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact .keep .left (.dropUp (IsSubword.refl _))
          | down =>
            refine ⟨.extLeftDown, rfl, rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, hrest'_in]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact .keep .left (.dropDown (IsSubword.refl _))
          | left | right => simp [CrossingSym.isInterior] at ha
        | rule r₂ =>
          cases r₂ with
          | revLeftDown | revLeftUp | revDownRight | revUpRight | revMergeDown | revMergeUp =>
            simp [StepChunk.isIncreasing, RewriteRule.isIncreasing, RewriteRule.lhs,
              RewriteRule.rhs] at h2_ni
          | extLeftDown | extLeftUp | finalInsert =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append,
              List.cons.injEq] at hrest_in
            rw [← hrest_in.1] at ha; simp [CrossingSym.isInterior] at ha
          | extDownRight =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftDown, rfl, .stay .right :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact IsSubword.refl _
          | extUpRight =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftUp, rfl, .stay .right :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact IsSubword.refl _
          | mergeDown =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftDown, rfl, .stay .down :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact IsSubword.refl _
          | mergeUp =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftUp, rfl, .stay .up :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.singleton_append]
              exact IsSubword.refl _
          | swapUpDown =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftUp, rfl, .stay .down :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.cons_append, List.nil_append]
              exact .keep .left (.keep .down (.dropUp (IsSubword.refl _)))
          | swapDownUp =>
            simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
              List.cons.injEq] at hrest_in
            rcases hrest_in with ⟨rfl, h1⟩
            refine ⟨.extLeftDown, rfl, .stay .up :: rest', ?_, ?_, ?_⟩
            · intro ch hch; rcases List.mem_cons.mp hch with rfl | hch
              · rfl
              · rcases List.mem_cons.mp hch with rfl | hch
                · rfl
                · exact hrest'_ni ch hch
            · simp [stepInput, StepChunk.lhs, RewriteRule.lhs, h1]
            · simp only [stepOutput, List.flatMap_cons, StepChunk.rhs, RewriteRule.rhs,
                List.cons_append, List.nil_append]
              exact .keep .left (.keep .up (.dropDown (IsSubword.refl _)))

/-- Pass 2 (right end), derived from `fix_left_extreme` via `chunksMirror`. -/
private lemma fix_right_extreme {u : List CrossingSym}
    {b : CrossingSym} (hb : b.isInterior = true)
    {rest : List StepChunk} (hni : ∀ ch ∈ rest, ch.isIncreasing = false)
    (hin : stepInput rest = u ++ [b, .right]) :
    ∃ rest' : List StepChunk,
      (∀ ch ∈ rest', ch.isIncreasing = false) ∧
      stepInput rest' = u ++ [b, .right] ∧
      IsSubword (stepOutput rest') (stepOutput rest) ∧
      1 ≤ (rest'.filter StepChunk.isExtreme).length := by
  have hm_b : (symMirror b).isInterior = true := by
    cases b <;> simp [symMirror, CrossingSym.isInterior] at hb ⊢
  have hm_ni : ∀ ch ∈ chunksMirror rest, ch.isIncreasing = false := by
    intro ch hch
    simp only [chunksMirror, List.mem_reverse, List.mem_map] at hch
    rcases hch with ⟨x, hx, rfl⟩
    rw [chunkMirror_isIncreasing]
    exact hni x hx
  have hm_in : stepInput (chunksMirror rest) = .left :: symMirror b :: strMirror u := by
    rw [stepInput_chunksMirror, hin]
    simp [strMirror, symMirror]
  obtain ⟨r, hr_left, tail, hni', hin', hsub'⟩ := fix_left_extreme hm_b hm_ni hm_in
  let rest' := chunksMirror (.rule r :: tail)
  refine ⟨rest', ?_, ?_, ?_, ?_⟩
  · intro ch hch
    simp only [rest', chunksMirror, List.mem_reverse, List.mem_map] at hch
    rcases hch with ⟨x, hx, rfl⟩
    rw [chunkMirror_isIncreasing]
    exact hni' x hx
  · rw [stepInput_chunksMirror, hin']
    have hmir : strMirror (.left :: symMirror b :: strMirror u) = u ++ [b, .right] := by
      have : strMirror (u ++ [b, .right]) = .left :: symMirror b :: strMirror u := by
        simp [strMirror, symMirror]
      rw [← this, strMirror_invol]
    exact hmir
  · simpa only [rest', stepOutput_chunksMirror, strMirror_invol] using isSubword_strMirror hsub'
  · rw [filter_extreme_chunksMirror]
    have hr_ext : r.isExtreme = true := by
      cases r <;> simp [RewriteRule.isLeftExtreme, RewriteRule.isExtreme] at hr_left ⊢
    simp [StepChunk.isExtreme, hr_ext]

/-- **Sharp Repair of Corollary 6 (`\label{temp2}`, `main.tex:360-362`)**: for every well-formed
crossing string `s`, there exists a shortest rewriting sequence from `s` (of length
`minRewriteLen s`, using no length-increasing replacement) such that every step from length `≥ 4`
contains two extreme replacements, every step from length `3` contains one extreme replacement,
and the final step from length `2` is `◁▷ → ∅`. -/
theorem exists_shortest_extreme_normalForm {s : List CrossingSym} (hwf : IsWellFormed s) :
    ExtremeNormalSeq s (minRewriteLen s) := by
  have hmain : ∀ ℓ : ℕ, ∀ s : List CrossingSym, IsWellFormed s → minRewriteLen s = ℓ →
      ExtremeNormalSeq s ℓ := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro s hwf h0
      have hseq := exists_shortest_rewriteSeq (exists_rewriteSeq_of_isWellFormed hwf)
      rw [h0] at hseq
      cases hseq
      exact .nil
    | succ ℓ ih =>
      intro s hwf hlen
      have hseq := exists_shortest_noIncreasing (exists_rewriteSeq_of_isWellFormed hwf)
      rw [hlen] at hseq
      cases hseq with
      | @step _ s₁ _ hstep hrest =>
        have hs₁_wf : IsWellFormed s₁ := nonInc_preserves_wellFormed hwf hstep
        have hs₁_len : minRewriteLen s₁ = ℓ := by
          have hle : minRewriteLen s₁ ≤ ℓ := minRewriteLen_le hrest.toRewriteSeq
          have hge : ℓ + 1 ≤ minRewriteLen s₁ + 1 := by
            rw [← hlen]
            rcases hstep with ⟨c, _, hin, hout⟩
            exact minRewriteLen_le (.step ⟨c, hin, hout⟩
              (exists_shortest_rewriteSeq (exists_rewriteSeq_of_isWellFormed hs₁_wf)))
          omega
        rcases hwf with rfl | ⟨w, hw, rfl⟩
        · have : minRewriteLen [] ≤ 0 := minRewriteLen_le .nil
          omega
        · cases w with
          | nil =>
            have hle1 : minRewriteLen ([CrossingSym.left] ++ [.right]) ≤ 1 :=
              minRewriteLen_le (.step ⟨[.rule .finalInsert], rfl, rfl⟩ .nil)
            have hℓ0 : ℓ = 0 := by omega
            subst hℓ0
            exact .step_two
          | cons a w₁ =>
            have ha : a.isInterior = true := hw a (List.mem_cons_self ..)
            have hw₁ : ∀ c ∈ w₁, c.isInterior = true :=
              fun c hc ↦ hw c (List.mem_cons_of_mem a hc)
            rcases hstep with ⟨chunks0, hni0, hin0, hout0⟩
            obtain ⟨r, hr_left, rest1, hni1, hin1, hsub1⟩ :=
              fix_left_extreme ha hni0 hin0
            rw [hout0] at hsub1
            have hr_ext : r.isExtreme = true := by
              cases r <;> simp [RewriteRule.isLeftExtreme, RewriteRule.isExtreme] at hr_left ⊢
            cases w₁ with
            | nil =>
              have hstep1 : NonIncOneExtremeStep [.left, a, .right]
                  (stepOutput (.rule r :: rest1)) :=
                ⟨.rule r :: rest1, hni1, by simp [StepChunk.isExtreme, hr_ext], hin1, rfl⟩
              have ht_wf : IsWellFormed (stepOutput (.rule r :: rest1)) :=
                nonInc_preserves_wellFormed (Or.inr ⟨[a], hw, rfl⟩)
                  ⟨.rule r :: rest1, hni1, hin1, rfl⟩
              have ht_len : minRewriteLen (stepOutput (.rule r :: rest1)) = ℓ := by
                have hle : minRewriteLen (stepOutput (.rule r :: rest1)) ≤ ℓ := by
                  rw [← hs₁_len]
                  exact minRewriteLen_le_of_isSubword_wellFormed hsub1 hs₁_wf
                have hge : ℓ + 1 ≤ minRewriteLen (stepOutput (.rule r :: rest1)) + 1 := by
                  rw [← hlen]
                  exact minRewriteLen_le (.step ⟨.rule r :: rest1, hin1, rfl⟩
                    (exists_shortest_rewriteSeq (exists_rewriteSeq_of_isWellFormed ht_wf)))
                omega
              exact .step_three rfl hstep1 (ih _ ht_wf ht_len)
            | cons c w₂ =>
              have hne : c :: w₂ ≠ [] := List.cons_ne_nil c w₂
              let u := (c :: w₂).dropLast
              let b := (c :: w₂).getLast hne
              have hw1_eq : c :: w₂ = u ++ [b] := (List.dropLast_append_getLast hne).symm
              have hb : b.isInterior = true := hw₁ b (List.getLast_mem hne)
              have hrest1_ni : ∀ ch ∈ rest1, ch.isIncreasing = false :=
                fun ch hch ↦ hni1 ch (List.mem_cons_of_mem _ hch)
              have hr_cases : r = .extLeftDown ∨ r = .extLeftUp := by
                cases r <;> simp [RewriteRule.isLeftExtreme] at hr_left ⊢
              have hrest1_in : stepInput rest1 = u ++ [b, .right] := by
                rw [stepInput_cons] at hin1
                rcases hr_cases with rfl | rfl <;>
                · simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hin1
                  rw [hin1.2]
                  simp [hw1_eq]
              obtain ⟨rest2, hni2, hin2, hsub2, hext2⟩ :=
                fix_right_extreme hb hrest1_ni hrest1_in
              let chunks2 := StepChunk.rule r :: rest2
              have hni_final : ∀ ch ∈ chunks2, ch.isIncreasing = false := by
                intro ch hch
                rcases List.mem_cons.mp hch with rfl | hch
                · exact hni1 _ (List.mem_cons_self ..)
                · exact hni2 ch hch
              have hin_final : stepInput chunks2 =
                  .left :: a :: (c :: w₂) ++ [.right] := by
                dsimp only [chunks2]
                rw [stepInput_cons] at hin1 ⊢
                rcases hr_cases with rfl | rfl <;>
                · simp only [StepChunk.lhs, RewriteRule.lhs, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hin1 ⊢
                  exact ⟨hin1.1, by rw [hin2, ← List.cons_append, hw1_eq, List.append_assoc]; rfl⟩
              have hsub_final : IsSubword (stepOutput chunks2) s₁ := by
                have hsub12 : IsSubword (stepOutput chunks2) (stepOutput (.rule r :: rest1)) := by
                  simp only [chunks2, stepOutput_cons]
                  exact (IsSubword.refl _).append hsub2
                exact hsub12.trans hsub1
              have hext_final : 2 ≤ (chunks2.filter StepChunk.isExtreme).length := by
                simp only [chunks2, List.filter_cons, StepChunk.isExtreme, hr_ext, ↓reduceIte,
                  List.length_cons]
                omega
              have hstep2 : NonIncTwoExtremeStep (.left :: a :: (c :: w₂) ++ [.right])
                  (stepOutput chunks2) :=
                ⟨chunks2, hni_final, hext_final, hin_final, rfl⟩
              have ht_wf : IsWellFormed (stepOutput chunks2) :=
                nonInc_preserves_wellFormed (Or.inr ⟨a :: c :: w₂, hw, rfl⟩)
                  ⟨chunks2, hni_final, hin_final, rfl⟩
              have ht_len : minRewriteLen (stepOutput chunks2) = ℓ := by
                have hle : minRewriteLen (stepOutput chunks2) ≤ ℓ := by
                  rw [← hs₁_len]
                  exact minRewriteLen_le_of_isSubword_wellFormed hsub_final hs₁_wf
                have hge : ℓ + 1 ≤ minRewriteLen (stepOutput chunks2) + 1 := by
                  rw [← hlen]
                  exact minRewriteLen_le (.step ⟨chunks2, hin_final, rfl⟩
                    (exists_shortest_rewriteSeq (exists_rewriteSeq_of_isWellFormed ht_wf)))
                omega
              have hlen4 :
                  4 ≤ (CrossingSym.left :: a :: (c :: w₂) ++ [CrossingSym.right]).length := by
                simp
              exact .step_ge_four hlen4 hstep2 (ih _ ht_wf ht_len)
  exact hmain (minRewriteLen s) s hwf rfl

/-- Corollary: for every well-formed string `s` of length `≥ 4`, there exists a shortest
rewriting sequence from `s` whose first rewriting contains two extreme replacements. -/
theorem exists_shortest_first_twoExtreme {s : List CrossingSym} (hwf : IsWellFormed s)
    (h4 : 4 ≤ s.length) :
    ∃ s', NonIncTwoExtremeStep s s' ∧ minRewriteLen s = minRewriteLen s' + 1 := by
  have hnorm := exists_shortest_extreme_normalForm hwf
  generalize hℓ : minRewriteLen s = ℓ at hnorm
  cases hnorm with
  | nil => simp at h4
  | step_two => simp at h4
  | step_three h3 _ _ => omega
  | @step_ge_four _ s' ℓ' _ hstep hrest =>
    have hle : minRewriteLen s' ≤ ℓ' := minRewriteLen_le hrest.toNonIncRewriteSeq.toRewriteSeq
    rcases hstep with ⟨c, hni, hext, hin, hout⟩
    have hs'_wf : IsWellFormed s' := nonInc_preserves_wellFormed hwf ⟨c, hni, hin, hout⟩
    have hge : ℓ' + 1 ≤ minRewriteLen s' + 1 := by
      rw [← hℓ]
      exact minRewriteLen_le (.step ⟨c, hin, hout⟩
        (exists_shortest_rewriteSeq (exists_rewriteSeq_of_isWellFormed hs'_wf)))
    exact ⟨s', ⟨c, hni, hext, hin, hout⟩, by omega⟩

end Papers.arxiv_2603_21293
