module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable Strings: Elastic-Degenerate and Generalized Degenerate Strings

Core definitions and basic structural properties of variable strings from Section 2
(`main.tex:212-230`) of Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable
String Matching* (`arXiv:2607.08566`).

## Main definitions

* `EDSegment`, `EDString`: elastic-degenerate (ED) strings as sequences of nonempty finite
  segments of strings, with length `|T|`, size `‖T‖`, cardinality `B`, fragments, powers `S^k`,
  language `ℒ(T)`, and substring occurrence `Occurs`.
* `GDSegment`, `GDString`: generalized degenerate (GD) strings where every string in segment
  `T_i` has uniform positive width `k_i ≥ 1`, with span `L`, `0`-indexed segment boundaries
  `[leftPos i, rightPos i)`, segment lookup `segOfPos` (`s(p)`), `endSegOfPos` (`t(p)`),
  positional occurrence `OccursAt`, and width-grouped statistics `N_k`, `B_k`, `𝒱_k`.
* `exampleGDString`: Example 1 (`main.tex:228-230`).

## Main results

* `EDString.size_eq_emptyCount_add_sum_length`: `‖T‖ = N_ε + ∑_i ∑_{s ∈ T_i} |s|`.
* `EDString.length_le_size_of_occurs`: every string occurring in `T` has length at most `‖T‖`.
* `GDString.length_eq_span_of_mem_language`, `GDString.span_le_size`: every string in `ℒ(T)`
  has length `L ≤ N`.
* `GDString.occurs_iff_exists_occursAt`, `GDString.occursAt_fragment_of_occursAt`: positional
  characterization and restriction to `T[s(p) .. t(p)]`.
* `GDString.sizeOfWidth_eq_mul_cardOfWidth`, `GDString.card_vocabOfWidth_le`,
  `GDString.sum_sizeOfWidth_eq_size`, `GDString.sum_cardOfWidth_eq_card`: width-grouped
  identities (`main.tex:226`).
* `exampleGDString_metrics`, `exampleGDString_occursAt_aba_iff`: complete verification of
  Example 1 (`main.tex:228-230`).
-/

public section

namespace Papers.arxiv_2607_08566

/-! ## Elastic-Degenerate Strings -/

/-- A single segment of an elastic-degenerate string: a nonempty finite set of solid strings
over an alphabet `α`. -/
@[ext]
structure EDSegment (α : Type*) where
  /-- The finite set of strings belonging to this segment. -/
  strings : Finset (List α)
  /-- Every segment is nonempty. -/
  nonempty : strings.Nonempty

namespace EDSegment

variable {α : Type*}

/-- The size `‖T_i‖` of an ED segment: each nonempty string contributes its length and the empty
string `[]`, if present, contributes `1`. -/
@[expose] def size (seg : EDSegment α) : ℕ :=
  ∑ s ∈ seg.strings, max s.length 1

/-- The cardinality `|T_i|` of an ED segment. -/
@[expose] def card (seg : EDSegment α) : ℕ :=
  seg.strings.card

/-- The indicator of whether the empty string belongs to `seg` (contributing to `N_ε`). -/
def emptyCount [DecidableEq α] (seg : EDSegment α) : ℕ :=
  if [] ∈ seg.strings then 1 else 0

/-- Every ED segment has positive cardinality. -/
theorem card_pos (seg : EDSegment α) : 0 < seg.card :=
  Finset.Nonempty.card_pos seg.nonempty

/-- Segment size equals the sum of `max s.length 1` over all strings `s ∈ seg.strings`. -/
theorem size_eq_sum (seg : EDSegment α) :
    seg.size = ∑ s ∈ seg.strings, max s.length 1 := rfl

/-- Every ED segment has positive size. -/
theorem size_pos (seg : EDSegment α) : 0 < seg.size := by
  obtain ⟨s, hs⟩ := seg.nonempty
  unfold size
  calc 0 < max s.length 1 := by omega
    _ ≤ ∑ t ∈ seg.strings, max t.length 1 :=
        Finset.single_le_sum (f := fun t : List α ↦ max t.length 1)
          (fun _ _ ↦ Nat.zero_le _) hs

/-- Segment size equals the empty-string indicator plus the sum of string lengths. -/
theorem size_eq_emptyCount_add_sum_length [DecidableEq α] (seg : EDSegment α) :
    seg.size = seg.emptyCount + ∑ s ∈ seg.strings, s.length := by
  unfold size emptyCount
  have hsplit : ∀ s ∈ seg.strings,
      max s.length 1 = (if s = [] then 1 else 0) + s.length := by
    intro s _
    cases s <;> simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- Every string in a segment has length at most the segment size. -/
theorem length_le_size_of_mem {seg : EDSegment α} {s : List α} (hs : s ∈ seg.strings) :
    s.length ≤ seg.size := by
  unfold size
  calc s.length ≤ max s.length 1 := Nat.le_max_left _ _
    _ ≤ ∑ t ∈ seg.strings, max t.length 1 :=
        Finset.single_le_sum (f := fun t : List α ↦ max t.length 1)
          (fun _ _ ↦ Nat.zero_le _) hs

/-- Every segment size is at least its cardinality. -/
theorem card_le_size (seg : EDSegment α) : seg.card ≤ seg.size := by
  unfold card size
  calc seg.strings.card = ∑ _s ∈ seg.strings, 1 := by simp
    _ ≤ ∑ s ∈ seg.strings, max s.length 1 :=
        Finset.sum_le_sum fun _ _ ↦ Nat.le_max_right _ _

end EDSegment

/-- Concatenation product `S × S' = { s ++ s' | s ∈ S, s' ∈ S' }` of two sets of strings. -/
@[expose] def stringProd {α : Type*} (S S' : Set (List α)) : Set (List α) :=
  { w | ∃ s ∈ S, ∃ s' ∈ S', w = s ++ s' }

/-- Characterization of membership in `stringProd`. -/
theorem mem_stringProd_iff {α : Type*} {S S' : Set (List α)} {w : List α} :
    w ∈ stringProd S S' ↔ ∃ s ∈ S, ∃ s' ∈ S', w = s ++ s' :=
  Iff.rfl

/-- `stringProd` is associative. -/
theorem stringProd_assoc {α : Type*} (S₁ S₂ S₃ : Set (List α)) :
    stringProd (stringProd S₁ S₂) S₃ = stringProd S₁ (stringProd S₂ S₃) := by
  ext w
  constructor
  · rintro ⟨_, ⟨s₁, h₁, s₂, h₂, rfl⟩, s₃, h₃, rfl⟩
    exact ⟨s₁, h₁, s₂ ++ s₃, ⟨s₂, h₂, s₃, h₃, rfl⟩, List.append_assoc _ _ _⟩
  · rintro ⟨s₁, h₁, _, ⟨s₂, h₂, s₃, h₃, rfl⟩, rfl⟩
    exact ⟨s₁ ++ s₂, ⟨s₁, h₁, s₂, h₂, rfl⟩, s₃, h₃, (List.append_assoc _ _ _).symm⟩

/-- The singleton `{[]}` is a left identity for `stringProd`. -/
@[simp]
theorem stringProd_singleton_nil_left {α : Type*} (S : Set (List α)) :
    stringProd {[]} S = S := by
  ext w
  simp [stringProd]

/-- The singleton `{[]}` is a right identity for `stringProd`. -/
@[simp]
theorem stringProd_singleton_nil_right {α : Type*} (S : Set (List α)) :
    stringProd S {[]} = S := by
  ext w
  simp [stringProd]

/-- An elastic-degenerate (ED) string `T = T_1 ⋯ T_n` over an alphabet `α`. -/
@[ext]
structure EDString (α : Type*) where
  /-- The sequence of segments comprising the ED string. -/
  segments : List (EDSegment α)

namespace EDString

variable {α : Type*}

/-- The length `|T| = n` (number of segments) of an ED string. -/
@[expose] def length (T : EDString α) : ℕ :=
  T.segments.length

/-- The total size `‖T‖ = N` of an ED string. -/
@[expose] def size (T : EDString α) : ℕ :=
  (T.segments.map EDSegment.size).sum

/-- The total cardinality `B = ∑_i |T_i|` of an ED string. -/
@[expose] def card (T : EDString α) : ℕ :=
  (T.segments.map EDSegment.card).sum

/-- The total number `N_ε` of empty strings across the segments of `T`. -/
def emptyCount [DecidableEq α] (T : EDString α) : ℕ :=
  (T.segments.map EDSegment.emptyCount).sum

/-- The fragment `T[i .. j)` (`0`-indexed half-open) of an ED string. -/
def fragment (T : EDString α) (i j : ℕ) : EDString α :=
  ⟨(T.segments.drop i).take (j - i)⟩

/-- The `k`-fold repetition `S^k` of a single segment `S`. -/
def pow (seg : EDSegment α) (k : ℕ) : EDString α :=
  ⟨List.replicate k seg⟩

/-- Concatenation of two ED strings. -/
def append (T₁ T₂ : EDString α) : EDString α :=
  ⟨T₁.segments ++ T₂.segments⟩

/-- Language of a raw list of ED segments, defined by iterated concatenation product. -/
def languageList : List (EDSegment α) → Set (List α)
  | [] => {[]}
  | seg :: rest => stringProd (seg.strings : Set (List α)) (languageList rest)

/-- The language `ℒ(T) = T_1 × ⋯ × T_n` of an ED string. -/
def language (T : EDString α) : Set (List α) :=
  languageList T.segments

/-- A solid string `P` occurs in an ED string `T` iff it is a substring of some `S ∈ ℒ(T)`. -/
@[expose] def Occurs (T : EDString α) (P : List α) : Prop :=
  ∃ S ∈ T.language, P <:+: S

/-- Segment count of an ED string equals `T.segments.length`. -/
theorem length_eq_segments_length (T : EDString α) : T.length = T.segments.length := rfl

/-- Segment count of `EDString.mk segs` equals `segs.length`. -/
theorem length_mk (segs : List (EDSegment α)) : (EDString.mk segs).length = segs.length := rfl

/-- Total size of an ED string equals the sum of its segment sizes. -/
theorem size_eq_sum_map (T : EDString α) : T.size = (T.segments.map EDSegment.size).sum := rfl

/-- Total size of `EDString.mk segs` equals the sum of segment sizes. -/
theorem size_mk (segs : List (EDSegment α)) :
    (EDString.mk segs).size = (segs.map EDSegment.size).sum := rfl

/-- Occurrence in `T` is equivalent to being a contiguous substring of some `S ∈ T.language`. -/
theorem occurs_iff_exists_infix (T : EDString α) (P : List α) :
    T.Occurs P ↔ ∃ S ∈ T.language, P <:+: S := Iff.rfl

@[simp]
theorem language_mk_nil : (EDString.mk ([] : List (EDSegment α))).language = {[]} := by rfl

@[simp]
theorem language_mk_cons (seg : EDSegment α) (rest : List (EDSegment α)) :
    (EDString.mk (seg :: rest)).language =
      stringProd (seg.strings : Set (List α)) (EDString.mk rest).language := by rfl

theorem language_mk_singleton (seg : EDSegment α) :
    (EDString.mk [seg]).language = (seg.strings : Set (List α)) := by
  simp [language, languageList]

@[simp]
theorem append_mk (l₁ l₂ : List (EDSegment α)) :
    (EDString.mk l₁).append (EDString.mk l₂) = EDString.mk (l₁ ++ l₂) := by rfl

@[simp]
theorem size_mk_nil : (EDString.mk ([] : List (EDSegment α))).size = 0 := by rfl

@[simp]
theorem size_mk_cons (seg : EDSegment α) (rest : List (EDSegment α)) :
    (EDString.mk (seg :: rest)).size = seg.size + (EDString.mk rest).size := by rfl

@[simp]
theorem length_append (T₁ T₂ : EDString α) :
    (T₁.append T₂).length = T₁.length + T₂.length := by
  simp [length, append]

@[simp]
theorem size_append (T₁ T₂ : EDString α) :
    (T₁.append T₂).size = T₁.size + T₂.size := by
  simp [size, append]

@[simp]
theorem card_append (T₁ T₂ : EDString α) :
    (T₁.append T₂).card = T₁.card + T₂.card := by
  simp [card, append]

@[simp]
theorem length_pow (seg : EDSegment α) (k : ℕ) :
    (pow seg k).length = k := by
  simp [length, pow]

@[simp]
theorem size_pow (seg : EDSegment α) (k : ℕ) :
    (pow seg k).size = k * seg.size := by
  simp [size, pow]

/-- `‖T‖ = N_ε + ∑_i ∑_{s ∈ T_i} |s|` (`main.tex:218`). -/
theorem size_eq_emptyCount_add_sum_length [DecidableEq α] (T : EDString α) :
    T.size = T.emptyCount +
      (T.segments.map fun seg ↦ ∑ s ∈ seg.strings, s.length).sum := by
  rcases T with ⟨segs⟩
  unfold size emptyCount
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, seg.size_eq_emptyCount_add_sum_length]
    omega

/-- `languageList` distributes over list append as `stringProd`. -/
theorem languageList_append (l₁ l₂ : List (EDSegment α)) :
    languageList (l₁ ++ l₂) = stringProd (languageList l₁) (languageList l₂) := by
  induction l₁ with
  | nil => simp [languageList]
  | cons seg rest ih =>
    simp only [List.cons_append, languageList, ih, stringProd_assoc]

/-- The language of a concatenation is the concatenation product of the languages. -/
theorem language_append (T₁ T₂ : EDString α) :
    (T₁.append T₂).language = stringProd T₁.language T₂.language :=
  languageList_append T₁.segments T₂.segments

/-- The language of any ED string is nonempty. -/
theorem language_nonempty (T : EDString α) : T.language.Nonempty := by
  rcases T with ⟨segs⟩
  unfold language
  induction segs with
  | nil => exact ⟨[], Set.mem_singleton []⟩
  | cons seg rest ih =>
    obtain ⟨s, hs⟩ := seg.nonempty
    obtain ⟨w, hw⟩ := ih
    exact ⟨s ++ w, s, hs, w, hw, rfl⟩

/-- Explicit choice-function characterization of membership in `T.language`. -/
theorem mem_language_iff {T : EDString α} {w : List α} :
    w ∈ T.language ↔
      ∃ f : Fin T.length → List α,
        (∀ i, f i ∈ (T.segments[i]).strings) ∧ w = (List.ofFn f).flatten := by
  rcases T with ⟨segs⟩
  unfold language length
  induction segs generalizing w with
  | nil =>
    simp only [languageList, Set.mem_singleton_iff, List.length_nil]
    constructor
    · rintro rfl
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    · rintro ⟨f, _, rfl⟩
      simp
  | cons seg rest ih =>
    simp only [languageList, mem_stringProd_iff, List.length_cons]
    constructor
    · rintro ⟨s, hs, w', hw', rfl⟩
      obtain ⟨f, hf, rfl⟩ := ih.mp hw'
      refine ⟨Fin.cons s f, fun i ↦ ?_, by simp [List.ofFn_succ]⟩
      refine Fin.cases hs (fun j ↦ ?_) i
      simpa using hf j
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, by simpa using hf 0, (List.ofFn fun j ↦ f j.succ).flatten,
        ih.mpr ⟨fun j ↦ f j.succ, fun j ↦ by simpa using hf j.succ, rfl⟩, ?_⟩
      simp [List.ofFn_succ]

/-- Every string in the language of `T` has length at most `‖T‖`. -/
theorem length_le_size_of_mem_language {T : EDString α} {S : List α} (hS : S ∈ T.language) :
    S.length ≤ T.size := by
  rcases T with ⟨segs⟩
  unfold language size at *
  induction segs generalizing S with
  | nil =>
    simp only [languageList, Set.mem_singleton_iff] at hS
    subst hS
    simp
  | cons seg rest ih =>
    obtain ⟨s, hs, w, hw, rfl⟩ := hS
    have h1 : s.length ≤ seg.size := EDSegment.length_le_size_of_mem hs
    have h2 : w.length ≤ (rest.map EDSegment.size).sum := ih hw
    simp only [List.length_append, List.map_cons, List.sum_cons]
    omega

/-- Every solid string occurring in `T` has length at most `‖T‖`. -/
theorem length_le_size_of_occurs {T : EDString α} {P : List α} (hP : T.Occurs P) :
    P.length ≤ T.size := by
  obtain ⟨S, hS, hinf⟩ := hP
  exact (List.IsInfix.length_le hinf).trans (length_le_size_of_mem_language hS)

/-- The empty string occurs in every ED string. -/
theorem occurs_nil (T : EDString α) : T.Occurs [] := by
  obtain ⟨S, hS⟩ := T.language_nonempty
  exact ⟨S, hS, ⟨[], S, by simp⟩⟩

/-- Occurrence is preserved under right concatenation. -/
theorem occurs_append_left {T₁ T₂ : EDString α} {P : List α} (h : T₁.Occurs P) :
    (T₁.append T₂).Occurs P := by
  obtain ⟨S₁, hS₁, hinf⟩ := h
  obtain ⟨S₂, hS₂⟩ := T₂.language_nonempty
  exact ⟨S₁ ++ S₂, by rw [language_append]; exact ⟨S₁, hS₁, S₂, hS₂, rfl⟩,
    hinf.trans (List.prefix_append S₁ S₂).isInfix⟩

/-- Occurrence is preserved under left concatenation. -/
theorem occurs_append_right {T₁ T₂ : EDString α} {P : List α} (h : T₂.Occurs P) :
    (T₁.append T₂).Occurs P := by
  obtain ⟨S₂, hS₂, hinf⟩ := h
  obtain ⟨S₁, hS₁⟩ := T₁.language_nonempty
  exact ⟨S₁ ++ S₂, by rw [language_append]; exact ⟨S₁, hS₁, S₂, hS₂, rfl⟩,
    hinf.trans (List.suffix_append S₁ S₂).isInfix⟩

/-- Positional substring characterization of `Occurs`. -/
theorem occurs_iff_exists_prefix_drop {T : EDString α} {P : List α} :
    T.Occurs P ↔
      ∃ S ∈ T.language, ∃ p, p + P.length ≤ S.length ∧ P <+: S.drop p := by
  constructor
  · rintro ⟨S, hS, u, v, rfl⟩
    refine ⟨u ++ P ++ v, hS, u.length, by simp, ?_⟩
    rw [List.append_assoc, List.drop_left]
    exact List.prefix_append P v
  · rintro ⟨S, hS, p, _, ⟨v, hv⟩⟩
    refine ⟨S, hS, S.take p, v, ?_⟩
    rw [List.append_assoc, hv, List.take_append_drop]

end EDString

/-! ## Generalized Degenerate Strings -/

/-- A single segment of a generalized degenerate (GD) string: a nonempty finite set of solid
strings all sharing the same positive width `k_i ≥ 1`. -/
@[ext]
structure GDSegment (α : Type*) where
  /-- The common length `k_i ≥ 1` of all strings in this segment. -/
  width : ℕ
  /-- Every GD segment has positive width. -/
  width_pos : 0 < width
  /-- The finite set of strings belonging to this segment. -/
  strings : Finset (List α)
  /-- Every segment is nonempty. -/
  nonempty : strings.Nonempty
  /-- Every string in this segment has length equal to `width`. -/
  length_eq : ∀ s ∈ strings, s.length = width

namespace GDSegment

variable {α : Type*}

/-- View a GD segment as an ED segment. -/
@[expose] def toEDSegment (seg : GDSegment α) : EDSegment α :=
  ⟨seg.strings, seg.nonempty⟩

/-- The underlying ED segment has the same string set as the GD segment. -/
theorem toEDSegment_strings (seg : GDSegment α) : seg.toEDSegment.strings = seg.strings := rfl

/-- The cardinality `|T_i|` of a GD segment. -/
def card (seg : GDSegment α) : ℕ :=
  seg.strings.card

/-- The size `‖T_i‖` of a GD segment. -/
def size (seg : GDSegment α) : ℕ :=
  seg.toEDSegment.size

/-- Segment cardinality equals the `Finset.card` of its string set. -/
theorem card_eq_strings_card (seg : GDSegment α) : seg.card = seg.strings.card := by rfl

/-- Segment size equals the size of its underlying ED segment. -/
theorem size_eq_toEDSegment_size (seg : GDSegment α) : seg.size = seg.toEDSegment.size := by rfl

/-- Every GD segment has positive cardinality. -/
theorem card_pos (seg : GDSegment α) : 0 < seg.card :=
  Finset.Nonempty.card_pos seg.nonempty

/-- For a GD segment, `‖T_i‖ = k_i · |T_i|`. -/
theorem size_eq_width_mul_card (seg : GDSegment α) :
    seg.size = seg.width * seg.card := by
  unfold size toEDSegment EDSegment.size card
  have h1 : ∀ s ∈ seg.strings, max s.length 1 = seg.width := by
    intro s hs
    rw [seg.length_eq s hs]
    exact max_eq_left seg.width_pos
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- For a GD segment, `k_i ≤ ‖T_i‖`. -/
theorem width_le_size (seg : GDSegment α) : seg.width ≤ seg.size := by
  rw [size_eq_width_mul_card]
  exact Nat.le_mul_of_pos_right _ seg.card_pos

/-- No GD segment contains the empty string. -/
theorem nil_not_mem (seg : GDSegment α) : [] ∉ seg.strings := by
  intro h
  have hlen := seg.length_eq [] h
  have hpos := seg.width_pos
  rw [List.length_nil] at hlen
  omega

end GDSegment

/-- A generalized degenerate (GD) string `T = T_1 ⋯ T_n` over an alphabet `α`. -/
@[ext]
structure GDString (α : Type*) where
  /-- The sequence of fixed-width segments comprising the GD string. -/
  segments : List (GDSegment α)

namespace GDString

variable {α : Type*}

/-- View a GD string as an ED string. -/
@[expose] def toEDString (T : GDString α) : EDString α :=
  ⟨T.segments.map GDSegment.toEDSegment⟩

/-- The underlying ED string has segments `T.segments.map GDSegment.toEDSegment`. -/
theorem toEDString_segments (T : GDString α) :
    T.toEDString.segments = T.segments.map GDSegment.toEDSegment := rfl

/-- Converting `GDString.mk segs` to an ED string maps `GDSegment.toEDSegment` over `segs`. -/
theorem toEDString_mk (segs : List (GDSegment α)) :
    (GDString.mk segs).toEDString = EDString.mk (segs.map GDSegment.toEDSegment) := rfl

/-- The length `|T| = n` (number of segments) of a GD string. -/
@[expose] def length (T : GDString α) : ℕ :=
  T.segments.length

/-- Segment count of a GD string equals `T.segments.length`. -/
theorem length_eq_segments_length (T : GDString α) : T.length = T.segments.length := rfl

/-- Segment count of `GDString.mk segs` equals `segs.length`. -/
theorem length_mk (segs : List (GDSegment α)) : (GDString.mk segs).length = segs.length := rfl

/-- The total size `‖T‖ = N` of a GD string. -/
def size (T : GDString α) : ℕ :=
  T.toEDString.size

/-- The total cardinality `B = ∑_i |T_i|` of a GD string. -/
def card (T : GDString α) : ℕ :=
  T.toEDString.card

/-- The span `L = ∑_{i=1}^n k_i` of a GD string (`main.tex:223`). -/
def span (T : GDString α) : ℕ :=
  (T.segments.map GDSegment.width).sum

/-- A GD string is `k`-degenerate if every segment has width `k` (`main.tex:221`). -/
def IsKDegenerate (T : GDString α) (k : ℕ) : Prop :=
  ∀ seg ∈ T.segments, seg.width = k

/-- A GD string is degenerate (indeterminate) if every segment has width `1` (`main.tex:221`). -/
def IsDegenerate (T : GDString α) : Prop :=
  T.IsKDegenerate 1

/-- The fragment `T[i .. j)` (`0`-indexed half-open) of a GD string. -/
def fragment (T : GDString α) (i j : ℕ) : GDString α :=
  ⟨(T.segments.drop i).take (j - i)⟩

/-- Concatenation of two GD strings. -/
def append (T₁ T₂ : GDString α) : GDString α :=
  ⟨T₁.segments ++ T₂.segments⟩

/-- The `0`-indexed leftmost position `L_i = ∑_{j < i} k_j` of segment `i` in `T`
(corresponding to `1`-indexed `L_i - 1` in `main.tex:223`). -/
def leftPos (T : GDString α) (i : ℕ) : ℕ :=
  ((T.segments.take i).map GDSegment.width).sum

/-- The `0`-indexed exclusive right boundary `R_i = L_i + k_i` of segment `i` in `T`
(corresponding to `1`-indexed `R_i` in `main.tex:223`). -/
def rightPos (T : GDString α) (i : ℕ) : ℕ :=
  T.leftPos i + (T.segments[i]?.map GDSegment.width).getD 0

/-- Helper computing the `0`-indexed segment containing position `p`. -/
def segOfPosAux : List (GDSegment α) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | seg :: rest, p, acc =>
    if p < seg.width then acc else segOfPosAux rest (p - seg.width) (acc + 1)

/-- The `0`-indexed segment `s(p)` containing position `p` (`main.tex:224`). -/
def segOfPos (T : GDString α) (p : ℕ) : ℕ :=
  segOfPosAux T.segments p 0

/-- The `0`-indexed ending segment `t(p) = s(p + m - 1)` for a pattern of length `m` at `p`
(`main.tex:224`). -/
@[expose] def endSegOfPos (T : GDString α) (m p : ℕ) : ℕ :=
  T.segOfPos (p + m - 1)

/-- `P` occurs in `T` at `0`-indexed position `p` (`p + |P| ≤ L`, matching `1`-indexed
`1 ≤ p + 1 ≤ L - |P| + 1` in `main.tex:224`). -/
@[expose] def OccursAt (T : GDString α) (P : List α) (p : ℕ) : Prop :=
  p + P.length ≤ T.span ∧ ∃ S ∈ T.toEDString.language, P <+: S.drop p

/-- The finite set of distinct segment widths occurring in `T`. -/
def widths (T : GDString α) : Finset ℕ :=
  (T.segments.map GDSegment.width).toFinset

/-- Total size `N_k = ∑_{i : k_i = k} ‖T_i‖` of segments of width `k` (`main.tex:226`). -/
def sizeOfWidth (T : GDString α) (k : ℕ) : ℕ :=
  ((T.segments.filter fun seg ↦ seg.width == k).map GDSegment.size).sum

/-- Total cardinality `B_k = ∑_{i : k_i = k} |T_i|` of segments of width `k` (`main.tex:226`). -/
def cardOfWidth (T : GDString α) (k : ℕ) : ℕ :=
  ((T.segments.filter fun seg ↦ seg.width == k).map GDSegment.card).sum

/-- The vocabulary `𝒱_k` of distinct strings occurring in width-`k` segments of `T`
(`main.tex:226`). -/
def vocabOfWidth [DecidableEq α] (T : GDString α) (k : ℕ) : Finset (List α) :=
  (T.segments.filter fun seg ↦ seg.width == k).foldr (fun seg acc ↦ seg.strings ∪ acc) ∅

@[simp]
theorem toEDString_length (T : GDString α) :
    T.toEDString.length = T.length := by
  simp [toEDString, EDString.length, length]

@[simp]
theorem toEDString_append (T₁ T₂ : GDString α) :
    (T₁.append T₂).toEDString = T₁.toEDString.append T₂.toEDString := by
  simp [append, toEDString, EDString.append]

@[simp]
theorem length_append (T₁ T₂ : GDString α) :
    (T₁.append T₂).length = T₁.length + T₂.length := by
  simp [length, append]

@[simp]
theorem size_append (T₁ T₂ : GDString α) :
    (T₁.append T₂).size = T₁.size + T₂.size := by
  simp [size, toEDString_append]

@[simp]
theorem card_append (T₁ T₂ : GDString α) :
    (T₁.append T₂).card = T₁.card + T₂.card := by
  simp [card, toEDString_append]

@[simp]
theorem span_append (T₁ T₂ : GDString α) :
    (T₁.append T₂).span = T₁.span + T₂.span := by
  simp [span, append]

/-- Every string in the language of a GD string has length equal to its span `L`
(`main.tex:223`). -/
theorem length_eq_span_of_mem_language {T : GDString α} {S : List α}
    (hS : S ∈ T.toEDString.language) : S.length = T.span := by
  rcases T with ⟨segs⟩
  unfold toEDString EDString.language span at *
  induction segs generalizing S with
  | nil =>
    simp only [List.map_nil, EDString.languageList, Set.mem_singleton_iff] at hS
    subst hS
    simp
  | cons seg rest ih =>
    simp only [List.map_cons, EDString.languageList, mem_stringProd_iff] at hS
    obtain ⟨s, hs, w, hw, rfl⟩ := hS
    simp only [List.length_append, List.map_cons, List.sum_cons, seg.length_eq s hs, ih hw]

/-- The span of a GD string never exceeds its size (`L ≤ N`, `main.tex:294`). -/
theorem span_le_size (T : GDString α) : T.span ≤ T.size := by
  rcases T with ⟨segs⟩
  unfold span size toEDString EDString.size
  dsimp only
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := seg.width_le_size
    unfold GDSegment.size at h
    omega

/-- `leftPos 0 = 0`. -/
@[simp]
theorem leftPos_zero (T : GDString α) : T.leftPos 0 = 0 := by
  simp [leftPos]

/-- `leftPos n = L`. -/
theorem leftPos_length (T : GDString α) : T.leftPos T.length = T.span := by
  simp [leftPos, length, span]

/-- For `i < n`, `rightPos i = leftPos (i + 1)`. -/
theorem rightPos_eq_leftPos_succ {T : GDString α} {i : ℕ} (hi : i < T.length) :
    T.rightPos i = T.leftPos (i + 1) := by
  unfold rightPos leftPos length at *
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]

/-- For `i < n`, `rightPos i = leftPos i + T.segments[i].width`. -/
theorem rightPos_eq_leftPos_add_width {T : GDString α} {i : ℕ} (hi : i < T.length) :
    T.rightPos i = T.leftPos i + T.segments[i].width := by
  unfold rightPos length at *
  rw [List.getElem?_eq_getElem hi]
  simp

/-- For `i < n`, `leftPos i < rightPos i`. -/
theorem leftPos_lt_rightPos {T : GDString α} {i : ℕ} (hi : i < T.length) :
    T.leftPos i < T.rightPos i := by
  rw [rightPos_eq_leftPos_add_width hi]
  exact Nat.lt_add_of_pos_right T.segments[i].width_pos

/-- `leftPos` is monotone. -/
theorem leftPos_mono (T : GDString α) {i j : ℕ} (hij : i ≤ j) :
    T.leftPos i ≤ T.leftPos j := by
  unfold leftPos
  have hsub : T.segments.take i <+: T.segments.take j := by
    have hmin : T.segments.take i = (T.segments.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [hmin]
    exact List.take_prefix i (T.segments.take j)
  obtain ⟨rest, hrest⟩ := hsub
  rw [← hrest, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- `leftPos` is strictly monotone on valid segment indices `≤ T.length`. -/
theorem leftPos_strictMono {T : GDString α} {i j : ℕ} (hij : i < j) (hj : j ≤ T.length) :
    T.leftPos i < T.leftPos j := by
  have hi : i < T.length := Nat.lt_of_lt_of_le hij hj
  calc T.leftPos i < T.rightPos i := leftPos_lt_rightPos hi
    _ = T.leftPos (i + 1) := rightPos_eq_leftPos_succ hi
    _ ≤ T.leftPos j := leftPos_mono T hij

/-- For `i < n`, `rightPos i ≤ span`. -/
theorem rightPos_le_span {T : GDString α} {i : ℕ} (hi : i < T.length) :
    T.rightPos i ≤ T.span := by
  rw [rightPos_eq_leftPos_succ hi, ← leftPos_length]
  exact leftPos_mono T hi

private lemma segOfPosAux_shift (segs : List (GDSegment α)) (p acc : ℕ) :
    segOfPosAux segs p acc = acc + segOfPosAux segs p 0 := by
  induction segs generalizing p acc with
  | nil => simp [segOfPosAux]
  | cons seg rest ih =>
    unfold segOfPosAux
    split_ifs
    · simp
    · rw [ih (p - seg.width) (acc + 1), ih (p - seg.width) 1]
      omega

private lemma segOfPosAux_spec (segs : List (GDSegment α)) {p : ℕ}
    (hp : p < (segs.map GDSegment.width).sum) :
    let i := segOfPosAux segs p 0
    i < segs.length ∧
      ((segs.take i).map GDSegment.width).sum ≤ p ∧
      p < ((segs.take i).map GDSegment.width).sum +
        (segs[i]?.map GDSegment.width).getD 0 := by
  induction segs generalizing p with
  | nil => simp at hp
  | cons seg rest ih =>
    simp only [List.map_cons, List.sum_cons] at hp
    by_cases hlt : p < seg.width
    · simp [segOfPosAux, hlt]
    · have hp' : p - seg.width < (rest.map GDSegment.width).sum := by omega
      obtain ⟨h1, h2, h3⟩ := ih hp'
      have haux : segOfPosAux (seg :: rest) p 0 = segOfPosAux rest (p - seg.width) 0 + 1 := by
        simp only [segOfPosAux, hlt, ↓reduceIte]
        rw [segOfPosAux_shift rest (p - seg.width) 1, Nat.add_comm]
      dsimp only
      rw [haux]
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.take_succ_cons]
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [List.take_succ_cons]
        simp only [List.map_cons, List.sum_cons, List.getElem?_cons_succ]
        omega

/-- For `p < T.span`, `T.segOfPos p < T.length`. -/
theorem segOfPos_lt {T : GDString α} {p : ℕ} (hp : p < T.span) :
    T.segOfPos p < T.length :=
  (segOfPosAux_spec T.segments hp).1

/-- For `p < T.span`, `T.leftPos (T.segOfPos p) ≤ p`. -/
theorem leftPos_segOfPos_le {T : GDString α} {p : ℕ} (hp : p < T.span) :
    T.leftPos (T.segOfPos p) ≤ p :=
  (segOfPosAux_spec T.segments hp).2.1

/-- For `p < T.span`, `p < T.rightPos (T.segOfPos p)`. -/
theorem lt_rightPos_segOfPos {T : GDString α} {p : ℕ} (hp : p < T.span) :
    p < T.rightPos (T.segOfPos p) :=
  (segOfPosAux_spec T.segments hp).2.2

/-- Characterization of `s(p)`: for `p < L` and `i < n`, `s(p) = i ↔ L_i ≤ p < R_i`
(`main.tex:224`). -/
theorem segOfPos_eq_iff {T : GDString α} {p i : ℕ} (hp : p < T.span) (hi : i < T.length) :
    T.segOfPos p = i ↔ T.leftPos i ≤ p ∧ p < T.rightPos i := by
  constructor
  · rintro rfl
    exact ⟨leftPos_segOfPos_le hp, lt_rightPos_segOfPos hp⟩
  · rintro ⟨hle, hlt⟩
    set j := T.segOfPos p
    have hj : j < T.length := segOfPos_lt hp
    have hjle : T.leftPos j ≤ p := leftPos_segOfPos_le hp
    have hjlt : p < T.rightPos j := lt_rightPos_segOfPos hp
    rcases lt_trichotomy j i with hji | hji | hij
    · exfalso
      have h1 : T.rightPos j ≤ T.leftPos i := by
        rw [rightPos_eq_leftPos_succ hj]
        exact leftPos_mono T hji
      omega
    · exact hji
    · exfalso
      have h1 : T.rightPos i ≤ T.leftPos j := by
        rw [rightPos_eq_leftPos_succ hi]
        exact leftPos_mono T hij
      omega

/-- `segOfPos` is monotone on `[0, L)`. -/
theorem segOfPos_mono {T : GDString α} {p q : ℕ} (hpq : p ≤ q) (hq : q < T.span) :
    T.segOfPos p ≤ T.segOfPos q := by
  have hp : p < T.span := Nat.lt_of_le_of_lt hpq hq
  by_contra h
  have hlt : T.segOfPos q < T.segOfPos p := by omega
  have h1 : T.rightPos (T.segOfPos q) ≤ T.leftPos (T.segOfPos p) := by
    rw [rightPos_eq_leftPos_succ (segOfPos_lt hq)]
    exact leftPos_mono T hlt
  have h2 := leftPos_segOfPos_le hp
  have h3 := lt_rightPos_segOfPos hq
  omega

/-- For a GD string, `P` occurs in `T` iff `P` occurs at some position `p` (`main.tex:224`). -/
theorem occurs_iff_exists_occursAt {T : GDString α} {P : List α} :
    T.toEDString.Occurs P ↔ ∃ p, T.OccursAt P p := by
  rw [EDString.occurs_iff_exists_prefix_drop]
  constructor
  · rintro ⟨S, hS, p, hlen, hpref⟩
    rw [length_eq_span_of_mem_language hS] at hlen
    exact ⟨p, hlen, S, hS, hpref⟩
  · rintro ⟨p, hlen, S, hS, hpref⟩
    exact ⟨S, hS, p, by rwa [length_eq_span_of_mem_language hS], hpref⟩

/-- Decomposing `T.segments` at an index `i` splits any string `S ∈ ℒ(T)` at `leftPos i`. -/
theorem split_mem_language_at {T : GDString α} {S : List α}
    (hS : S ∈ T.toEDString.language) (i : ℕ) :
    S.take (T.leftPos i) ∈ (GDString.mk (T.segments.take i)).toEDString.language ∧
      S.drop (T.leftPos i) ∈ (GDString.mk (T.segments.drop i)).toEDString.language := by
  have hcat : T.toEDString =
      (GDString.mk (T.segments.take i)).toEDString.append
        (GDString.mk (T.segments.drop i)).toEDString := by
    unfold toEDString EDString.append
    simp
  rw [hcat, EDString.language_append] at hS
  obtain ⟨u, hu, v, hv, rfl⟩ := hS
  have hlen : u.length = T.leftPos i := by
    simpa [span, leftPos] using length_eq_span_of_mem_language hu
  rw [← hlen, List.take_left, List.drop_left]
  exact ⟨hu, hv⟩

/-- If `P` (nonempty) occurs at position `p` in `T`, then `P` occurs in the fragment
`T[s(p) .. t(p)]` (`0`-indexed `fragment (s(p)) (t(p) + 1)`) at offset `p - L_{s(p)}`
(`main.tex:224`). -/
theorem occursAt_fragment_of_occursAt {T : GDString α} {P : List α} {p : ℕ}
    (hP : 0 < P.length) (hocc : T.OccursAt P p) :
    (T.fragment (T.segOfPos p) (T.endSegOfPos P.length p + 1)).OccursAt P
      (p - T.leftPos (T.segOfPos p)) := by
  obtain ⟨hlen, S, hS, hpref⟩ := hocc
  set i := T.segOfPos p
  set j := T.endSegOfPos P.length p
  have hp_lt : p < T.span := by omega
  have hpend_lt : p + P.length - 1 < T.span := by omega
  have hi_le_j : i ≤ j := segOfPos_mono (by omega) hpend_lt
  have hLi_le : T.leftPos i ≤ p := leftPos_segOfPos_le hp_lt
  have hj_lt : j < T.length := segOfPos_lt hpend_lt
  have hpend_lt_Rj : p + P.length - 1 < T.rightPos j := lt_rightPos_segOfPos hpend_lt
  have hLj1 : T.leftPos (j + 1) = T.rightPos j := (rightPos_eq_leftPos_succ hj_lt).symm
  obtain ⟨-, hdrop⟩ := split_mem_language_at hS i
  set T' : GDString α := ⟨T.segments.drop i⟩
  obtain ⟨hfrag_mem, -⟩ := split_mem_language_at hdrop (j + 1 - i)
  have hfrag_eq : GDString.mk (T'.segments.take (j + 1 - i)) = T.fragment i (j + 1) := by
    rfl
  rw [hfrag_eq] at hfrag_mem
  have hT'_left : T'.leftPos (j + 1 - i) = T.leftPos (j + 1) - T.leftPos i := by
    have htake_eq : T.segments.take (j + 1) =
        T.segments.take i ++ (T.segments.drop i).take (j + 1 - i) := by
      have h1 : i + (j + 1 - i) = j + 1 := by omega
      rw [← h1, List.take_add, Nat.add_sub_cancel_left]
    have hsum := congrArg (fun l : List (GDSegment α) ↦ (l.map GDSegment.width).sum) htake_eq
    simp only [List.map_append, List.sum_append] at hsum
    change ((T.segments.drop i).take (j + 1 - i) |>.map GDSegment.width).sum =
      ((T.segments.take (j + 1)).map GDSegment.width).sum -
        ((T.segments.take i).map GDSegment.width).sum
    omega
  have hspan_frag : (T.fragment i (j + 1)).span = T.rightPos j - T.leftPos i := by
    rw [← hLj1, ← hT'_left]
    rfl
  refine ⟨by omega, (S.drop (T.leftPos i)).take (T'.leftPos (j + 1 - i)), hfrag_mem, ?_⟩
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel' hLi_le]
  have hsub : P.length ≤ T'.leftPos (j + 1 - i) - (p - T.leftPos i) := by omega
  obtain ⟨v, hv⟩ := hpref
  have htake : (S.drop p).take (T'.leftPos (j + 1 - i) - (p - T.leftPos i)) =
      P ++ v.take (T'.leftPos (j + 1 - i) - (p - T.leftPos i) - P.length) := by
    rw [← hv, List.take_append]
    simp [List.take_of_length_le hsub]
  rw [htake]
  exact List.prefix_append _ _

/-! ### Width-Grouped Statistics (`main.tex:226`) -/

/-- Every width in `T.widths` is positive. -/
theorem pos_of_mem_widths {T : GDString α} {k : ℕ} (hk : k ∈ T.widths) : 0 < k := by
  simp only [widths, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨seg, _, rfl⟩ := hk
  exact seg.width_pos

/-- Membership characterization for `T.widths`. -/
theorem mem_widths_iff {T : GDString α} {k : ℕ} :
    k ∈ T.widths ↔ ∃ seg ∈ T.segments, seg.width = k := by
  simp [widths]

/-- `leftPos i` equals the sum of widths of the first `i` segments. -/
theorem leftPos_eq_sum_take (T : GDString α) (i : ℕ) :
    T.leftPos i = ((T.segments.take i).map GDSegment.width).sum := by rfl

/-- `T.size` equals the sum of segment sizes. -/
theorem size_eq_sum_map (T : GDString α) :
    T.size = (T.segments.map GDSegment.size).sum := by
  unfold size toEDString EDString.size
  simp only [List.map_map]
  rfl

/-- `T.cardOfWidth k` equals the filtered sum of segment cardinalities. -/
theorem cardOfWidth_eq_sum_filter (T : GDString α) (k : ℕ) :
    T.cardOfWidth k = ((T.segments.filter fun seg ↦ seg.width == k).map GDSegment.card).sum := by
  rfl

@[simp]
theorem size_mk_nil : (GDString.mk ([] : List (GDSegment α))).size = 0 := by rfl

@[simp]
theorem size_mk_cons (seg : GDSegment α) (rest : List (GDSegment α)) :
    (GDString.mk (seg :: rest)).size = seg.size + (GDString.mk rest).size := by
  simp [size_eq_sum_map]

/-- Every width in `T.widths` is at most `T.span`. -/
theorem le_span_of_mem_widths {T : GDString α} {k : ℕ} (hk : k ∈ T.widths) : k ≤ T.span := by
  simp only [widths, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨seg, hseg, rfl⟩ := hk
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨seg, hseg, rfl⟩)

/-- `N_k = k · B_k` for every width `k` (`main.tex:226`). -/
theorem sizeOfWidth_eq_mul_cardOfWidth (T : GDString α) (k : ℕ) :
    T.sizeOfWidth k = k * T.cardOfWidth k := by
  rcases T with ⟨segs⟩
  unfold sizeOfWidth cardOfWidth
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    by_cases h : seg.width = k
    · simp only [List.filter_cons, beq_iff_eq, h, ↓reduceIte, List.map_cons, List.sum_cons,
        ih, seg.size_eq_width_mul_card]
      ring
    · simp [beq_iff_eq, h, ih]

/-- Membership in `𝒱_k` characterizes strings appearing in some width-`k` segment. -/
theorem mem_vocabOfWidth_iff [DecidableEq α] {T : GDString α} {k : ℕ} {s : List α} :
    s ∈ T.vocabOfWidth k ↔ ∃ seg ∈ T.segments, seg.width = k ∧ s ∈ seg.strings := by
  rcases T with ⟨segs⟩
  unfold vocabOfWidth
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    by_cases h : seg.width = k
    · simp only [List.filter_cons, beq_iff_eq, h, ↓reduceIte, List.foldr_cons, Finset.mem_union,
        ih, List.mem_cons]
      constructor
      · rintro (hs | ⟨seg', hseg', hw, hs⟩)
        · exact ⟨seg, Or.inl rfl, h, hs⟩
        · exact ⟨seg', Or.inr hseg', hw, hs⟩
      · rintro ⟨seg', rfl | hseg', hw, hs⟩
        · exact Or.inl hs
        · exact Or.inr ⟨seg', hseg', hw, hs⟩
    · simp only [List.filter_cons, beq_iff_eq, h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨seg', hseg', hw, hs⟩
        exact ⟨seg', Or.inr hseg', hw, hs⟩
      · rintro ⟨seg', rfl | hseg', hw, hs⟩
        · exact absurd hw h
        · exact ⟨seg', hseg', hw, hs⟩

/-- Every string in `𝒱_k` has length `k`. -/
theorem length_eq_of_mem_vocabOfWidth [DecidableEq α] {T : GDString α} {k : ℕ} {s : List α}
    (hs : s ∈ T.vocabOfWidth k) : s.length = k := by
  obtain ⟨seg, _, hw, hmem⟩ := mem_vocabOfWidth_iff.mp hs
  rw [seg.length_eq s hmem, hw]

/-- `|𝒱_k| ≤ B_k` (`main.tex:226`). -/
theorem card_vocabOfWidth_le [DecidableEq α] (T : GDString α) (k : ℕ) :
    (T.vocabOfWidth k).card ≤ T.cardOfWidth k := by
  rcases T with ⟨segs⟩
  unfold vocabOfWidth cardOfWidth
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    by_cases h : seg.width = k
    · simp only [List.filter_cons, beq_iff_eq, h, ↓reduceIte, List.foldr_cons, List.map_cons,
        List.sum_cons]
      set tailVocab : Finset (List α) :=
        (rest.filter fun (s : GDSegment α) ↦ s.width == k).foldr (fun s acc ↦ s.strings ∪ acc) ∅
      calc (seg.strings ∪ tailVocab).card
          ≤ seg.strings.card + tailVocab.card := Finset.card_union_le _ _
        _ ≤ seg.card + _ := Nat.add_le_add_left ih _
    · simp [beq_iff_eq, h, ih]

/-- Helper: summing filtered sums over all keys equals the total sum. -/
private lemma sum_filter_map_eq (segs : List (GDSegment α)) (f : GDSegment α → ℕ)
    (W : Finset ℕ) (hW : ∀ seg ∈ segs, seg.width ∈ W) :
    ∑ k ∈ W, ((segs.filter fun seg ↦ seg.width == k).map f).sum = (segs.map f).sum := by
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    have hmem : seg.width ∈ W := hW seg (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.width ∈ W := fun s hs ↦ hW s (List.mem_cons_of_mem _ hs)
    have hstep : ∀ k ∈ W,
        (((seg :: rest).filter fun s ↦ s.width == k).map f).sum =
          (if seg.width = k then f seg else 0) +
            ((rest.filter fun s ↦ s.width == k).map f).sum := by
      intro k _
      by_cases hk : seg.width = k <;> simp [hk]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ih hrest, List.map_cons, List.sum_cons]
    simp [hmem]

/-- `∑_k N_k = N` (`main.tex:226`). -/
theorem sum_sizeOfWidth_eq_size (T : GDString α) :
    ∑ k ∈ T.widths, T.sizeOfWidth k = T.size := by
  unfold sizeOfWidth size toEDString EDString.size
  rw [sum_filter_map_eq T.segments GDSegment.size T.widths]
  · simp [List.map_map, Function.comp_def]
    rfl
  · intro seg hseg
    simp only [widths, List.mem_toFinset, List.mem_map]
    exact ⟨seg, hseg, rfl⟩

/-- `∑_k B_k = B` (`main.tex:226`). -/
theorem sum_cardOfWidth_eq_card (T : GDString α) :
    ∑ k ∈ T.widths, T.cardOfWidth k = T.card := by
  unfold cardOfWidth card toEDString EDString.card
  rw [sum_filter_map_eq T.segments GDSegment.card T.widths]
  · simp [GDSegment.toEDSegment, EDSegment.card, List.map_map, Function.comp_def]
    rfl
  · intro seg hseg
    simp only [widths, List.mem_toFinset, List.mem_map]
    exact ⟨seg, hseg, rfl⟩

/-- For every width `k ∈ T.widths`, `1 ≤ B_k`. -/
theorem cardOfWidth_pos_of_mem_widths {T : GDString α} {k : ℕ} (hk : k ∈ T.widths) :
    0 < T.cardOfWidth k := by
  simp only [widths, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨seg, hseg, rfl⟩ := hk
  unfold cardOfWidth
  have hmem : seg ∈ T.segments.filter fun s ↦ s.width == seg.width :=
    List.mem_filter.mpr ⟨hseg, by simp⟩
  exact Nat.lt_of_lt_of_le seg.card_pos (List.le_sum_of_mem (List.mem_map.mpr ⟨seg, hmem, rfl⟩))

/-- For every width `k ∈ T.widths`, `1 ≤ N_k`. -/
theorem sizeOfWidth_pos_of_mem_widths {T : GDString α} {k : ℕ} (hk : k ∈ T.widths) :
    0 < T.sizeOfWidth k := by
  rw [sizeOfWidth_eq_mul_cardOfWidth]
  exact Nat.mul_pos (pos_of_mem_widths hk) (cardOfWidth_pos_of_mem_widths hk)

end GDString

/-! ## Example 1 (`main.tex:228-230`) -/

/-- Two-letter alphabet `{a, b}` used in Example 1 (`main.tex:228-230`) and Section 4.3. -/
inductive BinaryAlpha where
  /-- Character `a`. -/
  | a
  /-- Character `b`. -/
  | b
  deriving DecidableEq, Repr

/-- Example 1 (`main.tex:228-230`):
`T = {ba, ab} · {b, a} · {aa, ba} · {a}`. -/
def exampleGDString : GDString BinaryAlpha where
  segments :=
    [ ⟨2, by omega, {[.b, .a], [.a, .b]}, by simp, by decide⟩,
      ⟨1, by omega, {[.b], [.a]}, by simp, by decide⟩,
      ⟨2, by omega, {[.a, .a], [.b, .a]}, by simp, by decide⟩,
      ⟨1, by omega, {[.a]}, by simp, by decide⟩ ]

/-- Verification of all numerical parameters in Example 1 (`main.tex:228-230`):
`n = 4`, `N = 11`, `B = 7`, `L = 6`, `N_1 = 3`, `N_2 = 8`, `B_1 = 3`, `B_2 = 4`,
`𝒱_1 = {a, b}`, and `𝒱_2 = {ab, ba, aa}`. -/
theorem exampleGDString_metrics :
    exampleGDString.length = 4 ∧
      exampleGDString.size = 11 ∧
      exampleGDString.card = 7 ∧
      exampleGDString.span = 6 ∧
      exampleGDString.sizeOfWidth 1 = 3 ∧
      exampleGDString.sizeOfWidth 2 = 8 ∧
      exampleGDString.cardOfWidth 1 = 3 ∧
      exampleGDString.cardOfWidth 2 = 4 ∧
      exampleGDString.vocabOfWidth 1 = {[.a], [.b]} ∧
      exampleGDString.vocabOfWidth 2 = {[.a, .b], [.b, .a], [.a, .a]} := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Verification of the occurrences in Example 1 (`main.tex:229`):
`P = aba` occurs in `exampleGDString` at exactly `0`-indexed positions `0, 1, 2`
(corresponding to `1`-indexed positions `1, 2, 3`). -/
theorem exampleGDString_occursAt_aba_iff (p : ℕ) :
    exampleGDString.OccursAt [.a, .b, .a] p ↔ p = 0 ∨ p = 1 ∨ p = 2 := by
  constructor
  · rintro ⟨hlen, S, hS, hpref⟩
    have hspan : exampleGDString.span = 6 := rfl
    rw [hspan] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso
      simp only [exampleGDString, GDString.toEDString, EDString.language, List.map_cons,
        List.map_nil, GDSegment.toEDSegment, EDString.languageList, mem_stringProd_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff] at hS
      rcases hS with ⟨s₁, hs₁, _, ⟨s₂, hs₂, _, ⟨s₃, hs₃, _, ⟨s₄, hs₄, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        rcases hs₃ with rfl | rfl <;> simp only [hs₄, List.append_nil, List.cons_append,
          List.nil_append, List.drop_succ_cons, List.drop_zero] at hpref <;>
        simp at hpref
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, [.a, .b, .a, .a, .a, .a], ?_, by simp⟩
      simp only [exampleGDString, GDString.toEDString, EDString.language, List.map_cons,
        List.map_nil, GDSegment.toEDSegment, EDString.languageList, mem_stringProd_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff]
      exact ⟨[.a, .b], Or.inr rfl, [.a, .a, .a, .a],
        ⟨[.a], Or.inr rfl, [.a, .a, .a],
          ⟨[.a, .a], Or.inl rfl, [.a], ⟨[.a], rfl, [], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · refine ⟨by decide, [.b, .a, .b, .a, .a, .a], ?_, by simp⟩
      simp only [exampleGDString, GDString.toEDString, EDString.language, List.map_cons,
        List.map_nil, GDSegment.toEDSegment, EDString.languageList, mem_stringProd_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff]
      exact ⟨[.b, .a], Or.inl rfl, [.b, .a, .a, .a],
        ⟨[.b], Or.inl rfl, [.a, .a, .a],
          ⟨[.a, .a], Or.inl rfl, [.a], ⟨[.a], rfl, [], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · refine ⟨by decide, [.b, .a, .a, .b, .a, .a], ?_, by simp⟩
      simp only [exampleGDString, GDString.toEDString, EDString.language, List.map_cons,
        List.map_nil, GDSegment.toEDSegment, EDString.languageList, mem_stringProd_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff]
      exact ⟨[.b, .a], Or.inl rfl, [.a, .b, .a, .a],
        ⟨[.a], Or.inr rfl, [.b, .a, .a],
          ⟨[.b, .a], Or.inr rfl, [.a], ⟨[.a], rfl, [], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

end Papers.arxiv_2607_08566
