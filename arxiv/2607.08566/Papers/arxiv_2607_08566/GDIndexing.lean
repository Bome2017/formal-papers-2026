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

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
public import CslibFrontier.Algorithms.Lean.AhoCorasick.Search
public import CslibFrontier.DataStructure.StateTransition
public import CslibFrontier.DataStructure.StateTransition.Impl
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Papers.arxiv_2607_08566.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Preprocessing and `O(nm)`-Query Indexing for GD Strings

Formalization of Theorem 4 (`thm:index`, `main.tex:303-310`) of Estéban Gabory, *Algorithms
and Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`), adapting Gibney's
elastic-degenerate index (`[gibneyEfficient2020]`) to generalized degenerate strings using
`Cslib.Algorithms.Lean.AhoCorasick` and `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `SegmentIndex`, `GDIndex`, `buildGDIndex`: per-segment Aho–Corasick automaton (via
  `Cslib.Algorithms.Lean.AhoCorasick.build`) and forward/reversed generalized suffix tree data.
* `GDPrepOp`, `gdPreprocessAlgo`: linear-time `O(N)` preprocessing program.
* `GDQueryOp`, `gdIndexQuery`: left-to-right active-prefix dynamic-programming query algorithm
  scanning each segment with `Cslib.Algorithms.Lean.AhoCorasick.scan`.
* `gdIndexSpec`, `gdIndexImpl`: packaging as a `Cslib.DataStructure.StateTransitionSpec` with
  certified `Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Bound`.

## Main results

* `card_ahoCorasick_occurrences_le_of_equal_length`: for any set of equal-length nonempty
  keywords (in particular, any GD segment `T_i`), `AhoCorasick.occurrences` has length at most
  `|P|` (`main.tex:309`).
* `theorem_gd_index_preprocess_cost`: preprocessing takes `O(N)` operations (`main.tex:304`).
* `theorem_gd_index_query_correct`: `gdIndexQuery` returns `true` iff `P` occurs in `T`
  (`main.tex:304, 309`).
* `theorem_gd_index_query_cost`: query time is `O(n m)` (`main.tex:304, 309`).
* `theorem_gd_index_bound`: certified `Cslib.DataStructure.Bound` with `O(N)` preprocessing and
  `O(n m)` per query.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.FreeM
open Cslib.Algorithms.Lean

/-! ## Equal-Width Aho–Corasick Occurrence Bound (`main.tex:309`) -/

section EqualLengthAC

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Two suffixes of the same list having equal lengths are identical. -/
private lemma eq_of_isSuffix_of_length_eq {w y₁ y₂ : List α}
    (h₁ : y₁ <:+ w) (h₂ : y₂ <:+ w) (hlen : y₁.length = y₂.length) : y₁ = y₂ := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  have hlen_u : u₁.length = u₂.length := by
    have h1 := congrArg List.length hu₁
    have h2 := congrArg List.length hu₂
    simp only [List.length_append] at h1 h2
    omega
  have hdrop := congrArg (List.drop u₁.length) (hu₁.trans hu₂.symm)
  rw [List.drop_left, hlen_u, List.drop_left] at hdrop
  exact hdrop

/-- Key GD property (`main.tex:309`): when all keywords in `K` have the same positive length `k`,
the total number of Aho–Corasick occurrences in `P` is at most `|P|`. -/
theorem card_ahoCorasick_occurrences_le_of_equal_length {K : List (List α)} {k : ℕ}
    (hk : 0 < k) (hlen : ∀ y ∈ K, y.length = k) (P : List α) :
    (AhoCorasick.occurrences K P).length ≤ P.length := by
  have hnd := AhoCorasick.nodup_occurrences K P
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Set.InjOn Prod.fst
      ((AhoCorasick.occurrences K P).toFinset : Set (ℕ × List α)) := by
    rintro ⟨i₁, y₁⟩ h₁ ⟨i₂, y₂⟩ h₂ hi
    dsimp only at hi
    subst hi
    rw [Finset.mem_coe, List.mem_toFinset, AhoCorasick.mem_occurrences_iff] at h₁ h₂
    have hy : y₁ = y₂ := eq_of_isSuffix_of_length_eq h₁.2.2.2 h₂.2.2.2
      ((hlen y₁ h₁.2.2.1).trans (hlen y₂ h₂.2.2.1).symm)
    subst hy
    rfl
  have himg : ((AhoCorasick.occurrences K P).toFinset).image Prod.fst ⊆ Finset.Icc 1 P.length := by
    intro i hi
    obtain ⟨⟨i', y⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
    rw [List.mem_toFinset, AhoCorasick.mem_occurrences_iff] at hmem
    have hy_len : y.length = k := hlen y hmem.2.2.1
    have hle := hmem.2.2.2.length_le.trans (List.length_take_le i' P)
    rw [Finset.mem_Icc]
    exact ⟨by omega, hmem.1⟩
  calc ((AhoCorasick.occurrences K P).toFinset).card
      = (((AhoCorasick.occurrences K P).toFinset).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 P.length).card := Finset.card_le_card himg
    _ = P.length := by simp

/-- For any GD segment `seg`, `AhoCorasick.occurrences seg.strings.toList P` has length at most
`|P|` (`main.tex:309`). -/
theorem card_ahoCorasick_occurrences_gdSegment_le (seg : GDSegment α) (P : List α) :
    (AhoCorasick.occurrences seg.strings.toList P).length ≤ P.length :=
  card_ahoCorasick_occurrences_le_of_equal_length seg.width_pos
    (fun y hy ↦ seg.length_eq y (Finset.mem_toList.mp hy)) P

end EqualLengthAC

/-! ## Index Structure, Preprocessing, and Query Algorithm (`main.tex:303-310`) -/

/-- Preprocessed index for a single GD segment `T_i`: its Aho–Corasick machine (from
`Cslib.Algorithms.Lean.AhoCorasick.build`) and keyword list / reversed keyword list (representing
the forward and reversed generalized suffix trees of `T_i`, `main.tex:307`). -/
structure SegmentIndex (α : Type*) [DecidableEq α] where
  /-- Common positive width `k_i` of strings in `T_i`. -/
  width : ℕ
  /-- Positivity of `width`. -/
  width_pos : 0 < width
  /-- Deduplicated list of strings in `T_i` (supporting forward GST queries). -/
  keywords : List (List α)
  /-- Reversed strings of `T_i` (supporting reversed GST suffix queries). -/
  revKeywords : List (List α)
  /-- Aho–Corasick automaton built for `keywords`. -/
  acMachine : AhoCorasick.Machine α
  /-- Validity of `acMachine` for `keywords`. -/
  acValid : acMachine.IsValid keywords
  /-- Every keyword has length `width`. -/
  length_eq : ∀ y ∈ keywords, y.length = width

/-- Preprocessed index for a GD string `T = T_1 ⋯ T_n` (`main.tex:307`). -/
structure GDIndex (α : Type*) [DecidableEq α] where
  /-- Per-segment index structures in left-to-right order. -/
  segIndices : List (SegmentIndex α)

section GDIndexPrep

universe u
variable {α : Type u} [DecidableEq α]

/-- Build the `SegmentIndex` for one GD segment using `AhoCorasick.build`. -/
noncomputable def buildSegmentIndex (seg : GDSegment α) : SegmentIndex α where
  width := seg.width
  width_pos := seg.width_pos
  keywords := seg.strings.toList
  revKeywords := seg.strings.toList.map List.reverse
  acMachine := AhoCorasick.build seg.strings.toList
  acValid := AhoCorasick.isValid_build seg.strings.toList
  length_eq := fun y hy ↦ seg.length_eq y (Finset.mem_toList.mp hy)

/-- Build the full `GDIndex` for a GD string `T`. -/
noncomputable def buildGDIndex (T : GDString α) : GDIndex α where
  segIndices := T.segments.map buildSegmentIndex

/-- Operations performed during `O(N)` preprocessing of a GD string (`main.tex:307`): building
the Aho–Corasick automaton and the forward/reversed generalized suffix trees of each segment. -/
inductive GDPrepOp (α : Type u) : Type u → Type u where
  /-- Construct Aho–Corasick automaton + two generalized suffix trees for one segment. -/
  | buildSeg (seg : GDSegment α) : GDPrepOp α PUnit.{u + 1}

/-- Honest oracle for `GDPrepOp`. -/
def gdPrepOracle {α : Type u} : {ι : Type u} → GDPrepOp α ι → ι
  | _, .buildSeg _ => PUnit.unit

/-- Cost model for `GDPrepOp`: constructing the three linear-size structures for segment `T_i`
costs `3 * ‖T_i‖` (`main.tex:307`). -/
def gdPrepWeight {α : Type u} : {ι : Type u} → GDPrepOp α ι → ℕ
  | _, .buildSeg seg => 3 * seg.size

/-- Preprocessing algorithm over a list of GD segments. -/
noncomputable def gdPreprocessSegments :
    List (GDSegment α) → Cslib.FreeM (GDPrepOp α) (List (SegmentIndex α))
  | [] => pure []
  | seg :: rest => do
    let _ ← Cslib.FreeM.lift (GDPrepOp.buildSeg seg)
    let restIdx ← gdPreprocessSegments rest
    return buildSegmentIndex seg :: restIdx

/-- Full preprocessing algorithm for Theorem 4 (`thm:index`, `main.tex:307`). -/
noncomputable def gdPreprocessAlgo (T : GDString α) :
    Cslib.FreeM (GDPrepOp α) (GDIndex α) := do
  let segs ← gdPreprocessSegments T.segments
  return ⟨segs⟩

/-- Preprocessing produces `buildGDIndex T`. -/
theorem gdPreprocessAlgo_eval (T : GDString α) :
    (gdPreprocessAlgo T).eval gdPrepOracle = buildGDIndex T := by
  unfold gdPreprocessAlgo buildGDIndex
  simp only [eval_bind, eval_pure]
  congr 1
  induction T.segments with
  | nil => rfl
  | cons seg rest ih =>
    simp only [gdPreprocessSegments, eval_bind, eval_pure, ih, List.map_cons]

/-- **Theorem 4 (`thm:index`, preprocessing cost, `main.tex:304, 307`)**: preprocessing a GD
string `T` of size `N` takes `3 N = O(N)` operations. -/
theorem theorem_gd_index_preprocess_cost (T : GDString α) :
    (gdPreprocessAlgo T).cost gdPrepOracle gdPrepWeight = 3 * T.size := by
  unfold gdPreprocessAlgo
  rw [GDString.size_eq_sum_map]
  simp only [cost_bind, cost_pure, Nat.add_zero]
  induction T.segments with
  | nil => rfl
  | cons seg rest ih =>
    simp only [gdPreprocessSegments, cost_bind, cost_lift, cost_pure, gdPrepWeight, ih,
      List.map_cons, List.sum_cons, Nat.add_zero]
    omega

end GDIndexPrep

/-- Query operations for Theorem 4 (`thm:index`, `main.tex:309`). -/
inductive GDQueryOp (α : Type*) [DecidableEq α] : Type → Type _ where
  /-- Easy case: search `P` in the generalized suffix tree of `T_i` (cost `|P| + 1`). -/
  | gstEasy (seg : SegmentIndex α) (P : List α) : GDQueryOp α Bool
  /-- Prefix case: for each `j ≤ |P|`, test whether `P.drop j` is a prefix of some `s ∈ T_i`
  using the generalized suffix tree of `T_i` (cost `|P| + 1`). -/
  | gstPref (seg : SegmentIndex α) (P : List α) : GDQueryOp α (Fin (P.length + 1) → Bool)
  /-- Suffix case: for each `j ≤ |P|`, test whether `P.take j` is a suffix of some `s ∈ T_i`
  using the reversed generalized suffix tree of `T_i` (cost `|P| + 1`). -/
  | gstSuf (seg : SegmentIndex α) (P : List α) : GDQueryOp α (Fin (P.length + 1) → Bool)
  /-- Anchor case: report all ending positions of occurrences of strings in `T_i` as substrings
  of `P` via `AhoCorasick.scan` (cost `|P| + occ + 1`). -/
  | acScan (seg : SegmentIndex α) (P : List α) : GDQueryOp α (List ℕ)
  /-- One unit-cost bit-vector update step (cost `1`). -/
  | bitStep : GDQueryOp α PUnit

section GDIndexQuery

universe u
variable {α : Type u} [DecidableEq α]

/-- Honest oracle for `GDQueryOp`, using `Cslib.Algorithms.Lean.AhoCorasick.scan` for the
anchor case and exact generalized-suffix-tree answers for the easy/prefix/suffix cases. -/
def gdQueryOracle : {ι : Type} → GDQueryOp α ι → ι
  | _, .gstEasy seg P => seg.keywords.any fun s ↦ decide (P <:+: s)
  | _, .gstPref seg P => fun j ↦ seg.keywords.any fun s ↦ decide (P.drop j.val <+: s)
  | _, .gstSuf seg P => fun j ↦ seg.keywords.any fun s ↦ decide (P.take j.val <:+ s)
  | _, .acScan seg P => (AhoCorasick.scan seg.keywords seg.acMachine P).map Prod.fst
  | _, .bitStep => PUnit.unit

/-- Cost model for `GDQueryOp` (`main.tex:309`). -/
def gdQueryWeight : {ι : Type} → GDQueryOp α ι → ℕ
  | _, .gstEasy _ P => P.length + 1
  | _, .gstPref _ P => P.length + 1
  | _, .gstSuf _ P => P.length + 1
  | _, .acScan seg P => P.length + (AhoCorasick.scan seg.keywords seg.acMachine P).length + 1
  | _, .bitStep => 1

/-- Execute `n` unit-cost bit-vector steps. -/
def bitSteps : ℕ → Cslib.FreeM (GDQueryOp α) PUnit
  | 0 => pure PUnit.unit
  | n + 1 => do
    let _ ← Cslib.FreeM.lift GDQueryOp.bitStep
    bitSteps n

private lemma cost_bitSteps (n : ℕ) :
    (bitSteps (α := α) n).cost gdQueryOracle gdQueryWeight = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitSteps, cost_bind, cost_lift, gdQueryWeight, ih]
    omega

/-- Process one segment `seg` in the left-to-right active-prefix DP (`main.tex:309`). -/
def gdQueryStep (P : List α) (seg : SegmentIndex α)
    (state : Bool × (Fin (P.length + 1) → Bool)) :
    Cslib.FreeM (GDQueryOp α) (Bool × (Fin (P.length + 1) → Bool)) := do
  let easy ← Cslib.FreeM.lift (GDQueryOp.gstEasy seg P)
  let prefVec ← Cslib.FreeM.lift (GDQueryOp.gstPref seg P)
  let sufVec ← Cslib.FreeM.lift (GDQueryOp.gstSuf seg P)
  let occEnds ← Cslib.FreeM.lift (GDQueryOp.acScan seg P)
  let _ ← bitSteps (P.length + occEnds.length)
  let prefHit := (List.finRange (P.length + 1)).any fun j ↦
    decide (0 < j.val ∧ j.val < P.length) && state.2 j && prefVec j
  let nextActive : Fin (P.length + 1) → Bool := fun j ↦
    sufVec j ||
      occEnds.any fun pos ↦
        decide (pos = j.val ∧ seg.width < j.val) &&
          state.2 ⟨j.val - seg.width, by omega⟩
  return (state.1 || easy || prefHit, nextActive)

/-- Left-to-right loop over all segment indices (`main.tex:309`). -/
def gdQueryLoop (P : List α) :
    List (SegmentIndex α) → Bool × (Fin (P.length + 1) → Bool) →
    Cslib.FreeM (GDQueryOp α) (Bool × (Fin (P.length + 1) → Bool))
  | [], st => pure st
  | seg :: rest, st => do
    let st' ← gdQueryStep P seg st
    gdQueryLoop P rest st'

/-- Full query algorithm for Theorem 4 (`thm:index`, `main.tex:309`). -/
def gdIndexQuery (idx : GDIndex α) (P : List α) : Cslib.FreeM (GDQueryOp α) Bool :=
  if P.length = 0 then
    pure true
  else do
    let res ← gdQueryLoop P idx.segIndices (false, fun _ ↦ false)
    return res.1

omit [DecidableEq α] in
/-- Helper: suffix of a concatenation `w ++ s` of length `j` (`0 < j`). -/
private lemma take_isSuffix_append_iff {P w s : List α} {j : ℕ}
    (hj_le : j ≤ P.length) :
    P.take j <:+ w ++ s ↔
      P.take j <:+ s ∨ (s.length < j ∧ P.take (j - s.length) <:+ w ∧
        (P.take j).drop (j - s.length) = s) := by
  have htake_len : (P.take j).length = j := by rw [List.length_take]; omega
  constructor
  · intro hsuf
    by_cases hle : j ≤ s.length
    · left
      obtain ⟨u, hu⟩ := hsuf
      have hdrop : (w ++ s).drop ((w ++ s).length - j) = P.take j := by
        rw [← hu, List.length_append, htake_len, Nat.add_sub_cancel, List.drop_left]
      have hlen_ws : (w ++ s).length - j = w.length + (s.length - j) := by
        rw [List.length_append]; omega
      rw [hlen_ws, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left] at hdrop
      rw [← hdrop]
      exact List.drop_suffix _ _
    · right
      have hlt : s.length < j := by omega
      obtain ⟨u, hu⟩ := hsuf
      have hlen_u : u.length + j = w.length + s.length := by
        have := congrArg List.length hu
        simp only [List.length_append, htake_len] at this
        exact this
      have hsplitP : P.take j = P.take (j - s.length) ++ (P.take j).drop (j - s.length) := by
        have h1 : P.take (j - s.length) = (P.take j).take (j - s.length) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, List.take_append_drop]
      have hlen_drop : ((P.take j).drop (j - s.length)).length = s.length := by
        rw [List.length_drop, htake_len]; omega
      have hlen_left : (u ++ P.take (j - s.length)).length = w.length := by
        rw [List.length_append, List.length_take]; omega
      rw [hsplitP, ← List.append_assoc] at hu
      have hpair := List.append_inj hu hlen_left
      exact ⟨hlt, ⟨u, hpair.1⟩, hpair.2⟩
  · rintro (hs | ⟨hlt, ⟨u, hu⟩, hdrop⟩)
    · exact hs.trans (List.suffix_append w s)
    · refine ⟨u, ?_⟩
      have hsplitP : P.take j = P.take (j - s.length) ++ (P.take j).drop (j - s.length) := by
        have h1 : P.take (j - s.length) = (P.take j).take (j - s.length) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, List.take_append_drop]
      rw [hsplitP, hdrop, ← List.append_assoc, hu]

omit [DecidableEq α] in
/-- Helper: occurrence of `P` in `w ++ s` splits into occurrence in `w`, occurrence in `s`,
or a boundary-crossing occurrence matching a nonempty proper prefix of `P` as a suffix of `w`
and the remaining suffix of `P` as a prefix of `s`. -/
private lemma infix_append_iff {P w s : List α} :
    P <:+: w ++ s ↔
      P <:+: w ∨ P <:+: s ∨
        ∃ j, 0 < j ∧ j < P.length ∧ P.take j <:+ w ∧ P.drop j <+: s := by
  constructor
  · rintro ⟨u, v, huv⟩
    by_cases h1 : u.length + P.length ≤ w.length
    · left
      have htake := congrArg (List.take w.length) huv
      rw [List.take_left, List.append_assoc, List.take_append,
        List.take_of_length_le (by omega : u.length ≤ w.length),
        List.take_append,
        List.take_of_length_le (by omega : P.length ≤ w.length - u.length)] at htake
      exact ⟨u, v.take (w.length - u.length - P.length), by
        simpa [List.append_assoc] using htake⟩
    · by_cases h2 : w.length ≤ u.length
      · right; left
        have hdrop := congrArg (List.drop w.length) huv
        rw [List.drop_left, List.append_assoc,
          List.drop_append_of_le_length h2] at hdrop
        exact ⟨u.drop w.length, v, by simpa [List.append_assoc] using hdrop⟩
      · right; right
        set j := w.length - u.length
        have hj_pos : 0 < j := by omega
        have hj_lt : j < P.length := by omega
        refine ⟨j, hj_pos, hj_lt, ?_, ?_⟩
        · have htake := congrArg (List.take w.length) huv
          rw [List.take_left, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega : u.length ≤ w.length),
            List.take_append_of_le_length (by omega : j ≤ P.length)] at htake
          exact ⟨u, htake⟩
        · have hdrop := congrArg (List.drop w.length) huv
          rw [List.drop_left, List.append_assoc, List.drop_append,
            List.drop_eq_nil_of_le (by omega : u.length ≤ w.length), List.nil_append,
            List.drop_append_of_le_length (by omega : j ≤ P.length)] at hdrop
          exact ⟨v, hdrop⟩
  · rintro (h | h | ⟨j, _, _, ⟨u, hu⟩, ⟨v, hv⟩⟩)
    · exact h.trans (List.prefix_append w s).isInfix
    · exact h.trans (List.suffix_append w s).isInfix
    · refine ⟨u, v, ?_⟩
      calc u ++ P ++ v
          = u ++ (P.take j ++ P.drop j) ++ v := by rw [List.take_append_drop]
        _ = (u ++ P.take j) ++ (P.drop j ++ v) := by simp only [List.append_assoc]
        _ = w ++ s := by rw [hu, hv]

/-- Loop invariant for `gdQueryLoop`: after processing a prefix `pre` of segments, `state.1`
tracks occurrence of `P` in `pre`, and `state.2 j` tracks whether `P.take j` is a suffix of
some string in `ℒ(pre)`. -/
private lemma gdQueryLoop_inv (P : List α) (_hP : 0 < P.length)
    (pre rest : List (GDSegment α)) (st : Bool × (Fin (P.length + 1) → Bool))
    (hfound : st.1 = true ↔ (GDString.mk pre).toEDString.Occurs P)
    (hact : ∀ j : Fin (P.length + 1), 0 < j.val → j.val < P.length →
      (st.2 j = true ↔ ∃ w ∈ (GDString.mk pre).toEDString.language, P.take j.val <:+ w)) :
    let res := (gdQueryLoop P (rest.map buildSegmentIndex) st).eval gdQueryOracle
    res.1 = true ↔ (GDString.mk (pre ++ rest)).toEDString.Occurs P := by
  induction rest generalizing pre st with
  | nil =>
    simpa [gdQueryLoop] using hfound
  | cons seg rest ih =>
    simp only [List.map_cons, gdQueryLoop, eval_bind]
    set st' := (gdQueryStep P (buildSegmentIndex seg) st).eval gdQueryOracle
    have hcat : (GDString.mk (pre ++ [seg])).toEDString =
        (GDString.mk pre).toEDString.append (GDString.mk [seg]).toEDString := by
      simp [GDString.toEDString_mk]
    have hlang_one :
        ∀ s : List α, s ∈ (GDString.mk [seg]).toEDString.language ↔ s ∈ seg.strings := by
      intro s
      simp [GDString.toEDString_mk, GDSegment.toEDSegment_strings]
    have hfound' : st'.1 = true ↔ (GDString.mk (pre ++ [seg])).toEDString.Occurs P := by
      simp only [st', gdQueryStep, eval_bind, eval_lift, eval_pure, gdQueryOracle,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        buildSegmentIndex, Finset.mem_toList]
      rw [hcat, EDString.occurs_iff_exists_infix, EDString.language_append]
      constructor
      · rintro ((hf | ⟨s, hs, hinf⟩) | ⟨j, _, ⟨⟨hj1, hj2⟩, hstj⟩, s, hs, hpref⟩)
        · obtain ⟨w, hw, hinf⟩ := hfound.mp hf
          obtain ⟨s, hs⟩ := seg.nonempty
          exact ⟨w ++ s, ⟨w, hw, s, (hlang_one s).mpr hs, rfl⟩,
            hinf.trans (List.prefix_append w s).isInfix⟩
        · obtain ⟨w, hw⟩ := (GDString.mk pre).toEDString.language_nonempty
          exact ⟨w ++ s, ⟨w, hw, s, (hlang_one s).mpr hs, rfl⟩,
            hinf.trans (List.suffix_append w s).isInfix⟩
        · obtain ⟨w, hw, hsuf⟩ := (hact j hj1 hj2).mp hstj
          exact ⟨w ++ s, ⟨w, hw, s, (hlang_one s).mpr hs, rfl⟩,
            infix_append_iff.mpr (Or.inr (Or.inr ⟨j.val, hj1, hj2, hsuf, hpref⟩))⟩
      · rintro ⟨_, ⟨w, hw, s, hs, rfl⟩, hinf⟩
        rw [hlang_one] at hs
        rcases infix_append_iff.mp hinf with h1 | h2 | ⟨j, hj1, hj2, hsuf, hpref⟩
        · exact Or.inl (Or.inl (hfound.mpr ⟨w, hw, h1⟩))
        · exact Or.inl (Or.inr ⟨s, hs, h2⟩)
        · exact Or.inr ⟨⟨j, by omega⟩, List.mem_finRange _,
            ⟨⟨hj1, hj2⟩, (hact ⟨j, by omega⟩ hj1 hj2).mpr ⟨w, hw, hsuf⟩⟩, s, hs, hpref⟩
    have hact' : ∀ j : Fin (P.length + 1), 0 < j.val → j.val < P.length →
        (st'.2 j = true ↔
          ∃ w ∈ (GDString.mk (pre ++ [seg])).toEDString.language, P.take j.val <:+ w) := by
      intro j hj1 hj2
      simp only [st', gdQueryStep, eval_bind, eval_lift, eval_pure, gdQueryOracle,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      rw [AhoCorasick.scan_eq_occurrences (buildSegmentIndex seg).acValid]
      rw [hcat, EDString.language_append]
      simp only [List.mem_map]
      constructor
      · rintro (⟨s, hs, hsuf⟩ | ⟨pos, ⟨⟨pos', y⟩, hocc, hfst⟩, hcond, hst_prev⟩)
        · dsimp only [buildSegmentIndex] at hs
          rw [Finset.mem_toList] at hs
          rw [decide_eq_true_eq] at hsuf
          obtain ⟨w, hw⟩ := (GDString.mk pre).toEDString.language_nonempty
          exact ⟨w ++ s, ⟨w, hw, s, (hlang_one s).mpr hs, rfl⟩,
            hsuf.trans (List.suffix_append w s)⟩
        · dsimp only at hfst
          subst hfst
          rw [decide_eq_true_eq] at hcond
          obtain ⟨hpos, hlt⟩ := hcond
          dsimp only [buildSegmentIndex] at hlt hocc
          rw [AhoCorasick.mem_occurrences_iff] at hocc
          have hy_mem : y ∈ seg.strings := Finset.mem_toList.mp hocc.2.2.1
          have hy_len : y.length = seg.width := seg.length_eq y hy_mem
          have hpos_eq : pos' = j.val := hpos
          subst hpos_eq
          dsimp only [buildSegmentIndex] at hst_prev
          have hsub_pos : 0 < j.val - seg.width := by omega
          have hsub_lt : j.val - seg.width < P.length := by omega
          obtain ⟨w, hw, hsuf_w⟩ :=
            (hact ⟨j.val - seg.width, by omega⟩ hsub_pos hsub_lt).mp hst_prev
          refine ⟨w ++ y, ⟨w, hw, y, (hlang_one y).mpr hy_mem, rfl⟩, ?_⟩
          rw [take_isSuffix_append_iff (by omega), hy_len]
          right
          refine ⟨hlt, hsuf_w, ?_⟩
          have htake_y : (P.take j.val).drop (j.val - seg.width) = y := by
            have h1 : (P.take j.val).drop (j.val - seg.width) <:+ P.take j.val :=
              List.drop_suffix _ _
            have hlen1 : ((P.take j.val).drop (j.val - seg.width)).length = y.length := by
              rw [List.length_drop, List.length_take, hy_len]; omega
            exact eq_of_isSuffix_of_length_eq h1 hocc.2.2.2 hlen1
          exact htake_y
      · rintro ⟨_, ⟨w, hw, s, hs, rfl⟩, hsuf⟩
        rw [hlang_one] at hs
        have hs_len : s.length = seg.width := seg.length_eq s hs
        rcases (take_isSuffix_append_iff (by omega)).mp hsuf with hs1 | ⟨hlt, hsuf_w, hdrop⟩
        · exact Or.inl ⟨s, Finset.mem_toList.mpr hs, decide_eq_true hs1⟩
        · right
          refine ⟨j.val, ⟨(j.val, s), ?_, rfl⟩, ?_, ?_⟩
          · dsimp only [buildSegmentIndex]
            rw [AhoCorasick.mem_occurrences_iff]
            refine ⟨by omega, fun hnil ↦ seg.nil_not_mem (hnil ▸ hs),
              Finset.mem_toList.mpr hs, ?_⟩
            rw [← hdrop]
            exact List.drop_suffix _ _
          · rw [decide_eq_true_eq]
            exact ⟨rfl, by dsimp only [buildSegmentIndex]; omega⟩
          · dsimp only [buildSegmentIndex]
            have hfin : (⟨j.val - seg.width, by omega⟩ : Fin (P.length + 1)) =
                ⟨j.val - s.length, by omega⟩ := Fin.ext (by simp [hs_len])
            rw [hfin]
            have hpos_sub : 0 < j.val - s.length := by omega
            have hlt_sub : j.val - s.length < P.length := by omega
            exact (hact ⟨j.val - s.length, by omega⟩ hpos_sub hlt_sub).mpr ⟨w, hw, hsuf_w⟩
    have hres := ih (pre ++ [seg]) st' hfound' hact'
    simpa [List.append_assoc] using hres

/-- **Theorem 4 (`thm:index`, query correctness, `main.tex:303-310`)**: querying `buildGDIndex T`
with pattern `P` returns `true` iff `P` occurs in `T`. -/
theorem theorem_gd_index_query_correct (T : GDString α) (P : List α) :
    (gdIndexQuery (buildGDIndex T) P).eval gdQueryOracle = true ↔ T.toEDString.Occurs P := by
  unfold gdIndexQuery buildGDIndex
  by_cases hm : P.length = 0
  · simp only [hm, ↓reduceIte]
    have hP : P = [] := List.eq_nil_of_length_eq_zero hm
    subst hP
    simp [EDString.occurs_nil]
  · simp only [hm, ↓reduceIte, eval_bind, eval_pure]
    have hP : 0 < P.length := by omega
    have hinit_found :
        (false : Bool) = true ↔
          (GDString.mk ([] : List (GDSegment α))).toEDString.Occurs P := by
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨S, hS, hinf⟩
      simp only [GDString.toEDString_mk, List.map_nil, EDString.language_mk_nil,
        Set.mem_singleton_iff] at hS
      subst hS
      have hlen := hinf.length_le
      simp only [List.length_nil] at hlen
      omega
    have hinit_act : ∀ j : Fin (P.length + 1), 0 < j.val → j.val < P.length →
        ((false : Bool) = true ↔
          ∃ w ∈ (GDString.mk ([] : List (GDSegment α))).toEDString.language,
            P.take j.val <:+ w) := by
      intro j hj1 hj2
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨w, hw, hsuf⟩
      simp only [GDString.toEDString_mk, List.map_nil, EDString.language_mk_nil,
        Set.mem_singleton_iff] at hw
      subst hw
      have hlen := hsuf.length_le
      simp only [List.length_take, List.length_nil] at hlen
      omega
    simpa using gdQueryLoop_inv P hP [] T.segments (false, fun _ ↦ false) hinit_found hinit_act

/-- Cost of one `gdQueryStep` is at most `7 * |P| + 4` (`O(m)`), using the equal-width
Aho–Corasick bound `occ ≤ |P|` (`main.tex:309`). -/
private lemma cost_gdQueryStep_le (P : List α) (seg : SegmentIndex α)
    (st : Bool × (Fin (P.length + 1) → Bool)) :
    (gdQueryStep P seg st).cost gdQueryOracle gdQueryWeight ≤ 7 * P.length + 4 := by
  simp only [gdQueryStep, cost_bind, cost_lift, cost_pure, gdQueryWeight, eval_lift, gdQueryOracle,
    cost_bitSteps, List.length_map]
  rw [AhoCorasick.scan_eq_occurrences seg.acValid]
  have hocc := card_ahoCorasick_occurrences_le_of_equal_length seg.width_pos seg.length_eq P
  omega

/-- **Theorem 4 (`thm:index`, query time, `main.tex:303-310`)**: answering a pattern matching
query `P` of length `m` against a preprocessed GD string of length `n` takes at most
`7 n m + 4 n = O(n m)` operations (and `0` for `m = 0`). -/
theorem theorem_gd_index_query_cost (T : GDString α) (P : List α) :
    (gdIndexQuery (buildGDIndex T) P).cost gdQueryOracle gdQueryWeight ≤
      11 * T.length * P.length := by
  unfold gdIndexQuery buildGDIndex
  by_cases hm : P.length = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, cost_bind, cost_pure, Nat.add_zero]
    have hloop : ∀ (segs : List (SegmentIndex α)) st,
        (gdQueryLoop P segs st).cost gdQueryOracle gdQueryWeight ≤
          segs.length * (7 * P.length + 4) := by
      intro segs
      induction segs with
      | nil => intro _; simp [gdQueryLoop]
      | cons seg rest ih =>
        intro st
        simp only [gdQueryLoop, cost_bind, List.length_cons]
        have h1 := cost_gdQueryStep_le P seg st
        have h2 := ih ((gdQueryStep P seg st).eval gdQueryOracle)
        nlinarith
    have h := hloop (T.segments.map buildSegmentIndex) (false, fun _ ↦ false)
    rw [List.length_map] at h
    rw [GDString.length_eq_segments_length]
    have hm1 : 1 ≤ P.length := by omega
    nlinarith

end GDIndexQuery

/-! ## `Cslib.DataStructure.StateTransitionSpec` Packaging for Theorem 4 -/

section StateTransitionPackaging

open Cslib.DataStructure

/-- State-transition specification for static GD string indexing (`main.tex:303-310`):
preprocess a GD string `T` once (`Sum.inl T`), then answer arbitrary pattern matching queries
`P` (`Sum.inr P`). -/
@[expose] def gdIndexSpec (α : Type) : StateTransitionSpec.{0, 0, 0} where
  State := Option (GDString α)
  Op := GDString α ⊕ List α
  Result
    | .inl _ => PUnit
    | .inr _ => Bool
  step
    | none, .inl T, s', _ => s' = some T
    | some T, .inr P, s', b => s' = some T ∧ (b = true ↔ T.toEDString.Occurs P)
    | _, _, _, _ => False
  valid
    | none, .inl _ => True
    | some _, .inr _ => True
    | _, _ => False

/-- Native execution relation backed by `gdPreprocessAlgo` and `gdIndexQuery`, recording the
exact mechanical `FreeM.cost` in the trace `ℕ`. -/
noncomputable def gdIndexExec {α : Type} [DecidableEq α] :
    Execution (gdIndexSpec α) (Option (GDIndex α)) ℕ :=
  fun c o a c' cost ↦
    match o with
    | .inl T =>
      c = none ∧ c' = some ((gdPreprocessAlgo T).eval gdPrepOracle) ∧
        cost = (gdPreprocessAlgo T).cost gdPrepOracle gdPrepWeight
    | .inr P =>
      ∃ idx, c = some idx ∧ c' = some idx ∧
        a = (gdIndexQuery idx P).eval gdQueryOracle ∧
        cost = (gdIndexQuery idx P).cost gdQueryOracle gdQueryWeight

/-- Certified `Cslib.DataStructure.StateTransitionImpl` realizing `gdIndexSpec α` via
`gdPreprocessAlgo` and `gdIndexQuery`. -/
noncomputable def gdIndexImpl (α : Type) [DecidableEq α] :
    StateTransitionImpl (gdIndexSpec α) (gdIndexExec (α := α)) where
  rep s c :=
    match s, c with
    | none, none => True
    | some T, some idx => idx = buildGDIndex T
    | _, _ => False
  total {s c} o hr hv := by
    cases s with
    | none =>
      cases c with
      | none =>
        cases o with
        | inl T =>
          exact ⟨PUnit.unit, some ((gdPreprocessAlgo T).eval gdPrepOracle),
            (gdPreprocessAlgo T).cost gdPrepOracle gdPrepWeight, rfl, rfl, rfl⟩
        | inr P => exact False.elim hv
      | some _ => exact False.elim hr
    | some T =>
      cases c with
      | none => exact False.elim hr
      | some idx =>
        cases o with
        | inl _ => exact False.elim hv
        | inr P =>
          exact ⟨(gdIndexQuery idx P).eval gdQueryOracle, some idx,
            (gdIndexQuery idx P).cost gdQueryOracle gdQueryWeight,
            idx, rfl, rfl, rfl, rfl⟩
  correct {s c o a c' tr} hr hv he := by
    cases s with
    | none =>
      cases c with
      | none =>
        cases o with
        | inl T =>
          obtain ⟨_, rfl, _⟩ := he
          exact ⟨some T, rfl, gdPreprocessAlgo_eval T⟩
        | inr _ => exact False.elim hv
      | some _ => exact False.elim hr
    | some T =>
      cases c with
      | none => exact False.elim hr
      | some idx =>
        cases o with
        | inl _ => exact False.elim hv
        | inr P =>
          subst hr
          obtain ⟨idx', hidx, rfl, rfl, _⟩ := he
          cases hidx
          exact ⟨some T, ⟨rfl, theorem_gd_index_query_correct T P⟩, rfl⟩

/-- Per-operation charge matching Theorem 4 (`thm:index`): `3 N` for preprocessing and `11 n m`
for each query (`main.tex:304`). -/
def gdIndexCharge {α : Type} : (gdIndexSpec α).State → (gdIndexSpec α).Op → ℕ
  | none, .inl T => 3 * T.size
  | some T, .inr P => 11 * T.length * P.length
  | _, _ => 0

/-- **Theorem 4 (`thm:index`, `Cslib.DataStructure.Bound`, `main.tex:303-310`)**: `gdIndexImpl`
satisfies the certified additive resource bound `3 N` for preprocessing and `11 n m` per query. -/
theorem theorem_gd_index_bound (α : Type) [DecidableEq α] :
    Bound (gdIndexImpl α) id (gdIndexCharge (α := α)) := by
  intro s c o a c' tr hr hv he
  cases s with
  | none =>
    cases c with
    | none =>
      cases o with
      | inl T =>
        obtain ⟨_, _, rfl⟩ := he
        simp only [id_eq, gdIndexCharge]
        exact (theorem_gd_index_preprocess_cost T).le
      | inr _ => exact False.elim hv
    | some _ => exact False.elim hr
  | some T =>
    cases c with
    | none => exact False.elim hr
    | some idx =>
      cases o with
      | inl _ => exact False.elim hv
      | inr P =>
        subst hr
        obtain ⟨idx', hidx, _, _, rfl⟩ := he
        cases hidx
        simp only [id_eq, gdIndexCharge]
        exact theorem_gd_index_query_cost T P

end StateTransitionPackaging

end Papers.arxiv_2607_08566
