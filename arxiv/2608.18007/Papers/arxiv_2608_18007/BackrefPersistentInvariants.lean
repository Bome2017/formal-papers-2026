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

public import Papers.arxiv_2608_18007.BackrefDefs
import Mathlib.Tactic.Linarith

/-!
# Persistent-Memory Backreference Invariants (`main.tex:871, 876-892`)

This module separates persistent-memory (`BackrefEvalPersist`, Perl/Python/Java style) from
iteration-reset (`BackrefEvalReset`, `main.tex:880`) semantics of backreference regular
expressions, and establishes the delimiter-run invariants of the distinct-group single-star
witness `overlapBackref` used in `BackrefPersistentDisproof` to show that Theorem `thm:REGEX`
fails under persistent-memory semantics.

## Main definitions

* `Papers.arxiv_2608_18007.persistUnrollCounterexample`
* `Papers.arxiv_2608_18007.OverlapSym`
* `Papers.arxiv_2608_18007.overlapBody`
* `Papers.arxiv_2608_18007.overlapBackref`
* `Papers.arxiv_2608_18007.overlapWord`
* `Papers.arxiv_2608_18007.overlapDelimCount`
* `Papers.arxiv_2608_18007.overlapDelimRuns`

## Main results

* `Papers.arxiv_2608_18007.persistUnrollCounterexample_distinctGroups`
* `Papers.arxiv_2608_18007.persistUnrollCounterexample_sep`
* `Papers.arxiv_2608_18007.overlapBackref_distinctGroups`
* `Papers.arxiv_2608_18007.overlapWord_mem_langPersist`
* `Papers.arxiv_2608_18007.overlap_langPersist_invariants`
* `Papers.arxiv_2608_18007.overlapWord_runs_spec`
-/

public section

namespace Papers.arxiv_2608_18007

universe u

/-! ### Part 1: Separation of `langPersist` and `langReset` -/

/-- Simple distinct-group backreference regex `((⟨a⟩_1 | c) \1)^*` separating persistent-memory
semantics from iteration-reset semantics (`main.tex:871, 880`). -/
@[expose] def persistUnrollCounterexample {α : Type u} (a c : α) : BackrefRegex α :=
  .star (.concat (.alt (.group 1 (.char a)) (.char c)) (.ref 1))

/-- `persistUnrollCounterexample a c` has distinct capturing group identifiers. -/
theorem persistUnrollCounterexample_distinctGroups {α : Type u} (a c : α) :
    (persistUnrollCounterexample a c).DistinctGroups := by
  simp [persistUnrollCounterexample, BackrefRegex.distinctGroups_iff]

/-- Under persistent-memory semantics, `((⟨a⟩_1 | c) \1)^*` accepts `[a, a, c, a]`, whereas
under iteration-reset semantics it rejects `[a, a, c, a]` whenever `a ≠ c`. -/
theorem persistUnrollCounterexample_sep {α : Type u} {a c : α} (hac : a ≠ c) :
    [a, a, c, a] ∈ (persistUnrollCounterexample a c).langPersist ∧
    [a, a, c, a] ∉ (persistUnrollCounterexample a c).langReset ∧
    (persistUnrollCounterexample a c).langPersist ≠
      (persistUnrollCounterexample a c).langReset := by
  have hpers : [a, a, c, a] ∈ (persistUnrollCounterexample a c).langPersist := by
    rw [BackrefRegex.mem_langPersist_iff]
    set env₁ : ℕ → Option (List α) := Function.update (fun _ => none) 1 (some [a])
    have h1 : BackrefEvalPersist (.concat (.alt (.group 1 (.char a)) (.char c)) (.ref 1))
        (fun _ => none) [a, a] env₁ :=
      .concat (.alt_left (.group (.char a _))) (.ref (by simp))
    have h2 : BackrefEvalPersist (.concat (.alt (.group 1 (.char a)) (.char c)) (.ref 1))
        env₁ [c, a] env₁ :=
      .concat (.alt_right (.char c _)) (.ref (by simp [env₁]))
    refine ⟨env₁, ?_⟩
    simpa [persistUnrollCounterexample] using
      BackrefEvalPersist.star_cons h1 (.star_cons h2 .star_zero)
  have hnot : [a, a, c, a] ∉ (persistUnrollCounterexample a c).langReset := by
    rw [BackrefRegex.mem_langReset_iff]
    rintro ⟨mf, hev⟩
    have hbody : ∀ m u m',
        BackrefEvalReset (.concat (.alt (.group 1 (.char a)) (.char c)) (.ref 1))
          (resetEnv [1] m) u m' → u = [a, a] := by
      intro m u m' hb
      cases hb with
      | concat hleft href =>
        cases hleft with
        | alt_left hg =>
          cases hg with
          | group hch =>
            cases hch
            cases href with
            | ref hk =>
              simp only [Function.update_self, Option.some.injEq] at hk
              subst hk; rfl
        | alt_right hch =>
          cases hch
          cases href with
          | ref hk => simp at hk
    have hall : ∀ (w : List α), BackrefEvalReset (persistUnrollCounterexample a c)
        (fun _ => none) w mf → ∀ x ∈ w, x = a := by
      intro w hw
      dsimp only [persistUnrollCounterexample] at hw
      cases hw with
      | star_zero => intro x hx; cases hx
      | star_succ hws hlast =>
        rename_i n us ms w_last
        have hlast_eq : w_last = [a, a] := hbody _ _ _ hlast
        intro x hx
        rcases List.mem_append.mp hx with hpre | hpost
        · rw [List.mem_flatten] at hpre
          rcases hpre with ⟨u, hu_mem, hxu⟩
          rw [List.mem_ofFn] at hu_mem
          rcases hu_mem with ⟨i, rfl⟩
          have hui : us i = [a, a] := hbody _ _ _ (hws i)
          rw [hui] at hxu
          simpa using hxu
        · rw [hlast_eq] at hpost
          simpa using hpost
    exact hac (hall [a, a, c, a] hev c (by simp)).symm
  refine ⟨hpers, hnot, fun heq => hnot (heq ▸ hpers)⟩

/-! ### Part 2: Ten-Symbol Witness Regex and Delimiter-Run Combinatorics -/

/-- Ten-symbol alphabet for the persistent-memory counterexample to Theorem `thm:REGEX`. -/
inductive OverlapSym : Type
  /-- Repeatable payload symbol `a`. -/
  | symA
  /-- First delimiter after `x`/`p`. -/
  | symB
  /-- Delimiter closing capturing group `1`. -/
  | symC
  /-- Delimiter opening capturing group `2`. -/
  | symD
  /-- Delimiter closing capturing group `2` and preceding `\1`. -/
  | symE
  /-- End-of-iteration delimiter. -/
  | symF
  /-- Initial-iteration alternative to `x \2`. -/
  | symP
  /-- Initial-iteration alternative to `y \2`. -/
  | symQ
  /-- Repeating-iteration prefix for first `\2`. -/
  | symX
  /-- Repeating-iteration prefix for second `\2`. -/
  | symY
deriving DecidableEq, Repr

/-- Loop body `(x \2 | p) b ⟨a^*⟩_1 c (y \2 | q) d ⟨a^*⟩_2 e \1 f`. -/
@[expose] def overlapBody : BackrefRegex OverlapSym :=
  .concat (.alt (.concat (.char .symX) (.ref 2)) (.char .symP))
    (.concat (.char .symB)
      (.concat (.group 1 (.star (.char .symA)))
        (.concat (.char .symC)
          (.concat (.alt (.concat (.char .symY) (.ref 2)) (.char .symQ))
            (.concat (.char .symD)
              (.concat (.group 2 (.star (.char .symA)))
                (.concat (.char .symE)
                  (.concat (.ref 1) (.char .symF)))))))))

/-- Distinct-group, single-star backreference regex whose persistent-memory language is not
recognizable by any full synchronized regular expression. -/
@[expose] def overlapBackref : BackrefRegex OverlapSym :=
  .star overlapBody

/-- `overlapBackref` has distinct capturing group identifiers (`1` and `2`). -/
theorem overlapBackref_distinctGroups : overlapBackref.DistinctGroups := by
  simp [overlapBackref, overlapBody, BackrefRegex.distinctGroups_iff]

/-- One iteration of `overlapWord`: iteration `0` uses `p, q`; iteration `k ≥ 1` uses `x, y`
and links `\2 = a^{2k}`, capturing group `1` as `a^{2k+1}` and group `2` as `a^{2k+2}`. -/
def overlapIterWord : ℕ → List OverlapSym
  | 0 => [.symP, .symB, .symA, .symC, .symQ, .symD, .symA, .symA, .symE, .symA, .symF]
  | k + 1 =>
      [.symX] ++ List.replicate (2 * (k + 1)) .symA ++ [.symB] ++
      List.replicate (2 * (k + 1) + 1) .symA ++ [.symC, .symY] ++
      List.replicate (2 * (k + 1)) .symA ++ [.symD] ++
      List.replicate (2 * (k + 1) + 2) .symA ++ [.symE] ++
      List.replicate (2 * (k + 1) + 1) .symA ++ [.symF]

/-- Witness word `overlapWord K` consisting of `K + 1` chained iterations `0, 1, ..., K` of
`overlapBackref` under persistent-memory semantics. -/
def overlapWord (K : ℕ) : List OverlapSym :=
  ((List.range (K + 1)).map overlapIterWord).flatten

private theorem evalPersist_star_a (m : ℕ → Option (List OverlapSym)) (n : ℕ) :
    BackrefEvalPersist (.star (.char .symA)) m (List.replicate n .symA) m := by
  induction n with
  | zero => exact .star_zero
  | succ k ih => simpa [List.replicate_succ] using BackrefEvalPersist.star_cons (.char .symA m) ih

private theorem evalPersist_star_a_elim {m₁ m₂ : ℕ → Option (List OverlapSym)}
    {w : List OverlapSym} (h : BackrefEvalPersist (.star (.char .symA)) m₁ w m₂) :
    m₂ = m₁ ∧ ∃ n : ℕ, w = List.replicate n .symA := by
  generalize he_eq : BackrefRegex.star (.char OverlapSym.symA) = e at h
  induction h with
  | epsilon | char | concat | alt_left | alt_right | group | ref => cases he_eq
  | star_zero => exact ⟨rfl, 0, rfl⟩
  | star_cons h₁ _ _ ih₂ =>
    cases he_eq
    cases h₁
    obtain ⟨rfl, n, rfl⟩ := ih₂ rfl
    exact ⟨rfl, n + 1, by simp [List.replicate_succ]⟩

/-- Non-vacuity witness: `overlapWord K ∈ overlapBackref.langPersist` for every `K : ℕ`. -/
theorem overlapWord_mem_langPersist (K : ℕ) : overlapWord K ∈ overlapBackref.langPersist := by
  rw [BackrefRegex.mem_langPersist_iff]
  have hstep : ∀ (k : ℕ) (m : ℕ → Option (List OverlapSym)),
      (k ≠ 0 → m 2 = some (List.replicate (2 * k) .symA)) →
      ∃ m', m' 2 = some (List.replicate (2 * (k + 1)) .symA) ∧
        BackrefEvalPersist overlapBody m (overlapIterWord k) m' := by
    intro k m hm
    cases k with
    | zero =>
      set m₁ := Function.update m 1 (some [.symA])
      set m₂ := Function.update m₁ 2 (some [.symA, .symA])
      refine ⟨m₂, by simp [m₂], ?_⟩
      have h1 : BackrefEvalPersist (.group 1 (.star (.char .symA))) m [.symA] m₁ :=
        .group (evalPersist_star_a m 1)
      have h2 : BackrefEvalPersist (.group 2 (.star (.char .symA))) m₁ [.symA, .symA] m₂ :=
        .group (evalPersist_star_a m₁ 2)
      have href1 : BackrefEvalPersist (.ref 1) m₂ [.symA] m₂ :=
        .ref (by simp [m₂, m₁])
      exact .concat (.alt_right (.char .symP m))
        (.concat (.char .symB m)
          (.concat h1
            (.concat (.char .symC m₁)
              (.concat (.alt_right (.char .symQ m₁))
                (.concat (.char .symD m₁)
                  (.concat h2
                    (.concat (.char .symE m₂)
                      (.concat href1 (.char .symF m₂)))))))))
    | succ k' =>
      have hm2 : m 2 = some (List.replicate (2 * (k' + 1)) .symA) := hm (Nat.succ_ne_zero _)
      set m₁ := Function.update m 1 (some (List.replicate (2 * (k' + 1) + 1) .symA))
      set m₂ := Function.update m₁ 2 (some (List.replicate (2 * (k' + 1) + 2) .symA))
      refine ⟨m₂, by simp [m₂, show 2 * (k' + 1) + 2 = 2 * (k' + 1 + 1) by omega], ?_⟩
      have hx : BackrefEvalPersist (.alt (.concat (.char .symX) (.ref 2)) (.char .symP)) m
          ([.symX] ++ List.replicate (2 * (k' + 1)) .symA) m :=
        .alt_left (.concat (.char .symX m) (.ref hm2))
      have h1 : BackrefEvalPersist (.group 1 (.star (.char .symA))) m
          (List.replicate (2 * (k' + 1) + 1) .symA) m₁ :=
        .group (evalPersist_star_a m _)
      have hy : BackrefEvalPersist (.alt (.concat (.char .symY) (.ref 2)) (.char .symQ)) m₁
          ([.symY] ++ List.replicate (2 * (k' + 1)) .symA) m₁ :=
        .alt_left (.concat (.char .symY m₁) (.ref (by simp [m₁, hm2])))
      have h2 : BackrefEvalPersist (.group 2 (.star (.char .symA))) m₁
          (List.replicate (2 * (k' + 1) + 2) .symA) m₂ :=
        .group (evalPersist_star_a m₁ _)
      have href1 : BackrefEvalPersist (.ref 1) m₂ (List.replicate (2 * (k' + 1) + 1) .symA) m₂ :=
        .ref (by simp [m₂, m₁])
      simpa only [overlapBody, overlapIterWord, List.append_assoc, List.cons_append,
        List.nil_append] using
        BackrefEvalPersist.concat hx
          (.concat (.char .symB m)
            (.concat h1
              (.concat (.char .symC m₁)
                (.concat hy
                  (.concat (.char .symD m₁)
                    (.concat h2
                      (.concat (.char .symE m₂)
                        (.concat href1 (.char .symF m₂)))))))))
  have hchain : ∀ (start len : ℕ) (m : ℕ → Option (List OverlapSym)),
      (start ≠ 0 → m 2 = some (List.replicate (2 * start) .symA)) →
      ∃ m', BackrefEvalPersist overlapBackref m
        (((List.range len).map (fun j => overlapIterWord (start + j))).flatten) m' := by
    intro start len
    induction len generalizing start with
    | zero => intro m _; exact ⟨m, .star_zero⟩
    | succ len ih =>
      intro m hm
      obtain ⟨m₁, hm₁, h0⟩ := hstep start m hm
      obtain ⟨m₂, hrest⟩ := ih (start + 1) m₁ (fun _ => hm₁)
      refine ⟨m₂, ?_⟩
      have hmap : ((List.range (len + 1)).map (fun j => overlapIterWord (start + j))) =
          overlapIterWord start ::
            ((List.range len).map (fun j => overlapIterWord (start + 1 + j))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        congr 1; omega
      rw [hmap, List.flatten_cons]
      exact .star_cons h0 hrest
  obtain ⟨mf, hev⟩ := hchain 0 (K + 1) (fun _ => none) (fun h => (h rfl).elim)
  refine ⟨mf, ?_⟩
  simpa [overlapWord] using hev

/-! ### Delimiter-run representation and invariants of `overlapBackref.langPersist` -/

/-- Test whether a symbol of `OverlapSym` is a delimiter (not `symA`). -/
def isOverlapDelim : OverlapSym → Bool
  | .symA => false
  | _ => true

/-- Subsequence of delimiter symbols in a word over `OverlapSym`. -/
def overlapDelims (w : List OverlapSym) : List OverlapSym :=
  w.filter isOverlapDelim

/-- Number of delimiter symbols in a word over `OverlapSym`. -/
def overlapDelimCount (w : List OverlapSym) : ℕ :=
  (overlapDelims w).length

/-- Cyclic phase (`0..6`) of each delimiter in `overlapBody` (`7` for `symA`). -/
def overlapSymPhase : OverlapSym → ℕ
  | .symP | .symX => 0
  | .symB => 1
  | .symC => 2
  | .symQ | .symY => 3
  | .symD => 4
  | .symE => 5
  | .symF => 6
  | .symA => 7

/-- Length of the leading run of `symA` symbols. -/
def countLeadingSymA : List OverlapSym → ℕ
  | .symA :: rest => countLeadingSymA rest + 1
  | _ => 0

/-- Sequence of pairs `(d, k)` listing every delimiter `d ≠ symA` together with the length `k`
of the immediately following run of `symA` symbols. -/
def overlapDelimRuns : List OverlapSym → List (OverlapSym × ℕ)
  | [] => []
  | .symA :: rest => overlapDelimRuns rest
  | d :: rest => (d, countLeadingSymA rest) :: overlapDelimRuns rest

/-- Length of `overlapDelims w` equals `overlapDelimCount w`. -/
theorem overlapDelims_length (w : List OverlapSym) :
    (overlapDelims w).length = overlapDelimCount w := by rfl

/-- The empty word has zero delimiters. -/
theorem overlapDelimCount_nil : overlapDelimCount [] = 0 := by rfl

/-- A single-symbol word has at most one delimiter. -/
theorem overlapDelimCount_singleton_le (sym : OverlapSym) : overlapDelimCount [sym] ≤ 1 := by
  cases sym <;> decide

/-- First components of `overlapDelimRuns w` coincide with `overlapDelims w`. -/
theorem overlapDelimRuns_map_fst (w : List OverlapSym) :
    (overlapDelimRuns w).map Prod.fst = overlapDelims w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [overlapDelimRuns, overlapDelims, List.filter_cons, isOverlapDelim, ih]

/-- Length of `overlapDelimRuns w` equals `overlapDelimCount w`. -/
theorem overlapDelimRuns_length (w : List OverlapSym) :
    (overlapDelimRuns w).length = overlapDelimCount w := by
  rw [overlapDelimCount, ← overlapDelimRuns_map_fst, List.length_map]

/-- `overlapDelims` distributes over list append. -/
theorem overlapDelims_append (u v : List OverlapSym) :
    overlapDelims (u ++ v) = overlapDelims u ++ overlapDelims v := by
  simp [overlapDelims, List.filter_append]

/-- `overlapDelimCount` is additive over list append. -/
theorem overlapDelimCount_append (u v : List OverlapSym) :
    overlapDelimCount (u ++ v) = overlapDelimCount u + overlapDelimCount v := by
  simp [overlapDelimCount, overlapDelims_append]

/-- `overlapDelimCount` of a flattened list equals the sum of element counts. -/
theorem overlapDelimCount_flatten (ws : List (List OverlapSym)) :
    overlapDelimCount ws.flatten = (ws.map overlapDelimCount).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [overlapDelimCount_append, ih]

private theorem overlapDelimCount_cons_symA (rest : List OverlapSym) :
    overlapDelimCount (.symA :: rest) = overlapDelimCount rest := by
  simp [overlapDelimCount, overlapDelims, isOverlapDelim]

private theorem overlapDelimCount_cons_ne {s : OverlapSym} (hs : s ≠ .symA)
    (rest : List OverlapSym) :
    overlapDelimCount (s :: rest) = overlapDelimCount rest + 1 := by
  cases s
  · exact (hs rfl).elim
  all_goals simp [overlapDelimCount, overlapDelims, List.filter_cons, isOverlapDelim]

/-- A word with zero delimiters consists exclusively of `symA`. -/
theorem eq_replicate_symA_of_delimCount_zero {w : List OverlapSym}
    (h : overlapDelimCount w = 0) : w = List.replicate w.length .symA := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s
    · rw [overlapDelimCount_cons_symA] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]
    all_goals
      rw [overlapDelimCount_cons_ne (by decide)] at h
      omega

private theorem countLeadingSymA_append_of_delimCount_pos {u v : List OverlapSym}
    (hu : 0 < overlapDelimCount u) : countLeadingSymA (u ++ v) = countLeadingSymA u := by
  induction u with
  | nil => simp [overlapDelimCount, overlapDelims] at hu
  | cons s rest ih =>
    cases s
    · rw [overlapDelimCount_cons_symA] at hu
      simp [countLeadingSymA, ih hu]
    all_goals rfl

private theorem overlapDelimRuns_append_of_leadingZero {u v : List OverlapSym}
    (hv : countLeadingSymA v = 0) :
    overlapDelimRuns (u ++ v) = overlapDelimRuns u ++ overlapDelimRuns v := by
  induction u with
  | nil => simp [overlapDelimRuns]
  | cons s rest ih =>
    cases s
    · simp [overlapDelimRuns, ih]
    all_goals
      simp only [List.cons_append, overlapDelimRuns, List.cons.injEq, Prod.mk.injEq, true_and]
      refine ⟨?_, ih⟩
      by_cases hpos : 0 < overlapDelimCount rest
      · exact countLeadingSymA_append_of_delimCount_pos hpos
      · have h0 : overlapDelimCount rest = 0 := by omega
        have hrep := eq_replicate_symA_of_delimCount_zero h0
        rw [hrep]
        clear h0 hrep hpos ih
        induction rest.length with
        | zero => simpa [countLeadingSymA] using hv
        | succ k ihk => simp [List.replicate_succ, countLeadingSymA, ihk]

private theorem overlapDelimRuns_append_left (u v : List OverlapSym) {i : ℕ}
    (hi : i + 1 < overlapDelimCount u) :
    (overlapDelimRuns (u ++ v))[i]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_append]; omega) =
      (overlapDelimRuns u)[i]'(by rw [overlapDelimRuns_length]; omega) := by
  induction u generalizing i with
  | nil => simp [overlapDelimCount, overlapDelims] at hi
  | cons s rest ih =>
    cases s
    · rw [overlapDelimCount_cons_symA] at hi
      exact ih hi
    all_goals
      rw [overlapDelimCount_cons_ne (by decide)] at hi
      cases i with
      | zero =>
        simp only [List.cons_append, overlapDelimRuns, List.getElem_cons_zero, Prod.mk.injEq,
          true_and]
        exact countLeadingSymA_append_of_delimCount_pos (by omega)
      | succ j =>
        simp only [List.cons_append, overlapDelimRuns, List.getElem_cons_succ]
        exact ih (by omega)

private theorem overlapDelimRuns_append_right (u v : List OverlapSym) {i : ℕ}
    (hi : i < overlapDelimCount v) :
    (overlapDelimRuns (u ++ v))[overlapDelimCount u + i]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_append]; omega) =
      (overlapDelimRuns v)[i]'(by rw [overlapDelimRuns_length]; omega) := by
  induction u with
  | nil => simp [overlapDelimCount, overlapDelims]
  | cons s rest ih =>
    by_cases hs : s = .symA
    · subst hs
      simp only [overlapDelimCount_cons_symA, List.cons_append, overlapDelimRuns]
      exact ih
    · have hcnt := overlapDelimCount_cons_ne hs rest
      cases s
      · exact (hs rfl).elim
      all_goals
        simp only [List.cons_append, overlapDelimRuns, hcnt, Nat.add_right_comm,
          List.getElem_cons_succ]
        exact ih

/-- Any non-final delimiter run of a contiguous subword `mid` inside `pre ++ mid ++ suf` is
unchanged by surrounding context. -/
theorem overlapDelimRuns_subword (pre mid suf : List OverlapSym) {i : ℕ}
    (hi : i + 1 < overlapDelimCount mid) :
    (overlapDelimRuns (pre ++ mid ++ suf))[overlapDelimCount pre + i]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_append, overlapDelimCount_append]; omega) =
      (overlapDelimRuns mid)[i]'(by rw [overlapDelimRuns_length]; omega) := by
  have h1 := overlapDelimRuns_append_right pre (mid ++ suf) (i := i)
    (by rw [overlapDelimCount_append]; omega)
  have h2 := overlapDelimRuns_append_left mid suf hi
  simpa [List.append_assoc] using h1.trans h2

/-! ### Block characterization of `overlapBackref.langPersist` -/

private structure OverlapBlock where
  useX : Bool
  r : ℕ
  s : ℕ
  useY : Bool
  t : ℕ
  u : ℕ

private def OverlapBlock.render (B : OverlapBlock) : List OverlapSym :=
  (if B.useX then .symX :: List.replicate B.r .symA else [.symP]) ++
  [.symB] ++ List.replicate B.s .symA ++ [.symC] ++
  (if B.useY then .symY :: List.replicate B.t .symA else [.symQ]) ++
  [.symD] ++ List.replicate B.u .symA ++ [.symE] ++ List.replicate B.s .symA ++ [.symF]

private def OverlapBlock.runs (B : OverlapBlock) : List (OverlapSym × ℕ) :=
  [if B.useX then (.symX, B.r) else (.symP, 0),
   (.symB, B.s),
   (.symC, 0),
   if B.useY then (.symY, B.t) else (.symQ, 0),
   (.symD, B.u),
   (.symE, B.s),
   (.symF, 0)]

private theorem OverlapBlock.runs_length (B : OverlapBlock) : B.runs.length = 7 := rfl

private theorem blocks_runs_flatten_length (bs : List OverlapBlock) :
    ((bs.map OverlapBlock.runs).flatten).length = 7 * bs.length := by
  induction bs with
  | nil => rfl
  | cons B rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, OverlapBlock.runs_length,
      ih, List.length_cons]
    omega

private def ValidBlocks : Option ℕ → List OverlapBlock → Prop
  | _, [] => True
  | prev, B :: rest =>
      (B.useX = true → prev = some B.r) ∧
      (B.useY = true → prev = some B.t) ∧
      ValidBlocks (some B.u) rest

private theorem countLeadingSymA_replicate_cons {k : ℕ} {sym : OverlapSym} (hd : sym ≠ .symA)
    (rest : List OverlapSym) :
    countLeadingSymA (List.replicate k .symA ++ sym :: rest) = k := by
  induction k with
  | zero => cases sym <;> first | exact (hd rfl).elim | rfl
  | succ k ih => simp [List.replicate_succ, countLeadingSymA, ih]

private theorem overlapDelimRuns_replicate_symA_append (k : ℕ) (rest : List OverlapSym) :
    overlapDelimRuns (List.replicate k .symA ++ rest) = overlapDelimRuns rest := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, overlapDelimRuns, ih]

private theorem OverlapBlock.delimRuns_render (B : OverlapBlock) :
    overlapDelimRuns B.render = B.runs := by
  rcases B with ⟨useX, r, s, useY, t, u⟩
  cases useX <;> cases useY <;>
    simp [OverlapBlock.render, OverlapBlock.runs, overlapDelimRuns, countLeadingSymA,
      countLeadingSymA_replicate_cons, overlapDelimRuns_replicate_symA_append]

private theorem delimRuns_blocks_flatten (bs : List OverlapBlock) :
    overlapDelimRuns ((bs.map OverlapBlock.render).flatten) =
      (bs.map OverlapBlock.runs).flatten := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    have h0 : countLeadingSymA ((bs.map OverlapBlock.render).flatten) = 0 := by
      cases bs with
      | nil => rfl
      | cons B' bs' =>
        simp only [List.map_cons, List.flatten_cons]
        cases hB : B'.useX <;> simp [OverlapBlock.render, hB, countLeadingSymA]
    rw [overlapDelimRuns_append_of_leadingZero h0, B.delimRuns_render, ih]

private theorem overlapBody_evalPersist_elim {m₁ m₂ : ℕ → Option (List OverlapSym)}
    {w : List OverlapSym} (prev : Option ℕ)
    (hm2 : m₁ 2 = prev.map (fun n => List.replicate n .symA))
    (h : BackrefEvalPersist overlapBody m₁ w m₂) :
    ∃ B : OverlapBlock,
      w = B.render ∧
      (B.useX = true → prev = some B.r) ∧
      (B.useY = true → prev = some B.t) ∧
      m₂ 2 = some (List.replicate B.u .symA) := by
  dsimp only [overlapBody] at h
  cases h with
  | concat hxp h1 =>
    cases h1 with
    | concat hb h2 =>
      cases hb
      cases h2 with
      | concat hg1 h3 =>
        cases hg1 with
        | group hst1 =>
          obtain ⟨rfl, s, rfl⟩ := evalPersist_star_a_elim hst1
          cases h3 with
          | concat hc h4 =>
            cases hc
            cases h4 with
            | concat hyq h5 =>
              cases h5 with
              | concat hd h6 =>
                cases hd
                cases h6 with
                | concat hg2 h7 =>
                  cases hg2 with
                  | group hst2 =>
                    obtain ⟨rfl, u, rfl⟩ := evalPersist_star_a_elim hst2
                    cases h7 with
                    | concat he h8 =>
                      cases he
                      cases h8 with
                      | concat href1 hf =>
                        cases hf
                        cases href1 with
                        | ref hk1 =>
                          have hk1_eq : ∀ (m0 : ℕ → Option (List OverlapSym)),
                              Function.update (Function.update m0 1
                                (some (List.replicate s .symA)))
                                2 (some (List.replicate u .symA)) 1 =
                                some (List.replicate s .symA) := fun _ => by simp
                          have hxp_lem : ∀ {u_xp m_xp},
                              BackrefEvalPersist
                                (.alt (.concat (.char .symX) (.ref 2)) (.char .symP))
                                m₁ u_xp m_xp →
                              ∃ (useX : Bool) (r : ℕ),
                                u_xp = (if useX then OverlapSym.symX :: List.replicate r .symA
                                  else [OverlapSym.symP]) ∧
                                m_xp = m₁ ∧
                                (useX = true → prev = some r) := by
                            intro u_xp m_xp hxp0
                            cases hxp0 with
                            | alt_left hxr =>
                              cases hxr with
                              | concat hx hr2 =>
                                cases hx
                                cases hr2 with
                                | ref hr =>
                                  rw [hm2] at hr
                                  cases prev with
                                  | none => cases hr
                                  | some r =>
                                    simp only [Option.map_some, Option.some.injEq] at hr
                                    exact ⟨true, r, by simp [hr], rfl, fun _ => rfl⟩
                            | alt_right hp =>
                              cases hp
                              exact ⟨false, 0, rfl, rfl, fun h => by cases h⟩
                          rcases hxp_lem hxp with ⟨useX, r, hwx, hm1_eq, hux⟩
                          rw [hm1_eq] at hyq
                          have hyq_lem : ∀ {u_yq m_yq},
                              BackrefEvalPersist
                                (.alt (.concat (.char .symY) (.ref 2)) (.char .symQ))
                                (Function.update m₁ 1 (some (List.replicate s .symA))) u_yq m_yq →
                              ∃ (useY : Bool) (t : ℕ),
                                u_yq = (if useY then OverlapSym.symY :: List.replicate t .symA
                                  else [OverlapSym.symQ]) ∧
                                m_yq = Function.update m₁ 1 (some (List.replicate s .symA)) ∧
                                (useY = true → prev = some t) := by
                            intro u_yq m_yq hyq0
                            cases hyq0 with
                            | alt_left hyr =>
                              cases hyr with
                              | concat hy hr2 =>
                                cases hy
                                cases hr2 with
                                | ref hr =>
                                  simp only [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1),
                                    hm2] at hr
                                  cases prev with
                                  | none => cases hr
                                  | some t =>
                                    simp only [Option.map_some, Option.some.injEq] at hr
                                    exact ⟨true, t, by simp [hr], rfl, fun _ => rfl⟩
                            | alt_right hq =>
                              cases hq
                              exact ⟨false, 0, rfl, rfl, fun h => by cases h⟩
                          rcases hyq_lem hyq with ⟨useY, t, hwy, hm2_eq, huy⟩
                          rw [hm2_eq] at hk1 ⊢
                          rw [hk1_eq] at hk1
                          simp only [Option.some.injEq] at hk1
                          subst hk1
                          refine ⟨⟨useX, r, s, useY, t, u⟩, ?_, hux, huy, by simp⟩
                          rw [hwx, hwy]
                          simp [OverlapBlock.render, List.append_assoc]

private theorem mem_langPersist_overlapBackref_blocks {w : List OverlapSym}
    (hw : w ∈ overlapBackref.langPersist) :
    ∃ bs : List OverlapBlock, ValidBlocks none bs ∧
      w = (bs.map OverlapBlock.render).flatten := by
  rw [BackrefRegex.mem_langPersist_iff] at hw
  rcases hw with ⟨mf, hev⟩
  have hgen : ∀ (m₁ m₂ : ℕ → Option (List OverlapSym)) (v : List OverlapSym),
      BackrefEvalPersist overlapBackref m₁ v m₂ →
      ∀ prev : Option ℕ, m₁ 2 = prev.map (fun n => List.replicate n .symA) →
      ∃ bs : List OverlapBlock, ValidBlocks prev bs ∧
        v = (bs.map OverlapBlock.render).flatten := by
    intro m₁ m₂ v hv
    generalize hs_eq : overlapBackref = s at hv
    induction hv with
    | epsilon | char | concat | alt_left | alt_right | group | ref => cases hs_eq
    | star_zero => intro prev _; exact ⟨[], trivial, rfl⟩
    | star_cons h₁ _ _ ih₂ =>
      cases hs_eq
      intro prev hprev
      obtain ⟨B, rfl, hux, huy, hm₂⟩ := overlapBody_evalPersist_elim prev hprev h₁
      obtain ⟨bs, hbs, rfl⟩ := ih₂ rfl (some B.u) hm₂
      exact ⟨B :: bs, ⟨hux, huy, hbs⟩, rfl⟩
  exact hgen (fun _ => none) mf w hev none rfl

private theorem blocks_flatten_getElem (bs : List OverlapBlock) (i : ℕ)
    (hi : i < 7 * bs.length) :
    ((bs.map OverlapBlock.runs).flatten)[i]'(by rw [blocks_runs_flatten_length]; exact hi) =
      (bs[i / 7]'(by omega)).runs[i % 7]'(by rw [OverlapBlock.runs_length]; omega) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons B rest ih =>
    simp only [List.map_cons, List.flatten_cons]
    by_cases h7 : i < 7
    · have hdiv : i / 7 = 0 := Nat.div_eq_of_lt h7
      have hmod : i % 7 = i := Nat.mod_eq_of_lt h7
      rw [List.getElem_append_left (by rw [OverlapBlock.runs_length]; exact h7)]
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by rw [OverlapBlock.runs_length]; omega)]
      simp only [OverlapBlock.runs_length]
      have hih := ih (i - 7) (by simp at hi; omega)
      have hdiv : i / 7 = (i - 7) / 7 + 1 := by omega
      have hmod : i % 7 = (i - 7) % 7 := by omega
      simpa [hdiv, hmod] using hih

private theorem validBlocks_link {prev : Option ℕ} {bs : List OverlapBlock}
    (hv : ValidBlocks prev bs) {q : ℕ} (hq : q + 1 < bs.length)
    (hy : bs[q + 1].useY = true) :
    bs[q + 1].t = bs[q].u := by
  induction bs generalizing prev q with
  | nil => simp at hq
  | cons B rest ih =>
    rcases hv with ⟨_, _, hrest⟩
    cases q with
    | zero =>
      cases rest with
      | nil => simp at hq
      | cons B' rest' =>
        rcases hrest with ⟨_, huy', _⟩
        have := huy' hy
        simpa using this.symm
    | succ q' =>
      exact ih hrest (by simp at hq; omega) hy

/-- Every word in `overlapBackref.langPersist` satisfies the 7-phase invariant and the two
delimiter-run linking equations (`b..c = e..f` within a block, and `d..e = y..d` across
adjacent blocks). -/
theorem overlap_langPersist_invariants {w : List OverlapSym}
    (hw : w ∈ overlapBackref.langPersist) :
    (∀ i (hi : i < overlapDelimCount w),
      overlapSymPhase ((overlapDelimRuns w)[i]'(by rw [overlapDelimRuns_length]; exact hi)).1 =
        i % 7) ∧
    (∀ q (hq : 7 * q + 5 < overlapDelimCount w),
      ((overlapDelimRuns w)[7 * q + 1]'(by rw [overlapDelimRuns_length]; omega)).2 =
      ((overlapDelimRuns w)[7 * q + 5]'(by rw [overlapDelimRuns_length]; omega)).2) ∧
    (∀ q (hq : 7 * (q + 1) + 3 < overlapDelimCount w),
      ((overlapDelimRuns w)[7 * (q + 1) + 3]'(by rw [overlapDelimRuns_length]; omega)).1 = .symY →
      ((overlapDelimRuns w)[7 * q + 4]'(by rw [overlapDelimRuns_length]; omega)).2 =
      ((overlapDelimRuns w)[7 * (q + 1) + 3]'(by rw [overlapDelimRuns_length]; omega)).2) := by
  obtain ⟨bs, hv, rfl⟩ := mem_langPersist_overlapBackref_blocks hw
  have hruns : overlapDelimRuns ((bs.map OverlapBlock.render).flatten) =
      (bs.map OverlapBlock.runs).flatten := delimRuns_blocks_flatten bs
  have hlen : overlapDelimCount ((bs.map OverlapBlock.render).flatten) = 7 * bs.length := by
    rw [← overlapDelimRuns_length, hruns, blocks_runs_flatten_length]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hget := blocks_flatten_getElem bs i (by omega)
    have h1 : (overlapDelimRuns ((bs.map OverlapBlock.render).flatten))[i]'(by
        rw [overlapDelimRuns_length]; exact hi) =
        (bs[i / 7]'(by omega)).runs[i % 7]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]; exact hget
    rw [h1]
    set B := bs[i / 7]'(by omega)
    rcases B with ⟨ux, r, s, uy, t, u⟩
    have hcases : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨
        i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> simp only [h]
    · cases ux <;> rfl
    · rfl
    · rfl
    · cases uy <;> rfl
    · rfl
    · rfl
    · rfl
  · intro q hq
    have hq_lt : q < bs.length := by omega
    have h1 := blocks_flatten_getElem bs (7 * q + 1) (by omega)
    have h5 := blocks_flatten_getElem bs (7 * q + 5) (by omega)
    have heq1 : (overlapDelimRuns ((bs.map OverlapBlock.render).flatten))[7 * q + 1]'(by
        rw [overlapDelimRuns_length]; omega) =
        (bs[q]'hq_lt).runs[1]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 1) / 7 = q by omega, show (7 * q + 1) % 7 = 1 by omega] using h1
    have heq5 : (overlapDelimRuns ((bs.map OverlapBlock.render).flatten))[7 * q + 5]'(by
        rw [overlapDelimRuns_length]; omega) =
        (bs[q]'hq_lt).runs[5]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 5) / 7 = q by omega, show (7 * q + 5) % 7 = 5 by omega] using h5
    rw [heq1, heq5]; rfl
  · intro q hq hy
    have hq_lt : q + 1 < bs.length := by omega
    have h4 := blocks_flatten_getElem bs (7 * q + 4) (by omega)
    have h3 := blocks_flatten_getElem bs (7 * (q + 1) + 3) (by omega)
    have heq4 : (overlapDelimRuns ((bs.map OverlapBlock.render).flatten))[7 * q + 4]'(by
        rw [overlapDelimRuns_length]; omega) =
        (bs[q]'(by omega)).runs[4]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 4) / 7 = q by omega, show (7 * q + 4) % 7 = 4 by omega] using h4
    have heq3 : (overlapDelimRuns ((bs.map OverlapBlock.render).flatten))[7 * (q + 1) + 3]'(by
        rw [overlapDelimRuns_length]; omega) =
        (bs[q + 1]'hq_lt).runs[3]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * (q + 1) + 3) / 7 = q + 1 by omega,
        show (7 * (q + 1) + 3) % 7 = 3 by omega] using h3
    rw [heq3] at hy
    have huy : (bs[q + 1]'hq_lt).useY = true := by
      cases h : (bs[q + 1]'hq_lt).useY
      · simp [OverlapBlock.runs, h] at hy
      · rfl
    have hlink := validBlocks_link hv hq_lt huy
    rw [heq4, heq3]
    simp [OverlapBlock.runs, huy, hlink]

private theorem overlapWord_as_blocks (K : ℕ) :
    ∃ (bs : List OverlapBlock) (hlen : bs.length = K + 1),
      overlapWord K = (bs.map OverlapBlock.render).flatten ∧
      ∀ (q : ℕ) (hq : q < K + 1),
        (bs[q]'(by omega)).s = 2 * q + 1 ∧
        (bs[q]'(by omega)).u = 2 * q + 2 ∧
        (1 ≤ q → (bs[q]'(by omega)).useY = true ∧ (bs[q]'(by omega)).t = 2 * q) := by
  let mkB : ℕ → OverlapBlock
    | 0 => ⟨false, 0, 1, false, 0, 2⟩
    | k + 1 => ⟨true, 2 * (k + 1), 2 * (k + 1) + 1, true, 2 * (k + 1), 2 * (k + 1) + 2⟩
  refine ⟨(List.range (K + 1)).map mkB, by simp, ?_, ?_⟩
  · simp only [overlapWord, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    cases k with
    | zero => rfl
    | succ k' => simp [mkB, OverlapBlock.render, overlapIterWord, List.append_assoc]
  · intro q hq
    simp only [List.getElem_map, List.getElem_range]
    cases q with
    | zero => exact ⟨rfl, rfl, fun h => by omega⟩
    | succ k' => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Exact delimiter count of `overlapWord K`. -/
theorem overlapDelimCount_overlapWord (K : ℕ) :
    overlapDelimCount (overlapWord K) = 7 * (K + 1) := by
  obtain ⟨bs, hlen_bs, hword, _⟩ := overlapWord_as_blocks K
  rw [← overlapDelimRuns_length, hword, delimRuns_blocks_flatten, blocks_runs_flatten_length,
    hlen_bs]

/-- Exact values of the `b`, `e`, `d`, and `y` delimiter runs in `overlapWord K`. -/
theorem overlapWord_runs_spec (K : ℕ) :
    (∀ q (hq : 7 * q + 1 < 7 * (K + 1)),
      ((overlapDelimRuns (overlapWord K))[7 * q + 1]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq)).2 = 2 * q + 1) ∧
    (∀ q (hq : 7 * q + 5 < 7 * (K + 1)),
      ((overlapDelimRuns (overlapWord K))[7 * q + 5]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq)).2 = 2 * q + 1) ∧
    (∀ q (hq : 7 * q + 4 < 7 * (K + 1)),
      ((overlapDelimRuns (overlapWord K))[7 * q + 4]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq)).2 = 2 * q + 2) ∧
    (∀ q, 1 ≤ q → ∀ (hq : 7 * q + 3 < 7 * (K + 1)),
      ((overlapDelimRuns (overlapWord K))[7 * q + 3]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq)) =
        (.symY, 2 * q)) := by
  obtain ⟨bs, hlen_bs, hword, hbs⟩ := overlapWord_as_blocks K
  have hruns : overlapDelimRuns (overlapWord K) = (bs.map OverlapBlock.runs).flatten := by
    rw [hword, delimRuns_blocks_flatten]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    have h1 := blocks_flatten_getElem bs (7 * q + 1) (by omega)
    have heq : (overlapDelimRuns (overlapWord K))[7 * q + 1]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq) =
        (bs[q]'(by omega)).runs[1]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 1) / 7 = q by omega, show (7 * q + 1) % 7 = 1 by omega] using h1
    rw [heq]; exact (hbs q (by omega)).1
  · intro q hq
    have h5 := blocks_flatten_getElem bs (7 * q + 5) (by omega)
    have heq : (overlapDelimRuns (overlapWord K))[7 * q + 5]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq) =
        (bs[q]'(by omega)).runs[5]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 5) / 7 = q by omega, show (7 * q + 5) % 7 = 5 by omega] using h5
    rw [heq]; exact (hbs q (by omega)).1
  · intro q hq
    have h4 := blocks_flatten_getElem bs (7 * q + 4) (by omega)
    have heq : (overlapDelimRuns (overlapWord K))[7 * q + 4]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq) =
        (bs[q]'(by omega)).runs[4]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 4) / 7 = q by omega, show (7 * q + 4) % 7 = 4 by omega] using h4
    rw [heq]; exact (hbs q (by omega)).2.1
  · intro q hq1 hq
    have h3 := blocks_flatten_getElem bs (7 * q + 3) (by omega)
    have heq : (overlapDelimRuns (overlapWord K))[7 * q + 3]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_overlapWord]; exact hq) =
        (bs[q]'(by omega)).runs[3]'(by rw [OverlapBlock.runs_length]; omega) := by
      simp only [hruns]
      simpa [show (7 * q + 3) / 7 = q by omega, show (7 * q + 3) % 7 = 3 by omega] using h3
    obtain ⟨hy, ht⟩ := (hbs q (by omega)).2.2 hq1
    rw [heq]; simp [OverlapBlock.runs, hy, ht]

end Papers.arxiv_2608_18007

end
