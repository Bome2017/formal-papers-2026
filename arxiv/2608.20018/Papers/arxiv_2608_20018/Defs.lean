/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Greedy Shortest Common Superstring Problem

This module defines the fundamental string operations, spectra, cyclic spectra, common
superstrings, optimal superstring length, the nondeterministic greedy algorithm `GREEDY`, and the
worst-case approximation ratio `ρ_k` for `k`-SCS from Section 2 (`sec:preliminaries`) and
Section 3.1 of Chukhin, Kulikov, Mihajlin, and Smal, *The Greedy Superstring Algorithm Achieves
Ratio 2 for Strings of Length 6 Already* (`arXiv:2608.20018`).

## Main definitions

- `Papers.arxiv_2608_20018.overlap`, `Papers.arxiv_2608_20018.overlapMerge`:
  maximum overlap `ov(p, q)` and overlap merge `p ⊙ q`.
- `Papers.arxiv_2608_20018.substr`, `Papers.arxiv_2608_20018.spectrum`,
  `Papers.arxiv_2608_20018.csubstr`, `Papers.arxiv_2608_20018.cspectrum`:
  linear and cyclic length-`k` substrings and spectra `Spec_k(s)` and `CSpec_k(s)`.
- `Papers.arxiv_2608_20018.IsCommonSuperstring`, `Papers.arxiv_2608_20018.optLen`,
  `Papers.arxiv_2608_20018.totalLength`, `Papers.arxiv_2608_20018.IsSubstringFree`,
  `Papers.arxiv_2608_20018.IsKInstance`:
  SCS instances, optimal length `OPT(S)`, and total length `‖S‖`.
- `Papers.arxiv_2608_20018.GreedyStep`, `Papers.arxiv_2608_20018.GreedyReaches`,
  `Papers.arxiv_2608_20018.GreedyOutput`, `Papers.arxiv_2608_20018.approxRatio`:
  greedy execution steps, reachable pools, outputs `GREEDY(S)`, and approximation ratio `ρ_k`.

## Main results

- `Papers.arxiv_2608_20018.overlap_monge`:
  Monge inequality for string overlaps under maximality.
- `Papers.arxiv_2608_20018.ratio_le_approxRatio`:
  universe-polymorphic upper bound `|g| / OPT(S) ≤ ρ_k` for any finite alphabet `α`.
-/

public section

namespace Papers.arxiv_2608_20018

/-! ### Overlaps and overlap merges -/

section Overlap

variable {α : Type*}

/-- Predicate asserting that `p` and `q` share an overlap of length `l`, i.e., `l ≤ |p|`,
`l ≤ |q|`, and the length-`l` suffix of `p` equals the length-`l` prefix of `q`. -/
def HasOverlap (p q : List α) (l : ℕ) : Prop :=
  l ≤ p.length ∧ l ≤ q.length ∧ p.drop (p.length - l) = q.take l

/-- Decidability of `HasOverlap` when `α` has decidable equality. -/
instance instDecidableHasOverlap [DecidableEq α] (p q : List α) (l : ℕ) :
    Decidable (HasOverlap p q l) :=
  inferInstanceAs (Decidable (l ≤ p.length ∧ l ≤ q.length ∧ p.drop (p.length - l) = q.take l))

/-- Characterizing `HasOverlap p q l` by its defining conditions. -/
theorem hasOverlap_iff (p q : List α) (l : ℕ) :
    HasOverlap p q l ↔ l ≤ p.length ∧ l ≤ q.length ∧ p.drop (p.length - l) = q.take l :=
  Iff.rfl

/-- Zero is always a valid overlap length between any two strings. -/
theorem hasOverlap_zero (p q : List α) : HasOverlap p q 0 := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  simp

/-- Characterizing `HasOverlap p q l` by the existence of a common length-`l` suffix/prefix. -/
theorem hasOverlap_iff_exists (p q : List α) (l : ℕ) :
    HasOverlap p q l ↔ ∃ w : List α, w.length = l ∧ w <:+ p ∧ w <+: q := by
  constructor
  · rintro ⟨hp, hq, heq⟩
    refine ⟨q.take l, by simp [hq], ?_, List.take_prefix l q⟩
    rw [← heq]
    exact List.drop_suffix (p.length - l) p
  · rintro ⟨w, rfl, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have hlen_p : p.length = a.length + w.length := by rw [← ha, List.length_append]
    have hlen_q : q.length = w.length + b.length := by rw [← hb, List.length_append]
    refine ⟨by omega, by omega, ?_⟩
    have hsub : p.length - w.length = a.length := by omega
    rw [hsub, ← ha, ← hb, List.drop_left, List.take_left]

/-- The maximum overlap `ov(p, q)` between strings `p` and `q`: the largest `l ≥ 0` such that
the length-`l` suffix of `p` equals the length-`l` prefix of `q`. -/
noncomputable def overlap (p q : List α) : ℕ := by
  classical
  exact ((Finset.range (min p.length q.length + 1)).filter (HasOverlap p q)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hasOverlap_zero p q⟩⟩

/-- `overlap p q` is a valid overlap length between `p` and `q`. -/
theorem hasOverlap_overlap (p q : List α) : HasOverlap p q (overlap p q) := by
  classical
  unfold overlap
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

/-- `overlap p q` is at most the length of `p`. -/
theorem overlap_le_left (p q : List α) : overlap p q ≤ p.length :=
  (hasOverlap_overlap p q).1

/-- `overlap p q` is at most the length of `q`. -/
theorem overlap_le_right (p q : List α) : overlap p q ≤ q.length :=
  (hasOverlap_overlap p q).2.1

/-- The suffix of `p` of length `overlap p q` equals the prefix of `q` of length `overlap p q`. -/
theorem drop_sub_overlap_eq_take (p q : List α) :
    p.drop (p.length - overlap p q) = q.take (overlap p q) :=
  (hasOverlap_overlap p q).2.2

/-- Any valid overlap length `l` between `p` and `q` is at most `overlap p q`. -/
theorem le_overlap_of_hasOverlap {p q : List α} {l : ℕ} (h : HasOverlap p q l) :
    l ≤ overlap p q := by
  classical
  unfold overlap
  apply Finset.le_max'
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
  have := h.1
  have := h.2.1
  omega

/-- Equivalent characterization of `overlap p q = l`. -/
theorem overlap_eq_of_hasOverlap_of_forall {p q : List α} {l : ℕ}
    (hl : HasOverlap p q l) (hmax : ∀ l', HasOverlap p q l' → l' ≤ l) :
    overlap p q = l :=
  le_antisymm (hmax _ (hasOverlap_overlap p q)) (le_overlap_of_hasOverlap hl)

/-- `overlap p q = 0` iff no positive overlap exists. -/
theorem overlap_eq_zero_iff {p q : List α} :
    overlap p q = 0 ↔ ∀ l, 0 < l → ¬ HasOverlap p q l := by
  constructor
  · intro h0 l hl h
    have := le_overlap_of_hasOverlap h
    omega
  · intro h
    by_contra hne
    exact h (overlap p q) (Nat.pos_of_ne_zero hne) (hasOverlap_overlap p q)

/-- Injective map on alphabet preserves `HasOverlap`. -/
theorem hasOverlap_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    (p q : List α) (l : ℕ) :
    HasOverlap (p.map f) (q.map f) l ↔ HasOverlap p q l := by
  unfold HasOverlap
  simp only [List.length_map, ← List.map_drop, ← List.map_take]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ (List.map_injective_iff.mpr hf).eq_iff

/-- Injective map on alphabet preserves `overlap`. -/
theorem overlap_map {β : Type*} {f : α → β} (hf : Function.Injective f) (p q : List α) :
    overlap (p.map f) (q.map f) = overlap p q := by
  apply overlap_eq_of_hasOverlap_of_forall
  · exact (hasOverlap_map_iff hf p q _).mpr (hasOverlap_overlap p q)
  · intro l' hl'
    exact le_overlap_of_hasOverlap ((hasOverlap_map_iff hf p q l').mp hl')

/-- The overlap merge `p ⊙ q`, obtained by appending to `p` the suffix of `q` after their maximum
overlap. -/
noncomputable def overlapMerge (p q : List α) : List α :=
  p ++ q.drop (overlap p q)

/-- `overlapMerge p q` equals `p ++ q.drop (overlap p q)`. -/
theorem overlapMerge_eq_append_drop (p q : List α) :
    overlapMerge p q = p ++ q.drop (overlap p q) := by
  rfl

/-- The length of `p ⊙ q` is `|p| + |q| - ov(p, q)`. -/
theorem overlapMerge_length (p q : List α) :
    (overlapMerge p q).length = p.length + q.length - overlap p q := by
  unfold overlapMerge
  have h := overlap_le_right p q
  rw [List.length_append, List.length_drop]
  omega

/-- `p` is a prefix of `p ⊙ q`. -/
theorem isPrefix_overlapMerge (p q : List α) : p <+: overlapMerge p q :=
  ⟨q.drop (overlap p q), rfl⟩

/-- `p ⊙ q` equals `p.take (|p| - ov(p, q)) ++ q`. -/
theorem overlapMerge_eq_take_append (p q : List α) :
    overlapMerge p q = p.take (p.length - overlap p q) ++ q := by
  unfold overlapMerge
  calc p ++ q.drop (overlap p q)
      = (p.take (p.length - overlap p q) ++ p.drop (p.length - overlap p q)) ++
          q.drop (overlap p q) := by rw [List.take_append_drop]
    _ = p.take (p.length - overlap p q) ++
          (p.drop (p.length - overlap p q) ++ q.drop (overlap p q)) := by
            rw [List.append_assoc]
    _ = p.take (p.length - overlap p q) ++
          (q.take (overlap p q) ++ q.drop (overlap p q)) := by
            rw [drop_sub_overlap_eq_take]
    _ = p.take (p.length - overlap p q) ++ q := by rw [List.take_append_drop]

/-- `q` is a suffix of `p ⊙ q`. -/
theorem isSuffix_overlapMerge (p q : List α) : q <:+ overlapMerge p q := by
  rw [overlapMerge_eq_take_append]
  exact ⟨p.take (p.length - overlap p q), rfl⟩

/-- `p` is a substring of `p ⊙ q`. -/
theorem isInfix_left_overlapMerge (p q : List α) : p <:+: overlapMerge p q :=
  (isPrefix_overlapMerge p q).isInfix

/-- `q` is a substring of `p ⊙ q`. -/
theorem isInfix_right_overlapMerge (p q : List α) : q <:+: overlapMerge p q :=
  (isSuffix_overlapMerge p q).isInfix

/-- Injective map on alphabet commutes with `overlapMerge`. -/
theorem overlapMerge_map {β : Type*} {f : α → β} (hf : Function.Injective f) (p q : List α) :
    overlapMerge (p.map f) (q.map f) = (overlapMerge p q).map f := by
  unfold overlapMerge
  rw [overlap_map hf, List.map_append, List.map_drop]

/-- **Monge / Triangle Inequality for String Overlaps**: if `ov(a, c) ≤ ov(a, b)` and
`ov(d, b) ≤ ov(a, b)`, then `ov(a, c) + ov(d, b) ≤ ov(a, b) + ov(d, c)`. -/
theorem overlap_monge {a b c d : List α}
    (hac : overlap a c ≤ overlap a b) (hdb : overlap d b ≤ overlap a b) :
    overlap a c + overlap d b ≤ overlap a b + overlap d c := by
  set u := overlap a b
  set x := overlap a c
  set y := overlap d b
  by_cases hxy : x + y ≤ u
  · omega
  · push Not at hxy
    set z := x + y - u
    have hu_a : u ≤ a.length := overlap_le_left a b
    have hu_b : u ≤ b.length := overlap_le_right a b
    have hx_c : x ≤ c.length := overlap_le_right a c
    have hy_d : y ≤ d.length := overlap_le_left d b
    have hw : a.drop (a.length - u) = b.take u := drop_sub_overlap_eq_take a b
    have hz_ov : HasOverlap d c z := by
      refine ⟨by omega, by omega, ?_⟩
      have hd_eq : d.drop (d.length - z) = (b.take y).drop (u - x) := by
        have hdb_eq : d.drop (d.length - y) = b.take y := drop_sub_overlap_eq_take d b
        rw [← hdb_eq, List.drop_drop]
        congr 1
        omega
      have hc_eq : c.take z = (a.drop (a.length - x)).take z := by
        have hac_eq : a.drop (a.length - x) = c.take x := drop_sub_overlap_eq_take a c
        rw [hac_eq, List.take_take, Nat.min_eq_left (by omega)]
      have h1 : (b.take y).drop (u - x) = ((b.take u).drop (u - x)).take z := by
        rw [List.drop_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
        congr 1
        omega
      have h2 : a.drop (a.length - x) = (a.drop (a.length - u)).drop (u - x) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [hd_eq, h1, ← hw, ← h2, ← hc_eq]
    have := le_overlap_of_hasOverlap hz_ov
    omega

end Overlap

/-! ### Linear and cyclic substrings and spectra -/

section Spectra

variable {α : Type*}

/-- The length-`k` substring of `s` starting at index `i`: `substr_k(s, i) = s_i ⋯ s_{i+k-1}`. -/
def substr (k : ℕ) (s : List α) (i : ℕ) : List α :=
  (s.drop i).take k

/-- Formula for `substr k s i`. -/
theorem substr_eq_take_drop (k : ℕ) (s : List α) (i : ℕ) :
    substr k s i = (s.drop i).take k := by
  rfl

/-- Length of `substr k s i` when `i + k ≤ s.length`. -/
theorem substr_length {k i : ℕ} {s : List α} (h : i + k ≤ s.length) :
    (substr k s i).length = k := by
  unfold substr
  rw [List.length_take, List.length_drop]
  omega

/-- Every `substr k s i` is a substring (infix) of `s`. -/
theorem substr_isInfix (k : ℕ) (s : List α) (i : ℕ) : substr k s i <:+: s :=
  (List.take_prefix k (s.drop i)).isInfix.trans (List.drop_suffix i s).isInfix

/-- Characterizing a length-`k` infix of `s` as `substr k s i` for some `i ≤ s.length - k`. -/
theorem isInfix_iff_exists_substr {k : ℕ} {u s : List α} (hu : u.length = k) :
    u <:+: s ↔ ∃ i, i + k ≤ s.length ∧ substr k s i = u := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a.length, ?_, ?_⟩
    · have : s.length = a.length + u.length + b.length := by
        rw [← hab, List.length_append, List.length_append]
      omega
    · unfold substr
      rw [← hab, List.append_assoc, List.drop_left, ← hu, List.take_left]
  · rintro ⟨i, _, rfl⟩
    exact substr_isInfix k s i

/-- The `k`-spectrum `Spec_k(s)` of a string `s`: the set of all length-`k` substrings of `s`. -/
def spectrum [DecidableEq α] (k : ℕ) (s : List α) : Finset (List α) :=
  if k ≤ s.length then (Finset.range (s.length - k + 1)).image (substr k s) else ∅

/-- Membership characterization for `spectrum k s`. -/
theorem mem_spectrum_iff [DecidableEq α] {k : ℕ} {s u : List α} :
    u ∈ spectrum k s ↔ u.length = k ∧ u <:+: s := by
  unfold spectrum
  split_ifs with hk
  · simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨substr_length (by omega), substr_isInfix k s i⟩
    · rintro ⟨hu, hinf⟩
      obtain ⟨i, hi, heq⟩ := (isInfix_iff_exists_substr hu).mp hinf
      exact ⟨i, by omega, heq⟩
  · constructor
    · simp
    · rintro ⟨rfl, hinf⟩
      exact absurd hinf.length_le hk

/-- Cardinality of `spectrum k s` is at most `s.length - k + 1` when `k ≤ s.length`. -/
theorem card_spectrum_le [DecidableEq α] {k : ℕ} {s : List α} (hk : k ≤ s.length) :
    (spectrum k s).card ≤ s.length - k + 1 := by
  unfold spectrum
  simp only [hk, ↓reduceIte]
  exact Finset.card_image_le.trans (by simp)

/-- The length-`k` cyclic substring `csubstr_k(s, i)` of a nonempty string `s` starting at
position `i` (with indices modulo `|s|`). Returns `[]` if `s = []`. -/
def csubstr (k : ℕ) (s : List α) (i : ℕ) : List α :=
  if h : 0 < s.length then
    List.ofFn (fun j : Fin k ↦ s[(i + j.val) % s.length]'(Nat.mod_lt _ h))
  else
    []

/-- Length of `csubstr k s i` for nonempty `s`. -/
theorem csubstr_length {k i : ℕ} {s : List α} (hs : 0 < s.length) :
    (csubstr k s i).length = k := by
  simp [csubstr, hs]

/-- Indexing into `csubstr k s i` for nonempty `s`. -/
theorem csubstr_getElem {k i j : ℕ} {s : List α} (hs : 0 < s.length)
    (hj : j < (csubstr k s i).length) :
    (csubstr k s i)[j] = s[(i + j) % s.length]'(Nat.mod_lt _ hs) := by
  simp [csubstr, hs]

/-- The cyclic `k`-spectrum `CSpec_k(s)` of a string `s`: the set of all length-`k` cyclic
substrings `csubstr_k(s, i)` for `0 ≤ i < |s|`. -/
def cspectrum [DecidableEq α] (k : ℕ) (s : List α) : Finset (List α) :=
  (Finset.range s.length).image (csubstr k s)

/-- Membership characterization for `cspectrum k s`. -/
theorem mem_cspectrum_iff [DecidableEq α] {k : ℕ} {s u : List α} :
    u ∈ cspectrum k s ↔ ∃ i < s.length, csubstr k s i = u := by
  simp [cspectrum]

end Spectra

/-! ### Common superstrings, optimal length, and SCS instances -/

section SCS

variable {α : Type*}

/-- A string `w` is a common superstring of `S` if every `s ∈ S` is a substring of `w`. -/
def IsCommonSuperstring (S : Finset (List α)) (w : List α) : Prop :=
  ∀ s ∈ S, s <:+: w

/-- Unfolding lemma for `IsCommonSuperstring`. -/
theorem isCommonSuperstring_iff {S : Finset (List α)} {w : List α} :
    IsCommonSuperstring S w ↔ ∀ s ∈ S, s <:+: w :=
  Iff.rfl

/-- Every finite set of strings has a common superstring (by concatenating its elements). -/
theorem exists_isCommonSuperstring (S : Finset (List α)) :
    ∃ w : List α, IsCommonSuperstring S w := by
  classical
  refine ⟨S.toList.flatten, fun s hs ↦ ?_⟩
  have hmem : s ∈ S.toList := Finset.mem_toList.mpr hs
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨l₁.flatten, l₂.flatten, ?_⟩
  rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc]

/-- Total length `‖S‖ = ∑ s ∈ S, |s|` of a set of strings `S`. -/
def totalLength (S : Finset (List α)) : ℕ :=
  ∑ s ∈ S, s.length

/-- Formula for `totalLength S`. -/
theorem totalLength_eq_sum (S : Finset (List α)) :
    totalLength S = ∑ s ∈ S, s.length := by
  rfl

/-- Total length of a singleton `{s}` is `s.length`. -/
@[simp]
theorem totalLength_singleton (s : List α) : totalLength {s} = s.length := by
  simp [totalLength]

/-- Minimum length `OPT(S)` of a common superstring of `S`. -/
noncomputable def optLen (S : Finset (List α)) : ℕ :=
  sInf { n : ℕ | ∃ w : List α, IsCommonSuperstring S w ∧ w.length = n }

/-- Existence of a shortest common superstring achieving `optLen S`. -/
theorem exists_isCommonSuperstring_optLen (S : Finset (List α)) :
    ∃ w : List α, IsCommonSuperstring S w ∧ w.length = optLen S := by
  obtain ⟨w₀, hw₀⟩ := exists_isCommonSuperstring S
  exact Nat.sInf_mem
    (s := { n : ℕ | ∃ w : List α, IsCommonSuperstring S w ∧ w.length = n })
    ⟨w₀.length, w₀, hw₀, rfl⟩

/-- `optLen S` is at most the length of any common superstring of `S`. -/
theorem optLen_le_of_isCommonSuperstring {S : Finset (List α)} {w : List α}
    (hw : IsCommonSuperstring S w) : optLen S ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- Lower bound characterization of `optLen S`. -/
theorem le_optLen_iff {S : Finset (List α)} {m : ℕ} :
    m ≤ optLen S ↔ ∀ w : List α, IsCommonSuperstring S w → m ≤ w.length := by
  constructor
  · intro hm w hw
    exact hm.trans (optLen_le_of_isCommonSuperstring hw)
  · intro h
    obtain ⟨w, hw, hlen⟩ := exists_isCommonSuperstring_optLen S
    rw [← hlen]
    exact h w hw

/-- A set of strings `S` is substring-free if `x ⋢ y` for all distinct `x, y ∈ S`. -/
def IsSubstringFree (S : Finset (List α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <:+: y

/-- Characterization of `IsSubstringFree`. -/
theorem isSubstringFree_iff {S : Finset (List α)} :
    IsSubstringFree S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <:+: y :=
  Iff.rfl

/-- An instance of `k`-SCS: a finite nonempty set of strings each of length `k`. -/
def IsKInstance (k : ℕ) (S : Finset (List α)) : Prop :=
  S.Nonempty ∧ ∀ s ∈ S, s.length = k

/-- Characterization of `IsKInstance`. -/
theorem isKInstance_iff {k : ℕ} {S : Finset (List α)} :
    IsKInstance k S ↔ S.Nonempty ∧ ∀ s ∈ S, s.length = k :=
  Iff.rfl

/-- A `k`-SCS instance is nonempty. -/
theorem IsKInstance.nonempty {k : ℕ} {S : Finset (List α)} (hS : IsKInstance k S) : S.Nonempty :=
  hS.1

/-- Every string in a `k`-SCS instance has length `k`. -/
theorem IsKInstance.length_eq {k : ℕ} {S : Finset (List α)} (hS : IsKInstance k S)
    {s : List α} (hs : s ∈ S) : s.length = k :=
  hS.2 s hs

/-- Every `k`-SCS instance is substring-free. -/
theorem IsKInstance.isSubstringFree {k : ℕ} {S : Finset (List α)} (hS : IsKInstance k S) :
    IsSubstringFree S := by
  intro x hx y hy hxy hinf
  have hlen : x.length = y.length := (hS.2 x hx).trans (hS.2 y hy).symm
  obtain ⟨a, b, hab⟩ := hinf
  have hsum : a.length + x.length + b.length = y.length := by
    rw [← hab, List.length_append, List.length_append]
  have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact hxy (by simpa [ha, hb] using hab)

/-- Total length of a `k`-SCS instance is `k * |S|`. -/
theorem IsKInstance.totalLength_eq {k : ℕ} {S : Finset (List α)} (hS : IsKInstance k S) :
    totalLength S = k * S.card := by
  unfold totalLength
  rw [Finset.sum_const_nat (fun s hs ↦ hS.2 s hs), Nat.mul_comm]

/-- Any common superstring of a `k`-SCS instance has length at least `|S| + k - 1` (for `k ≥ 1`). -/
theorem IsKInstance.card_add_sub_one_le_length {k : ℕ} {S : Finset (List α)}
    (hk : 1 ≤ k) (hS : IsKInstance k S) {w : List α} (hw : IsCommonSuperstring S w) :
    S.card + k - 1 ≤ w.length := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS.1
  have hkw : k ≤ w.length := by
    rw [← hS.2 s₀ hs₀]
    exact (hw s₀ hs₀).length_le
  have hsub : S ⊆ spectrum k w := by
    intro s hs
    exact mem_spectrum_iff.mpr ⟨hS.2 s hs, hw s hs⟩
  have hcard : S.card ≤ w.length - k + 1 :=
    (Finset.card_le_card hsub).trans (card_spectrum_le hkw)
  omega

/-- For any `k`-SCS instance (`k ≥ 1`), `OPT(S) ≥ |S| + k - 1`. -/
theorem IsKInstance.card_add_sub_one_le_optLen {k : ℕ} {S : Finset (List α)}
    (hk : 1 ≤ k) (hS : IsKInstance k S) :
    S.card + k - 1 ≤ optLen S :=
  le_optLen_iff.mpr fun _ hw ↦ hS.card_add_sub_one_le_length hk hw

/-- For any `k`-SCS instance (`k ≥ 1`), `OPT(S) > 0`. -/
theorem IsKInstance.optLen_pos {k : ℕ} {S : Finset (List α)}
    (hk : 1 ≤ k) (hS : IsKInstance k S) : 0 < optLen S := by
  have h1 := hS.card_add_sub_one_le_optLen hk
  have h2 : 0 < S.card := Finset.card_pos.mpr hS.1
  omega

/-- For any `S`, `optLen S ≤ totalLength S`. -/
theorem optLen_le_totalLength (S : Finset (List α)) : optLen S ≤ totalLength S := by
  classical
  have hsub : IsCommonSuperstring S S.toList.flatten := by
    intro s hs
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (Finset.mem_toList.mpr hs)
    refine ⟨l₁.flatten, l₂.flatten, ?_⟩
    rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc]
  have hlen : S.toList.flatten.length = totalLength S := by
    unfold totalLength
    rw [List.length_flatten]
    simp
  rw [← hlen]
  exact optLen_le_of_isCommonSuperstring hsub

/-- `optLen` is preserved under any alphabet bijection. -/
theorem optLen_map_equiv {β : Type*} [DecidableEq β]
    (e : α ≃ β) (S : Finset (List α)) :
    optLen (S.image (List.map e)) = optLen S := by
  apply le_antisymm
  · obtain ⟨w, hw, hlen⟩ := exists_isCommonSuperstring_optLen S
    have hmap : IsCommonSuperstring (S.image (List.map e)) (w.map e) := by
      intro s' hs'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
      exact (hw s hs).map e
    calc optLen (S.image (List.map e))
        ≤ (w.map e).length := optLen_le_of_isCommonSuperstring hmap
      _ = w.length := List.length_map e
      _ = optLen S := hlen
  · obtain ⟨w, hw, hlen⟩ := exists_isCommonSuperstring_optLen (S.image (List.map e))
    have hmap : IsCommonSuperstring S (w.map e.symm) := by
      intro s hs
      have h1 : s.map e <:+: w := hw (s.map e) (Finset.mem_image_of_mem _ hs)
      have h2 := h1.map e.symm
      simpa [List.map_map] using h2
    calc optLen S
        ≤ (w.map e.symm).length := optLen_le_of_isCommonSuperstring hmap
      _ = w.length := List.length_map e.symm
      _ = optLen (S.image (List.map e)) := hlen

end SCS

/-! ### The greedy algorithm `GREEDY` and approximation ratio `ρ_k` -/

section Greedy

variable {α : Type*}

/-- One step of `GREEDY`: choose distinct `p, q ∈ T` maximizing `overlap p q` over all distinct
ordered pairs in `T`, and replace them by `overlapMerge p q`. -/
def GreedyStep (T T' : Finset (List α)) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
    (∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ overlap p q) ∧
    ∀ x, x ∈ T' ↔ x = overlapMerge p q ∨ (x ∈ T ∧ x ≠ p ∧ x ≠ q)

/-- Characterization of `GreedyStep`. -/
theorem greedyStep_iff {T T' : Finset (List α)} :
    GreedyStep T T' ↔
      ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
        (∀ p' ∈ T, ∀ q' ∈ T, p' ≠ q' → overlap p' q' ≤ overlap p q) ∧
        ∀ x, x ∈ T' ↔ x = overlapMerge p q ∨ (x ∈ T ∧ x ≠ p ∧ x ≠ q) :=
  Iff.rfl

/-- Reachability by zero or more steps of `GREEDY`. -/
def GreedyReaches (S T : Finset (List α)) : Prop :=
  Relation.ReflTransGen GreedyStep S T

/-- Characterization of `GreedyReaches`. -/
theorem greedyReaches_iff {S T : Finset (List α)} :
    GreedyReaches S T ↔ Relation.ReflTransGen GreedyStep S T :=
  Iff.rfl

/-- Reflexivity of `GreedyReaches`. -/
theorem GreedyReaches.refl (S : Finset (List α)) : GreedyReaches S S :=
  Relation.ReflTransGen.refl

/-- Single step implies `GreedyReaches`. -/
theorem GreedyStep.reaches {S T : Finset (List α)} (h : GreedyStep S T) : GreedyReaches S T :=
  Relation.ReflTransGen.single h

/-- Transitivity of `GreedyReaches`. -/
theorem GreedyReaches.trans {S T U : Finset (List α)}
    (h1 : GreedyReaches S T) (h2 : GreedyReaches T U) : GreedyReaches S U :=
  Relation.ReflTransGen.trans h1 h2

/-- `g ∈ GREEDY(S)`: `g` is obtainable by repeatedly applying `GreedyStep` starting from `S`
until a single string `{g}` remains. -/
def GreedyOutput (S : Finset (List α)) (g : List α) : Prop :=
  GreedyReaches S {g}

/-- Characterization of `GreedyOutput`. -/
theorem greedyOutput_iff {S : Finset (List α)} {g : List α} :
    GreedyOutput S g ↔ GreedyReaches S {g} :=
  Iff.rfl

/-- `GreedyOutput` of a singleton `{g}` is `g`. -/
theorem greedyOutput_singleton (g : List α) : GreedyOutput {g} g :=
  Relation.ReflTransGen.refl

/-- Any element `x` present after a greedy step has `totalLength` decreased by `overlap p q`,
when `overlapMerge p q` is not already in `T \ {p, q}`. -/
theorem GreedyStep.totalLength_eq [DecidableEq α] {T T' : Finset (List α)}
    {p q : List α} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hfresh : overlapMerge p q ∉ (T.erase p).erase q)
    (hT' : T' = insert (overlapMerge p q) ((T.erase p).erase q)) :
    totalLength T' = totalLength T - overlap p q := by
  unfold totalLength
  rw [hT', Finset.sum_insert hfresh]
  have hq' : q ∈ T.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hsum1 : ∑ s ∈ T, s.length = p.length + ∑ s ∈ T.erase p, s.length :=
    (Finset.add_sum_erase T List.length hp).symm
  have hsum2 : ∑ s ∈ T.erase p, s.length = q.length + ∑ s ∈ (T.erase p).erase q, s.length :=
    (Finset.add_sum_erase (T.erase p) List.length hq').symm
  have hov := overlap_le_right p q
  rw [overlapMerge_length, hsum1, hsum2]
  omega

/-- Every `GreedyStep` preserves the `IsCommonSuperstring` relation in the sense that any common
superstring of `T'` is a common superstring of `T`. -/
theorem GreedyStep.isCommonSuperstring {T T' : Finset (List α)} (hstep : GreedyStep T T')
    {w : List α} (hw : IsCommonSuperstring T' w) : IsCommonSuperstring T w := by
  obtain ⟨p, hp, q, hq, _, _, hmem⟩ := hstep
  have hm : overlapMerge p q ∈ T' := (hmem _).mpr (Or.inl rfl)
  have hmw : overlapMerge p q <:+: w := hw _ hm
  intro s hs
  by_cases hsp : s = p
  · subst hsp
    exact (isInfix_left_overlapMerge s q).trans hmw
  · by_cases hsq : s = q
    · subst hsq
      exact (isInfix_right_overlapMerge p s).trans hmw
    · exact hw s ((hmem s).mpr (Or.inr ⟨hs, hsp, hsq⟩))

/-- Every `GreedyOutput S g` is a common superstring of `S`. -/
theorem GreedyOutput.isCommonSuperstring {S : Finset (List α)} {g : List α}
    (hg : GreedyOutput S g) : IsCommonSuperstring S g := by
  have hgen : ∀ {T}, GreedyReaches S T → IsCommonSuperstring T g → IsCommonSuperstring S g := by
    intro T hreach
    induction hreach with
    | refl => exact id
    | tail _ hstep ih => exact fun h ↦ ih (hstep.isCommonSuperstring h)
  exact hgen hg (by intro s hs; rw [Finset.mem_singleton.mp hs])

/-- Every `GreedyStep` does not increase `totalLength`. -/
theorem GreedyStep.totalLength_le {T T' : Finset (List α)} (hstep : GreedyStep T T') :
    totalLength T' ≤ totalLength T := by
  classical
  obtain ⟨p, hp, q, hq, hpq, _, hmem⟩ := hstep
  have hT' : T' = insert (overlapMerge p q) ((T.erase p).erase q) := by
    ext x
    simp only [hmem, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hq' : q ∈ T.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hsum1 : ∑ s ∈ T, s.length = p.length + ∑ s ∈ T.erase p, s.length :=
    (Finset.add_sum_erase T List.length hp).symm
  have hsum2 : ∑ s ∈ T.erase p, s.length = q.length + ∑ s ∈ (T.erase p).erase q, s.length :=
    (Finset.add_sum_erase (T.erase p) List.length hq').symm
  unfold totalLength
  rw [hT', hsum1, hsum2]
  by_cases hfresh : overlapMerge p q ∈ (T.erase p).erase q
  · rw [Finset.insert_eq_of_mem hfresh]
    omega
  · rw [Finset.sum_insert hfresh, overlapMerge_length]
    have := overlap_le_right p q
    omega

/-- Any `GreedyOutput S g` satisfies `|g| ≤ totalLength S`. -/
theorem GreedyOutput.length_le_totalLength {S : Finset (List α)} {g : List α}
    (hg : GreedyOutput S g) : g.length ≤ totalLength S := by
  have hgen : ∀ {T}, GreedyReaches S T → totalLength T ≤ totalLength S := by
    intro T hreach
    induction hreach with
    | refl => exact le_rfl
    | tail _ hstep ih => exact hstep.totalLength_le.trans ih
  have h := hgen hg
  simpa [totalLength] using h

/-- Pushing `GreedyStep` forward along an injective alphabet map. -/
theorem GreedyStep.image {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {T T' : Finset (List α)} (hstep : GreedyStep T T') :
    GreedyStep (T.image (List.map f)) (T'.image (List.map f)) := by
  obtain ⟨p, hp, q, hq, hpq, hmax, hmem⟩ := hstep
  have hmap_inj : Function.Injective (List.map f) := List.map_injective_iff.mpr hf
  refine ⟨p.map f, Finset.mem_image_of_mem _ hp, q.map f, Finset.mem_image_of_mem _ hq,
    fun h ↦ hpq (hmap_inj h), ?_, ?_⟩
  · intro p' hp' q' hq' hpq'
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq'
    rw [overlap_map hf, overlap_map hf]
    exact hmax p₀ hp₀ q₀ hq₀ (fun h ↦ hpq' (congrArg (List.map f) h))
  · intro x
    simp only [Finset.mem_image, hmem]
    constructor
    · rintro ⟨y, rfl | ⟨hy, hyp, hyq⟩, rfl⟩
      · left; exact (overlapMerge_map hf p q).symm
      · right
        exact ⟨⟨y, hy, rfl⟩, fun h ↦ hyp (hmap_inj h), fun h ↦ hyq (hmap_inj h)⟩
    · rintro (rfl | ⟨⟨y, hy, rfl⟩, hyp, hyq⟩)
      · exact ⟨overlapMerge p q, Or.inl rfl, (overlapMerge_map hf p q).symm⟩
      · exact ⟨y, Or.inr ⟨hy, fun h ↦ hyp (congrArg _ h), fun h ↦ hyq (congrArg _ h)⟩, rfl⟩

/-- Pushing `GreedyReaches` forward along an injective alphabet map. -/
theorem GreedyReaches.image {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {S T : Finset (List α)} (h : GreedyReaches S T) :
    GreedyReaches (S.image (List.map f)) (T.image (List.map f)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.image hf)

/-- Pushing `GreedyOutput` forward along an injective alphabet map. -/
theorem GreedyOutput.image {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {S : Finset (List α)} {g : List α} (hg : GreedyOutput S g) :
    GreedyOutput (S.image (List.map f)) (g.map f) := by
  have h := GreedyReaches.image hf hg
  simpa [GreedyOutput] using h

/-- The set of all achievable greedy approximation ratios `|g| / OPT(S)` over all finite alphabets
and `k`-SCS instances `S`. -/
def ratioSet (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (α : Type) (_ : Fintype α) (S : Finset (List α)) (g : List α),
      IsKInstance k S ∧ GreedyOutput S g ∧ r = (g.length : ℝ) / (optLen S : ℝ) }

/-- The worst-case approximation ratio `ρ_k` of `GREEDY` on `k`-SCS instances. -/
noncomputable def approxRatio (k : ℕ) : ℝ :=
  sSup (ratioSet k)

/-- For `k ≥ 1`, every ratio in `ratioSet k` is bounded above by `k`. -/
theorem ratioSet_bddAbove {k : ℕ} (hk : 1 ≤ k) : BddAbove (ratioSet k) := by
  refine ⟨k, ?_⟩
  rintro r ⟨α, _, S, g, hS, hg, rfl⟩
  have hopt_pos : (0 : ℝ) < optLen S := Nat.cast_pos.mpr (hS.optLen_pos hk)
  rw [div_le_iff₀ hopt_pos]
  have h1 : g.length ≤ k * S.card := by
    rw [← hS.totalLength_eq]
    exact hg.length_le_totalLength
  have h2 : S.card ≤ optLen S := by
    have := hS.card_add_sub_one_le_optLen hk
    omega
  have h3 : g.length ≤ k * optLen S := h1.trans (Nat.mul_le_mul_left k h2)
  exact_mod_cast h3

/-- `ratioSet k` is nonempty (witnessed by a singleton instance over `Unit`). -/
theorem ratioSet_nonempty (k : ℕ) : (ratioSet k).Nonempty := by
  let s : List Unit := List.replicate k ()
  refine ⟨(s.length : ℝ) / (optLen {s} : ℝ), Unit, inferInstance, {s}, s, ?_, ?_, rfl⟩
  · refine ⟨⟨s, Finset.mem_singleton_self s⟩, fun t ht ↦ ?_⟩
    rw [Finset.mem_singleton.mp ht]
    simp [s]
  · exact Relation.ReflTransGen.refl

/-- Every achievable ratio on any finite alphabet `α : Type*` lies in `ratioSet k`. -/
theorem mem_ratioSet_of_finite {α : Type*} [Finite α] {k : ℕ}
    {S : Finset (List α)} {g : List α} (hS : IsKInstance k S) (hg : GreedyOutput S g) :
    ((g.length : ℝ) / (optLen S : ℝ)) ∈ ratioSet k := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨Fin n, inferInstance, S.image (List.map e), g.map e, ?_, hg.image e.injective, ?_⟩
  · refine ⟨hS.1.image _, fun t ht ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [List.length_map, hS.2 s hs]
  · rw [List.length_map, optLen_map_equiv e S]

/-- Universe-polymorphic bound: for any finite alphabet `α`, any `k`-SCS instance `S` (`k ≥ 1`),
and any `g ∈ GREEDY(S)`, `|g| / OPT(S) ≤ ρ_k`. -/
theorem ratio_le_approxRatio {α : Type*} [Finite α] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (List α)} {g : List α} (hS : IsKInstance k S) (hg : GreedyOutput S g) :
    (g.length : ℝ) / (optLen S : ℝ) ≤ approxRatio k :=
  le_csSup (ratioSet_bddAbove hk) (mem_ratioSet_of_finite hS hg)

/-- Upper bound criterion for `approxRatio k`: if `|g| / OPT(S) ≤ B` for every finite alphabet
`α : Type` (`Fintype α`), `k`-SCS instance `S`, and `g ∈ GREEDY(S)`, then `ρ_k ≤ B`. -/
theorem approxRatio_le_of_forall {k : ℕ} {B : ℝ}
    (hB : ∀ (α : Type) [Fintype α] (S : Finset (List α)) (g : List α),
      IsKInstance k S → GreedyOutput S g → (g.length : ℝ) / (optLen S : ℝ) ≤ B) :
    approxRatio k ≤ B := by
  apply csSup_le (ratioSet_nonempty k)
  rintro r ⟨α, hfin, S, g, hS, hg, rfl⟩
  exact hB α S g hS hg

end Greedy

end Papers.arxiv_2608_20018
