module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Infix

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Core String, Reverse-Complement, and Overlap Definitions (`arXiv:2601.15814`)

Core alphabet, reverse-complement, overlap, distance, string-merging, and Monge-inequality
foundations for the Shortest Common Superstring problem with Reverse Complements (SCS-RC),
following Section 2 of Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for
the Shortest Common Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`,
`main.tex` lines 131–204).

## Main definitions

* `DnaBase`, `DnaBase.comp`: quaternary DNA alphabet `a, t, g, c` with Watson–Crick complement.
* `rc`: reverse complement of a string over an alphabet with an involutive complement map.
* `IsProperOverlap`, `ov`, `ovStr`, `pref`, `suff`, `dist`, `mergePair`, `mergeList`,
  `pathDist`, `pathOverlap`: proper overlap, prefix, suffix, distance, pairwise merge, and
  iterated merge `⟨x₁, ..., xᵣ⟩`.

## Main results

* `ov_rc`, `rc_pref`, `rc_suff`, `rc_mergePair`, `rc_mergeList`: reverse-complement symmetries
  of overlap and string merging.
* `monge_ov`, `rc_monge_ov`: Monge and reverse-complement Monge inequalities for string overlaps.
-/

namespace Papers.arxiv_2601_15814

public section

/-! ### DNA alphabet and reverse complement -/

/-- The quaternary DNA alphabet `Σ = {a, t, g, c}` from Section 2 (`main.tex` line 132). -/
inductive DnaBase : Type
  | a
  | t
  | g
  | c
  deriving DecidableEq, Repr

namespace DnaBase

/-- Numeric encoding `a ↦ 0, t ↦ 1, g ↦ 2, c ↦ 3` for `DnaBase`. -/
def toNat : DnaBase → ℕ
  | a => 0
  | t => 1
  | g => 2
  | c => 3

/-- Canonical `LinearOrder` on `DnaBase` induced by `a < t < g < c`. -/
instance instLinearOrder : LinearOrder DnaBase :=
  LinearOrder.lift' toNat (fun x y h ↦ by cases x <;> cases y <;> simp_all [toNat])

/-- Watson–Crick complement mapping `a ↔ t`, `g ↔ c` (`main.tex` lines 132–135). -/
def comp : DnaBase → DnaBase
  | a => t
  | t => a
  | g => c
  | c => g

@[simp]
theorem comp_a : comp a = t := by rfl

@[simp]
theorem comp_t : comp t = a := by rfl

@[simp]
theorem comp_g : comp g = c := by rfl

@[simp]
theorem comp_c : comp c = g := by rfl

/-- `DnaBase.comp` is an involution. -/
@[simp]
theorem comp_comp (b : DnaBase) : comp (comp b) = b := by
  cases b <;> rfl

/-- `DnaBase.comp` is involutive in the sense of `Function.Involutive`. -/
theorem comp_involutive : Function.Involutive comp := comp_comp

/-- `DnaBase.comp` has no fixed points. -/
theorem comp_ne_self (b : DnaBase) : comp b ≠ b := by
  cases b <;> decide

end DnaBase

section ReverseComplement

variable {α : Type*}

/-- Reverse complement `s̄^R` of a string `s : List α` with respect to a complement map `comp`
(`main.tex` lines 136–141). -/
def rc (comp : α → α) (s : List α) : List α :=
  s.reverse.map comp

@[simp]
theorem rc_nil (comp : α → α) : rc comp [] = [] := by
  simp [rc]

theorem rc_singleton (comp : α → α) (a : α) : rc comp [a] = [comp a] := by
  simp [rc]

@[simp]
theorem rc_length (comp : α → α) (s : List α) : (rc comp s).length = s.length := by
  simp [rc]

@[simp]
theorem rc_append (comp : α → α) (s t : List α) :
    rc comp (s ++ t) = rc comp t ++ rc comp s := by
  simp [rc]

@[simp]
theorem rc_cons (comp : α → α) (a : α) (s : List α) :
    rc comp (a :: s) = rc comp s ++ [comp a] := by
  simp [rc]

theorem rc_eq_nil_iff (comp : α → α) (s : List α) : rc comp s = [] ↔ s = [] := by
  simp [rc]

theorem rc_ne_nil_iff (comp : α → α) (s : List α) : rc comp s ≠ [] ↔ s ≠ [] := by
  simp [rc]

/-- Element access for reverse complement: `(rc comp s)[i]? = (s[s.length - 1 - i]?).map comp`
when `i < s.length`. -/
theorem rc_getElem?_of_lt (comp : α → α) {s : List α} {i : ℕ} (hi : i < s.length) :
    (rc comp s)[i]? = (s[s.length - 1 - i]?).map comp := by
  unfold rc
  rw [List.getElem?_map, List.getElem?_reverse hi]

/-- Reverse complement converts `take` to `drop`. -/
theorem rc_take (comp : α → α) (s : List α) (k : ℕ) :
    rc comp (s.take k) = (rc comp s).drop (s.length - k) := by
  have h := congrArg (rc comp) (List.take_append_drop k s)
  rw [rc_append] at h
  have hlen : (rc comp (s.drop k)).length = s.length - k := by simp
  have hd := congrArg (List.drop (s.length - k)) h
  rw [← hlen, List.drop_left] at hd
  simpa [hlen] using hd

/-- Reverse complement converts `drop` to `take`. -/
theorem rc_drop (comp : α → α) (s : List α) (k : ℕ) :
    rc comp (s.drop k) = (rc comp s).take (s.length - k) := by
  have h := congrArg (rc comp) (List.take_append_drop k s)
  rw [rc_append] at h
  have hlen : (rc comp (s.drop k)).length = s.length - k := by simp
  have ht := congrArg (List.take (s.length - k)) h
  rw [← hlen, List.take_left] at ht
  simpa [hlen] using ht

variable {comp : α → α} (hcomp : Function.Involutive comp)
include hcomp

/-- Reverse complement is an involution whenever `comp` is an involution. -/
@[simp]
theorem rc_rc (s : List α) : rc comp (rc comp s) = s := by
  simp only [rc, List.map_reverse, List.reverse_reverse, List.map_map]
  have h : comp ∘ comp = id := funext hcomp
  simp [h]

/-- Reverse complement is injective when `comp` is involutive. -/
theorem rc_injective : Function.Injective (rc comp) :=
  Function.Involutive.injective (rc_rc hcomp)

/-- Symmetry of reverse-complement equality. -/
theorem rc_eq_iff {s t : List α} : rc comp s = t ↔ s = rc comp t :=
  ⟨fun h ↦ by rw [← h, rc_rc hcomp], fun h ↦ by rw [h, rc_rc hcomp]⟩

/-- Prefix-suffix duality under reverse complement. -/
theorem rc_isPrefix_iff {s t : List α} :
    rc comp s <+: rc comp t ↔ s <:+ t := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨rc comp u, ?_⟩
    have h := congrArg (rc comp) hu
    simpa [rc_append, rc_rc hcomp] using h
  · rintro ⟨u, hu⟩
    refine ⟨rc comp u, ?_⟩
    have h := congrArg (rc comp) hu
    simpa [rc_append] using h

/-- Suffix-prefix duality under reverse complement. -/
theorem rc_isSuffix_iff {s t : List α} :
    rc comp s <:+ rc comp t ↔ s <+: t := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨rc comp u, ?_⟩
    have h := congrArg (rc comp) hu
    simpa [rc_append, rc_rc hcomp] using h
  · rintro ⟨u, hu⟩
    refine ⟨rc comp u, ?_⟩
    have h := congrArg (rc comp) hu
    simpa [rc_append] using h

/-- Substring invariance under reverse complement. -/
theorem rc_isInfix_iff {s t : List α} :
    rc comp s <:+: rc comp t ↔ s <:+: t := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨rc comp v, rc comp u, ?_⟩
    have h := congrArg (rc comp) huv
    simpa [rc_append, rc_rc hcomp, List.append_assoc] using h
  · rintro ⟨u, v, huv⟩
    refine ⟨rc comp v, rc comp u, ?_⟩
    have h := congrArg (rc comp) huv
    simpa [rc_append, List.append_assoc] using h

end ReverseComplement

/-! ### Overlap, prefix, suffix, distance, and string merging -/

section ProperOverlap

variable {α : Type*}

/-- A string `v` is a proper overlap from `x` to `y` if `x = u ++ v` and `y = v ++ w` for some
nonempty strings `u` and `w` (`main.tex` lines 178–180). -/
def IsProperOverlap (x y v : List α) : Prop :=
  ∃ u w : List α, u ≠ [] ∧ w ≠ [] ∧ x = u ++ v ∧ y = v ++ w

/-- Characterization of proper overlaps via `List.drop` and `List.take`. -/
theorem isProperOverlap_iff_drop_take {x y v : List α} :
    IsProperOverlap x y v ↔
      v.length < x.length ∧ v.length < y.length ∧
      x.drop (x.length - v.length) = v ∧ y.take v.length = v := by
  constructor
  · rintro ⟨u, w, hu, hw, rfl, rfl⟩
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
    refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
    · simp only [List.length_append, Nat.add_sub_cancel]
      exact List.drop_left
    · exact List.take_left
  · rintro ⟨hvx, hvy, hx, hy⟩
    refine ⟨x.take (x.length - v.length), y.drop v.length, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · conv_lhs => rw [← List.take_append_drop (x.length - v.length) x]
      rw [hx]
    · conv_lhs => rw [← List.take_append_drop v.length y]
      rw [hy]

end ProperOverlap

section Overlap

variable {α : Type*} [DecidableEq α]

/-- The set of lengths of valid proper overlaps from `x` to `y`. -/
private def ovSet (x y : List α) : Finset ℕ :=
  (Finset.range (min x.length y.length)).filter
    (fun k ↦ x.drop (x.length - k) = y.take k)

/-- Overlap length `ov(x, y)`: the maximum length of a proper overlap from `x` to `y`
(`main.tex` lines 178–182). Returns `0` if `x` or `y` is empty. -/
def ov (x y : List α) : ℕ :=
  (ovSet x y).sup id

/-- The overlap string `v` of length `ov(x, y)` between `x` and `y`. -/
def ovStr (x y : List α) : List α :=
  y.take (ov x y)

/-- The prefix `pref(x, y)` of `x` with respect to `y` (`main.tex` lines 183–184). -/
def pref (x y : List α) : List α :=
  x.take (x.length - ov x y)

/-- The suffix `suff(x, y)` of `y` after removing the overlap with `x`. -/
def suff (x y : List α) : List α :=
  y.drop (ov x y)

/-- The distance `dist(x, y) = |pref(x, y)| = |x| - ov(x, y)` (`main.tex` lines 185–188). -/
def dist (x y : List α) : ℕ :=
  x.length - ov x y

/-- Pairwise string merge `⟨x, y⟩ = pref(x, y) ++ y`. -/
def mergePair (x y : List α) : List α :=
  pref x y ++ y

/-- Iterated string merge `⟨x₁, ..., xᵣ⟩` (`main.tex` lines 189–198). -/
def mergeList : List (List α) → List α
  | [] => []
  | [x] => x
  | x :: y :: rest => pref x y ++ mergeList (y :: rest)

/-- Sum of edge distances along a path `x₁, ..., xᵣ`. -/
def pathDist : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => dist x y + pathDist (y :: rest)

/-- Sum of edge overlaps along a path `x₁, ..., xᵣ`. -/
def pathOverlap : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => ov x y + pathOverlap (y :: rest)

private theorem zero_mem_ovSet {x y : List α} (hx : x ≠ []) (hy : y ≠ []) :
    0 ∈ ovSet x y := by
  simp only [ovSet, Finset.mem_filter, Finset.mem_range, Nat.sub_zero, List.drop_length,
    List.take_zero, and_true]
  exact lt_min (List.length_pos_iff.mpr hx) (List.length_pos_iff.mpr hy)

private theorem ov_mem_ovSet {x y : List α} (hx : x ≠ []) (hy : y ≠ []) :
    ov x y ∈ ovSet x y := by
  have hne : (ovSet x y).Nonempty := ⟨0, zero_mem_ovSet hx hy⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (ovSet x y) hne id
  simpa [ov, hmax] using hk

/-- For nonempty `x`, `ov(x, y) < |x|`. -/
theorem ov_lt_left {x y : List α} (hx : x ≠ []) : ov x y < x.length := by
  by_cases hy : y = []
  · subst hy
    have h0 : ov x [] = 0 := by simp [ov, ovSet]
    rw [h0]
    exact List.length_pos_iff.mpr hx
  · have hmem := ov_mem_ovSet hx hy
    simp only [ovSet, Finset.mem_filter, Finset.mem_range] at hmem
    exact lt_of_lt_of_le hmem.1 (min_le_left _ _)

/-- For nonempty `y`, `ov(x, y) < |y|`. -/
theorem ov_lt_right {x y : List α} (hy : y ≠ []) : ov x y < y.length := by
  by_cases hx : x = []
  · subst hx
    have h0 : ov [] y = 0 := by simp [ov, ovSet]
    rw [h0]
    exact List.length_pos_iff.mpr hy
  · have hmem := ov_mem_ovSet hx hy
    simp only [ovSet, Finset.mem_filter, Finset.mem_range] at hmem
    exact lt_of_lt_of_le hmem.1 (min_le_right _ _)

theorem ov_le_left (x y : List α) : ov x y ≤ x.length := by
  by_cases hx : x = []
  · subst hx; simp [ov, ovSet]
  · exact le_of_lt (ov_lt_left hx)

theorem ov_le_right (x y : List α) : ov x y ≤ y.length := by
  by_cases hy : y = []
  · subst hy; simp [ov, ovSet]
  · exact le_of_lt (ov_lt_right hy)

@[simp]
theorem ov_nil_left (y : List α) : ov [] y = 0 := by
  simp [ov, ovSet]

@[simp]
theorem ov_nil_right (x : List α) : ov x [] = 0 := by
  simp [ov, ovSet]

/-- The suffix of `x` of length `ov(x, y)` equals the prefix of `y` of length `ov(x, y)`. -/
theorem drop_eq_ovStr (x y : List α) :
    x.drop (x.length - ov x y) = ovStr x y := by
  by_cases hx : x = []
  · subst hx; simp [ovStr]
  · by_cases hy : y = []
    · subst hy; simp [ovStr]
    · have hmem := ov_mem_ovSet hx hy
      simp only [ovSet, Finset.mem_filter] at hmem
      exact hmem.2

/-- Upper bound: any proper overlap has length at most `ov(x, y)`. -/
theorem le_ov_of_drop_take {x y : List α} {k : ℕ}
    (hkx : k < x.length) (hky : k < y.length)
    (heq : x.drop (x.length - k) = y.take k) :
    k ≤ ov x y := by
  have hmem : k ∈ ovSet x y := by
    simp only [ovSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_min hkx hky, heq⟩
  exact Finset.le_sup (f := id) hmem

/-- `ovStr x y` is a proper overlap of nonempty strings `x` and `y`. -/
theorem isProperOverlap_ovStr {x y : List α} (hx : x ≠ []) (hy : y ≠ []) :
    IsProperOverlap x y (ovStr x y) := by
  rw [isProperOverlap_iff_drop_take]
  have hlen : (ovStr x y).length = ov x y := by
    simp [ovStr, Nat.min_eq_left (ov_le_right x y)]
  refine ⟨by rw [hlen]; exact ov_lt_left hx, by rw [hlen]; exact ov_lt_right hy, ?_, ?_⟩
  · rw [hlen]; exact drop_eq_ovStr x y
  · rw [hlen]; rfl

/-- Any proper overlap `v` between `x` and `y` satisfies `|v| ≤ ov(x, y)`. -/
theorem le_ov_of_isProperOverlap {x y v : List α} (h : IsProperOverlap x y v) :
    v.length ≤ ov x y := by
  rw [isProperOverlap_iff_drop_take] at h
  exact le_ov_of_drop_take h.1 h.2.1 (h.2.2.1.trans h.2.2.2.symm)

@[simp]
theorem ovStr_length (x y : List α) : (ovStr x y).length = ov x y := by
  simp [ovStr, Nat.min_eq_left (ov_le_right x y)]

/-- `ovStr x y` equals the prefix of `y` of length `ov x y`. -/
theorem ovStr_eq_take (x y : List α) : ovStr x y = y.take (ov x y) := by
  unfold ovStr; rfl

@[simp]
theorem pref_length (x y : List α) : (pref x y).length = dist x y := by
  simp [pref, dist]

@[simp]
theorem suff_length (x y : List α) : (suff x y).length = y.length - ov x y := by
  simp [suff]

theorem dist_pos {x : List α} (hx : x ≠ []) (y : List α) : 0 < dist x y := by
  have := ov_lt_left (y := y) hx
  unfold dist
  omega

theorem dist_add_ov (x y : List α) : dist x y + ov x y = x.length := by
  have := ov_le_left x y
  unfold dist
  omega

theorem pref_append_ovStr (x y : List α) : pref x y ++ ovStr x y = x := by
  rw [← drop_eq_ovStr x y]
  exact List.take_append_drop _ x

theorem ovStr_append_suff (x y : List α) : ovStr x y ++ suff x y = y :=
  List.take_append_drop _ y

/-- `mergePair x y = x ++ suff(x, y)`. -/
theorem mergePair_eq_append_suff (x y : List α) : mergePair x y = x ++ suff x y := by
  unfold mergePair
  calc pref x y ++ y
      = pref x y ++ (ovStr x y ++ suff x y) := by rw [ovStr_append_suff]
    _ = (pref x y ++ ovStr x y) ++ suff x y := by rw [List.append_assoc]
    _ = x ++ suff x y := by rw [pref_append_ovStr]

theorem mergePair_length (x y : List α) :
    (mergePair x y).length = x.length + y.length - ov x y := by
  have h := ov_le_left x y
  simp [mergePair, dist]
  omega

theorem mergePair_length_add_ov (x y : List α) :
    (mergePair x y).length + ov x y = x.length + y.length := by
  have h := ov_le_left x y
  rw [mergePair_length]
  omega

theorem left_isPrefix_mergePair (x y : List α) : x <+: mergePair x y :=
  ⟨suff x y, (mergePair_eq_append_suff x y).symm⟩

theorem right_isSuffix_mergePair (x y : List α) : y <:+ mergePair x y :=
  ⟨pref x y, rfl⟩

theorem mergePair_ne_nil_of_left {x : List α} (hx : x ≠ []) (y : List α) :
    mergePair x y ≠ [] := by
  rw [mergePair_eq_append_suff]
  intro h
  exact hx (List.append_eq_nil_iff.mp h).1

/-- Overlap symmetry under reverse complement: `ov(ȳ^R, x̄^R) = ov(x, y)`. -/
theorem ov_rc {comp : α → α} (hcomp : Function.Involutive comp) (x y : List α) :
    ov (rc comp y) (rc comp x) = ov x y := by
  by_cases hx : x = []
  · subst hx; simp
  · by_cases hy : y = []
    · subst hy; simp
    · apply le_antisymm
      · have hov := isProperOverlap_ovStr ((rc_ne_nil_iff comp y).mpr hy)
          ((rc_ne_nil_iff comp x).mpr hx)
        rcases hov with ⟨u, w, hu, hw, h1, h2⟩
        have h1' : y = rc comp (ovStr (rc comp y) (rc comp x)) ++ rc comp u := by
          have := congrArg (rc comp) h1
          simpa [rc_append, rc_rc hcomp] using this
        have h2' : x = rc comp w ++ rc comp (ovStr (rc comp y) (rc comp x)) := by
          have := congrArg (rc comp) h2
          simpa [rc_append, rc_rc hcomp] using this
        have hprop : IsProperOverlap x y (rc comp (ovStr (rc comp y) (rc comp x))) :=
          ⟨rc comp w, rc comp u, (rc_ne_nil_iff comp w).mpr hw,
            (rc_ne_nil_iff comp u).mpr hu, h2', h1'⟩
        have hle := le_ov_of_isProperOverlap hprop
        simpa [rc_length, ovStr_length] using hle
      · have hov := isProperOverlap_ovStr hx hy
        rcases hov with ⟨u, w, hu, hw, h1, h2⟩
        have h1' : rc comp x = rc comp (ovStr x y) ++ rc comp u := by
          have := congrArg (rc comp) h1
          simpa [rc_append] using this
        have h2' : rc comp y = rc comp w ++ rc comp (ovStr x y) := by
          have := congrArg (rc comp) h2
          simpa [rc_append] using this
        have hprop : IsProperOverlap (rc comp y) (rc comp x) (rc comp (ovStr x y)) :=
          ⟨rc comp w, rc comp u, (rc_ne_nil_iff comp w).mpr hw,
            (rc_ne_nil_iff comp u).mpr hu, h2', h1'⟩
        have hle := le_ov_of_isProperOverlap hprop
        simpa [rc_length, ovStr_length] using hle

/-- Reverse complement swaps `pref` and `suff`: `rc (suff x y) = pref (rc y) (rc x)`. -/
theorem rc_suff {comp : α → α} (hcomp : Function.Involutive comp) (x y : List α) :
    rc comp (suff x y) = pref (rc comp y) (rc comp x) := by
  unfold suff pref
  rw [rc_drop comp y (ov x y), rc_length, ov_rc hcomp x y]

/-- Reverse complement swaps `pref` and `suff`: `rc (pref x y) = suff (rc y) (rc x)`. -/
theorem rc_pref {comp : α → α} (hcomp : Function.Involutive comp) (x y : List α) :
    rc comp (pref x y) = suff (rc comp y) (rc comp x) := by
  have h := congrArg (rc comp) (rc_suff hcomp (rc comp y) (rc comp x))
  simpa [rc_rc hcomp] using h.symm

/-- Reverse complement of a pairwise merge: `rc ⟨x, y⟩ = ⟨ȳ^R, x̄^R⟩`. -/
theorem rc_mergePair {comp : α → α} (hcomp : Function.Involutive comp) (x y : List α) :
    rc comp (mergePair x y) = mergePair (rc comp y) (rc comp x) := by
  rw [mergePair_eq_append_suff, rc_append, rc_suff hcomp, mergePair]

/-! #### Monge and reverse-complement Monge inequalities for `ov` -/

omit [DecidableEq α] in
private theorem drop_take_eq_take_drop_take {l : List α} {a b c k : ℕ}
    (hbc : b ≤ c) (hk : a + k = b) :
    (l.take b).drop a = ((l.take c).drop a).take k := by
  rw [List.take_drop, List.take_take, Nat.min_eq_left (by omega), hk]

/-- Monge (quadrangle) inequality for string overlaps (Blum et al. 1994):
if `ov(x₁, y₁) ≥ ov(x₁, y₂)` and `ov(x₁, y₁) ≥ ov(x₂, y₁)`, then
`ov(x₁, y₁) + ov(x₂, y₂) ≥ ov(x₁, y₂) + ov(x₂, y₁)`. -/
theorem monge_ov {x₁ x₂ y₁ y₂ : List α}
    (h1 : ov x₁ y₂ ≤ ov x₁ y₁) (h2 : ov x₂ y₁ ≤ ov x₁ y₁) :
    ov x₁ y₂ + ov x₂ y₁ ≤ ov x₁ y₁ + ov x₂ y₂ := by
  by_cases hsum : ov x₁ y₂ + ov x₂ y₁ ≤ ov x₁ y₁
  · omega
  · push Not at hsum
    have hx₂_ne : x₂ ≠ [] := by
      intro h; subst h; simp at hsum; omega
    have hy₂_ne : y₂ ≠ [] := by
      intro h; subst h; simp at hsum; omega
    set k := ov x₁ y₂ + ov x₂ y₁ - ov x₁ y₁
    have hk_lt_x₂ : k < x₂.length := by
      have := ov_lt_left (y := y₁) hx₂_ne
      omega
    have hk_lt_y₂ : k < y₂.length := by
      have := ov_lt_right (x := x₁) hy₂_ne
      omega
    have hv11_drop : x₁.drop (x₁.length - ov x₁ y₁) = y₁.take (ov x₁ y₁) :=
      drop_eq_ovStr x₁ y₁
    have hv12_drop : x₁.drop (x₁.length - ov x₁ y₂) = y₂.take (ov x₁ y₂) :=
      drop_eq_ovStr x₁ y₂
    have hv21_drop : x₂.drop (x₂.length - ov x₂ y₁) = y₁.take (ov x₂ y₁) :=
      drop_eq_ovStr x₂ y₁
    have hsuf : (y₁.take (ov x₁ y₁)).drop (ov x₁ y₁ - ov x₁ y₂) = y₂.take (ov x₁ y₂) := by
      rw [← hv11_drop, List.drop_drop, ← hv12_drop]
      congr 1
      have := ov_le_left x₁ y₁
      omega
    have hright : ((y₁.take (ov x₁ y₁)).drop (ov x₁ y₁ - ov x₁ y₂)).take k = y₂.take k := by
      rw [hsuf, List.take_take, Nat.min_eq_left (by omega)]
    have hleft : (y₁.take (ov x₂ y₁)).drop (ov x₁ y₁ - ov x₁ y₂) = x₂.drop (x₂.length - k) := by
      rw [← hv21_drop, List.drop_drop]
      congr 1
      have := ov_le_left x₂ y₁
      omega
    have hmid : (y₁.take (ov x₂ y₁)).drop (ov x₁ y₁ - ov x₁ y₂) =
        ((y₁.take (ov x₁ y₁)).drop (ov x₁ y₁ - ov x₁ y₂)).take k :=
      drop_take_eq_take_drop_take h2 (by omega)
    have hmatch : x₂.drop (x₂.length - k) = y₂.take k := by
      rw [← hleft, hmid, hright]
    have hle := le_ov_of_drop_take hk_lt_x₂ hk_lt_y₂ hmatch
    omega

/-- Reverse-complement Monge inequality (Jiang et al. 1992):
if `ov(x, y) ≥ ov(x, q)` and `ov(x, y) ≥ ov(ȳ^R, r)`, then
`ov(x, y) + ov(q̄^R, r) ≥ ov(x, q) + ov(ȳ^R, r)`. -/
theorem rc_monge_ov {comp : α → α} (hcomp : Function.Involutive comp)
    {x y q r : List α}
    (h1 : ov x q ≤ ov x y) (h2 : ov (rc comp y) r ≤ ov x y) :
    ov x q + ov (rc comp y) r ≤ ov x y + ov (rc comp q) r := by
  by_cases hsum : ov x q + ov (rc comp y) r ≤ ov x y
  · omega
  · push Not at hsum
    have hq_ne : q ≠ [] := by
      intro h; subst h; simp at hsum; omega
    have hr_ne : r ≠ [] := by
      intro h; subst h; simp at hsum; omega
    set k := ov x q + ov (rc comp y) r - ov x y
    have hk_lt_q : k < (rc comp q).length := by
      rw [rc_length]
      have := ov_lt_right (x := x) hq_ne
      omega
    have hk_lt_r : k < r.length := by
      have := ov_lt_right (x := rc comp y) hr_ne
      omega
    have hrc_eq : ov (rc comp r) y = ov (rc comp y) r := by
      have := ov_rc hcomp (rc comp y) r
      simpa [rc_rc hcomp] using this
    have h2' : ov (rc comp r) y ≤ ov x y := hrc_eq.symm ▸ h2
    have hv11_drop : x.drop (x.length - ov x y) = y.take (ov x y) := drop_eq_ovStr x y
    have hv12_drop : x.drop (x.length - ov x q) = q.take (ov x q) := drop_eq_ovStr x q
    have hv21_drop : (rc comp r).drop ((rc comp r).length - ov (rc comp r) y) =
        y.take (ov (rc comp r) y) := drop_eq_ovStr (rc comp r) y
    have hsuf : (y.take (ov x y)).drop (ov x y - ov x q) = q.take (ov x q) := by
      rw [← hv11_drop, List.drop_drop, ← hv12_drop]
      congr 1
      have := ov_le_left x y
      omega
    have hright : ((y.take (ov x y)).drop (ov x y - ov x q)).take k = q.take k := by
      rw [hsuf, List.take_take, Nat.min_eq_left (by omega)]
    have hleft : (y.take (ov (rc comp r) y)).drop (ov x y - ov x q) =
        (rc comp r).drop ((rc comp r).length - k) := by
      rw [← hv21_drop, List.drop_drop]
      congr 1
      have := ov_le_left (rc comp r) y
      omega
    have hmid : (y.take (ov (rc comp r) y)).drop (ov x y - ov x q) =
        ((y.take (ov x y)).drop (ov x y - ov x q)).take k :=
      drop_take_eq_take_drop_take h2' (by omega)
    have hz : (rc comp r).drop ((rc comp r).length - k) = q.take k := by
      rw [← hleft, hmid, hright]
    have hz_rc := congrArg (rc comp) hz
    rw [rc_drop comp (rc comp r), rc_length, rc_rc hcomp, rc_take comp q] at hz_rc
    have hsub : r.length - (r.length - k) = k := by omega
    rw [hsub] at hz_rc
    have hz_rc' : (rc comp q).drop ((rc comp q).length - k) = r.take k := by
      simpa [rc_length] using hz_rc.symm
    have hle := le_ov_of_drop_take hk_lt_q hk_lt_r hz_rc'
    omega

/-! #### Properties of `mergeList`, `pathDist`, `pathOverlap` -/

@[simp]
theorem mergeList_nil : mergeList ([] : List (List α)) = [] := by
  unfold mergeList; rfl

@[simp]
theorem mergeList_singleton (x : List α) : mergeList [x] = x := by
  unfold mergeList; rfl

@[simp]
theorem mergeList_cons_cons (x y : List α) (rest : List (List α)) :
    mergeList (x :: y :: rest) = pref x y ++ mergeList (y :: rest) := by
  conv_lhs => unfold mergeList

@[simp]
theorem pathDist_nil : pathDist ([] : List (List α)) = 0 := by
  unfold pathDist; rfl

@[simp]
theorem pathDist_singleton (x : List α) : pathDist [x] = 0 := by
  unfold pathDist; rfl

@[simp]
theorem pathDist_cons_cons (x y : List α) (rest : List (List α)) :
    pathDist (x :: y :: rest) = dist x y + pathDist (y :: rest) := by
  conv_lhs => unfold pathDist

@[simp]
theorem pathOverlap_nil : pathOverlap ([] : List (List α)) = 0 := by
  unfold pathOverlap; rfl

@[simp]
theorem pathOverlap_singleton (x : List α) : pathOverlap [x] = 0 := by
  unfold pathOverlap; rfl

@[simp]
theorem pathOverlap_cons_cons (x y : List α) (rest : List (List α)) :
    pathOverlap (x :: y :: rest) = ov x y + pathOverlap (y :: rest) := by
  conv_lhs => unfold pathOverlap

/-- Alternative suffix decomposition of `mergeList`:
`mergeList (x :: y :: rest) = x ++ suff x y ++ (mergeList (y :: rest)).drop y.length`. -/
theorem mergeList_cons_eq_append_suff :
    ∀ (x y : List α) (rest : List (List α)),
      mergeList (x :: y :: rest) = x ++ suff x y ++ (mergeList (y :: rest)).drop y.length := by
  intro x y rest
  induction rest generalizing x y with
  | nil =>
    rw [mergeList_cons_cons, mergeList_singleton, List.drop_length, List.append_nil]
    exact mergePair_eq_append_suff x y
  | cons z zs ih =>
    rw [mergeList_cons_cons, ih y z]
    have hlen : (y ++ suff y z ++ (mergeList (z :: zs)).drop z.length).drop y.length =
        suff y z ++ (mergeList (z :: zs)).drop z.length := by
      rw [List.append_assoc, List.drop_left]
    rw [hlen]
    have hm : pref x y ++ y = x ++ suff x y := mergePair_eq_append_suff x y
    calc pref x y ++ (y ++ suff y z ++ (mergeList (z :: zs)).drop z.length)
        = (pref x y ++ y) ++ (suff y z ++ (mergeList (z :: zs)).drop z.length) := by
          simp [List.append_assoc]
      _ = x ++ suff x y ++ (suff y z ++ (mergeList (z :: zs)).drop z.length) := by
          rw [hm]

/-- The first string of a nonempty list is a prefix of `mergeList l`. -/
theorem head_isPrefix_mergeList (x : List α) (rest : List (List α)) :
    x <+: mergeList (x :: rest) := by
  cases rest with
  | nil => exact List.prefix_rfl
  | cons y ys =>
    rw [mergeList_cons_eq_append_suff, List.append_assoc]
    exact List.prefix_append x _

/-- The last string of a nonempty list is a suffix of `mergeList l`. -/
theorem getLast_isSuffix_mergeList :
    ∀ (l : List (List α)) (hl : l ≠ []), l.getLast hl <:+ mergeList l
  | [], hl => absurd rfl hl
  | [x], _ => List.suffix_rfl
  | x :: y :: rest, _ => by
    have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := getLast_isSuffix_mergeList (y :: rest) hne
    rw [List.getLast_cons hne, mergeList_cons_cons]
    exact ih.trans (List.suffix_append _ _)

/-- Every string in `l` appears as a substring of `mergeList l`. -/
theorem mem_isInfix_mergeList :
    ∀ {l : List (List α)} {s : List α}, s ∈ l → s <:+: mergeList l
  | [], _, hs => nomatch hs
  | [x], s, hs => by
    simp only [List.mem_singleton] at hs
    subst hs; exact List.infix_rfl
  | x :: y :: rest, s, hs => by
    rw [List.mem_cons] at hs
    rcases hs with rfl | htail
    · exact (head_isPrefix_mergeList s (y :: rest)).isInfix
    · exact (mem_isInfix_mergeList htail).trans (List.suffix_append _ _).isInfix

/-- Length of `mergeList` in terms of `pathDist` and the last element. -/
theorem mergeList_length_eq_pathDist :
    ∀ (l : List (List α)) (hl : l ≠ []),
      (mergeList l).length = pathDist l + (l.getLast hl).length
  | [], hl => absurd rfl hl
  | [x], _ => by simp
  | x :: y :: rest, _ => by
    have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
    rw [mergeList_cons_cons, List.length_append, pref_length,
      mergeList_length_eq_pathDist (y :: rest) hne, pathDist_cons_cons, List.getLast_cons hne]
    omega

/-- Length conservation: `|⟨x₁, ..., xᵣ⟩| + ∑ ov(xᵢ, xᵢ₊₁) = ∑ |xᵢ|`. -/
theorem mergeList_length_add_pathOverlap :
    ∀ (l : List (List α)),
      (mergeList l).length + pathOverlap l = (l.map List.length).sum
  | [] => by simp
  | [x] => by simp
  | x :: y :: rest => by
    have ih := mergeList_length_add_pathOverlap (y :: rest)
    have h1 := dist_add_ov x y
    rw [mergeList_cons_cons, List.length_append, pref_length, pathOverlap_cons_cons,
      List.map_cons, List.sum_cons]
    omega

/-- Appending a single string at the right end of `mergeList`. -/
theorem mergeList_append_singleton :
    ∀ (l : List (List α)) (x y : List α),
      mergeList (l ++ [x, y]) = mergeList (l ++ [x]) ++ suff x y
  | [], x, y => by
    simp only [List.nil_append, mergeList_cons_cons, mergeList_singleton]
    exact mergePair_eq_append_suff x y
  | z :: rest, x, y => by
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, mergeList_cons_cons, mergeList_singleton]
      have hm : pref x y ++ y = x ++ suff x y := mergePair_eq_append_suff x y
      rw [hm, List.append_assoc]
    | cons w ws =>
      have ih := mergeList_append_singleton (w :: ws) x y
      simp only [List.cons_append, mergeList_cons_cons] at ih ⊢
      rw [ih, List.append_assoc]

/-- Reverse complement of `mergeList`:
`rc ⟨x₁, ..., xᵣ⟩ = ⟨x̄ᵣ^R, ..., x̄₁^R⟩` (universal identity for all lists). -/
theorem rc_mergeList {comp : α → α} (hcomp : Function.Involutive comp) :
    ∀ (l : List (List α)), rc comp (mergeList l) = mergeList (l.reverse.map (rc comp))
  | [] => by simp
  | [x] => by simp
  | x :: y :: rest => by
    have ih := rc_mergeList hcomp (y :: rest)
    have hrev : ((x :: y :: rest).reverse.map (rc comp)) =
        ((y :: rest).reverse.map (rc comp)) ++ [rc comp x] := by
      simp
    rw [hrev]
    have htail : (y :: rest).reverse.map (rc comp) =
        rest.reverse.map (rc comp) ++ [rc comp y] := by
      simp
    rw [htail, List.append_assoc, List.singleton_append, mergeList_append_singleton,
      ← htail, ← ih, mergeList_cons_cons, rc_append, rc_pref hcomp]

/-- `pathOverlap` is invariant under reversing and taking reverse complements. -/
theorem pathOverlap_reverse_rc {comp : α → α} (hcomp : Function.Involutive comp) :
    ∀ (l : List (List α)),
      pathOverlap (l.reverse.map (rc comp)) = pathOverlap l := by
  intro l
  have h1 := mergeList_length_add_pathOverlap l
  have h2 := mergeList_length_add_pathOverlap (l.reverse.map (rc comp))
  rw [← rc_mergeList hcomp, rc_length] at h2
  have hsum : ((l.reverse.map (rc comp)).map List.length).sum = (l.map List.length).sum := by
    rw [List.map_map]
    have hfun : (List.length ∘ rc comp) = List.length := funext (rc_length comp)
    rw [hfun, List.map_reverse, List.sum_reverse]
  omega

/-- `pathOverlap` splits cleanly at a shared junction vertex. -/
theorem pathOverlap_append_cons :
    ∀ (l₁ : List (List α)) (x : List α) (l₂ : List (List α)),
      pathOverlap (l₁ ++ x :: l₂) = pathOverlap (l₁ ++ [x]) + pathOverlap (x :: l₂)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, x, l₂ => by
    have ih := pathOverlap_append_cons (b :: rest) x l₂
    simp only [List.cons_append, pathOverlap_cons_cons] at ih ⊢
    omega

/-- `pathOverlap` of a concatenation of two nonempty lists. -/
theorem pathOverlap_append {l₁ l₂ : List (List α)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    pathOverlap (l₁ ++ l₂) =
      pathOverlap l₁ + ov (l₁.getLast h₁) (l₂.head h₂) + pathOverlap l₂ := by
  match l₁, h₁, l₂, h₂ with
  | [a], _, b :: bs, _ => simp
  | a :: c :: cs, _, b :: bs, _ =>
    have hne : c :: cs ≠ [] := List.cons_ne_nil _ _
    have ih := pathOverlap_append hne (List.cons_ne_nil b bs)
    simp only [List.cons_append, pathOverlap_cons_cons, List.getLast_cons hne, List.head_cons]
      at ih ⊢
    omega

end Overlap

end

end Papers.arxiv_2601_15814
