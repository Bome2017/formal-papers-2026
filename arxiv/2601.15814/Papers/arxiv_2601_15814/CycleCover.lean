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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2601_15814.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# SCS-RC Problem, Optimal Superstrings, and Cycle Covers (`arXiv:2601.15814`)

Problem definitions, approximation ratios, optimal superstring representation, and distance/overlap
graph cycle covers for the Shortest Common Superstring problem with Reverse Complements (SCS-RC),
following Section 2 of Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for
the Shortest Common Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`,
`main.tex` lines 142–224).

## Main definitions

* `rcSet`, `rcClass`, `IsSubstringFree`, `IsValidInstance`: valid substring-free SCS-RC instances.
* `IsSuperstringRC`, `totalLen`, `optLen`, `lengthRatio`, `compressionRatio`,
  `IsLengthApprox`, `IsCompressionApprox`: SCS-RC objective and approximation ratios.
* `IsOrientedSelection`, `OccursAt`: oriented permutations and string occurrences.
* `cycleWeight`, `cycleOverlap`, `cycleFactor`, `cycleMerge`, `cycleClosedMerge`, `rcCycle`,
  `IsCycleCover`, `coverWeight`, `coverOverlap`, `optCycleCoverWeight`, `IsOptimalCycleCover`:
  cycles and optimal cycle covers `CYC(G_S)`.

## Main results

* `exists_orientedSelection_of_superstringRC`, `exists_optimal_superstring_mergeList`:
  every valid SCS-RC instance admits an optimal superstring of the form `⟨s_{i₁}', ..., s_{iₘ}'⟩`.
* `optCycleCoverWeight_le_optLen`: Equation (1), `w(CYC(G_S)) ≤ OPT(S)`.
-/

namespace Papers.arxiv_2601_15814

public section

section BasicProblem

variable {α : Type*}

/-- A set of strings `U` is substring-free if no string in `U` is a substring of another distinct
string in `U` (`main.tex` line 143). -/
def IsSubstringFree (U : Finset (List α)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x <:+: y → x = y

theorem isSubstringFree_iff {U : Finset (List α)} :
    IsSubstringFree U ↔ ∀ x ∈ U, ∀ y ∈ U, x <:+: y → x = y :=
  Iff.rfl

/-- An approximate solution (valid superstring) for the SCS-RC instance `S`
(`main.tex` lines 152–159): for each `s ∈ S`, either `s` or `s̄^R` is a substring of `w`. -/
def IsSuperstringRC (comp : α → α) (S : Finset (List α)) (w : List α) : Prop :=
  ∀ s ∈ S, s <:+: w ∨ rc comp s <:+: w

theorem isSuperstringRC_iff {comp : α → α} {S : Finset (List α)} {w : List α} :
    IsSuperstringRC comp S w ↔ ∀ s ∈ S, s <:+: w ∨ rc comp s <:+: w :=
  Iff.rfl

theorem isSuperstringRC_rc {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {w : List α} (hw : IsSuperstringRC comp S w) :
    IsSuperstringRC comp S (rc comp w) := by
  intro s hs
  rcases hw s hs with h | h
  · exact Or.inr ((rc_isInfix_iff hcomp).mpr h)
  · exact Or.inl (by simpa [rc_rc hcomp] using (rc_isInfix_iff hcomp).mpr h)

/-- Total string length `‖S‖ = ∑_{s ∈ S} |s|` (`main.tex` line 169). -/
def totalLen (S : Finset (List α)) : ℕ :=
  ∑ s ∈ S, s.length

theorem totalLen_eq (S : Finset (List α)) : totalLen S = ∑ s ∈ S, s.length := by
  unfold totalLen; rfl

/-- Every finite set of strings admits a valid SCS-RC superstring (e.g. their concatenation). -/
theorem exists_superstringRC (comp : α → α) (S : Finset (List α)) :
    ∃ n : ℕ, ∃ w : List α, IsSuperstringRC comp S w ∧ w.length = n := by
  refine ⟨S.toList.flatten.length, S.toList.flatten, ?_, rfl⟩
  intro s hs
  left
  have hmem : s ∈ S.toList := Finset.mem_toList.mpr hs
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨l₁.flatten, l₂.flatten, ?_⟩
  rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc]

/-- Optimal superstring length `OPT(S)` for the SCS-RC instance `S` (`main.tex` line 164). -/
noncomputable def optLen (comp : α → α) (S : Finset (List α)) : ℕ := by
  classical
  exact Nat.find (exists_superstringRC comp S)

/-- There exists an optimal superstring `w` attaining `|w| = OPT(S)`. -/
theorem exists_optimal_superstring (comp : α → α) (S : Finset (List α)) :
    ∃ w : List α, IsSuperstringRC comp S w ∧ w.length = optLen comp S := by
  classical
  exact Nat.find_spec (exists_superstringRC comp S)

/-- Any valid SCS-RC superstring has length at least `OPT(S)`. -/
theorem optLen_le_length {comp : α → α} {S : Finset (List α)} {w : List α}
    (hw : IsSuperstringRC comp S w) : optLen comp S ≤ w.length := by
  classical
  exact Nat.find_min' (exists_superstringRC comp S) ⟨w, hw, rfl⟩

/-- `OPT(S)` is monotone in `S`: if `S' ⊆ S` then `OPT(S') ≤ OPT(S)`. -/
theorem optLen_mono {comp : α → α} {S' S : Finset (List α)} (hsub : S' ⊆ S) :
    optLen comp S' ≤ optLen comp S := by
  obtain ⟨w, hw, hlen⟩ := exists_optimal_superstring comp S
  rw [← hlen]
  exact optLen_le_length (fun s hs ↦ hw s (hsub hs))

private theorem sum_map_toList {β : Type*} [AddCommMonoid β] (S : Finset (List α))
    (f : List α → β) : (S.toList.map f).sum = ∑ s ∈ S, f s := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- `OPT(S) ≤ ‖S‖`. -/
theorem optLen_le_totalLen (comp : α → α) (S : Finset (List α)) :
    optLen comp S ≤ totalLen S := by
  have hsup : IsSuperstringRC comp S S.toList.flatten := by
    intro s hs
    left
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (Finset.mem_toList.mpr hs)
    refine ⟨l₁.flatten, l₂.flatten, ?_⟩
    rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc]
  have hle := optLen_le_length hsup
  have hlen : S.toList.flatten.length = totalLen S := by
    rw [List.length_flatten, totalLen, sum_map_toList]
  omega

theorem optLen_empty (comp : α → α) : optLen comp ∅ = 0 := by
  have h0 : IsSuperstringRC comp ∅ [] := fun s hs ↦ nomatch hs
  exact Nat.eq_zero_of_le_zero (optLen_le_length h0)

/-- Length ratio `|w| / OPT(S)` (`main.tex` line 166). -/
noncomputable def lengthRatio (comp : α → α) (S : Finset (List α)) (w : List α) : ℝ :=
  (w.length : ℝ) / (optLen comp S : ℝ)

/-- Compression ratio `(‖S‖ - |w|) / (‖S‖ - OPT(S))` (`main.tex` line 168). -/
noncomputable def compressionRatio (comp : α → α) (S : Finset (List α)) (w : List α) : ℝ :=
  ((totalLen S : ℝ) - (w.length : ℝ)) / ((totalLen S : ℝ) - (optLen comp S : ℝ))

/-- Occurrence of `s` at starting index `pos` inside `w`. -/
structure OccursAt (s w : List α) (pos : ℕ) : Prop where
  /-- The occurrence lies within the bounds of `w`. -/
  le_length : pos + s.length ≤ w.length
  /-- The slice of `w` starting at `pos` of length `|s|` equals `s`. -/
  take_drop_eq : (w.drop pos).take s.length = s

theorem occursAt_iff_infix {s w : List α} :
    s <:+: w ↔ ∃ pos : ℕ, OccursAt s w pos := by
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, ⟨by simp, ?_⟩⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rintro ⟨pos, ⟨_, heq⟩⟩
    refine ⟨w.take pos, w.drop (pos + s.length), ?_⟩
    have h1 := List.take_append_drop pos w
    have h2 := List.take_append_drop s.length (w.drop pos)
    rw [heq, List.drop_drop] at h2
    rw [List.append_assoc, h2, h1]

end BasicProblem

section DecidableProblem

variable {α : Type*} [DecidableEq α]

/-- The closed reverse-complement set `S ∪ S̄^R` (`main.tex` line 142). -/
def rcSet (comp : α → α) (S : Finset (List α)) : Finset (List α) :=
  S ∪ S.image (rc comp)

theorem mem_rcSet_iff {comp : α → α} {S : Finset (List α)} {x : List α} :
    x ∈ rcSet comp S ↔ x ∈ S ∨ ∃ s ∈ S, rc comp s = x := by
  simp [rcSet]

/-- The orientation pair `{s, s̄^R}` of a string `s`. -/
def rcClass (comp : α → α) (s : List α) : Finset (List α) :=
  {s, rc comp s}

theorem mem_rcClass_iff {comp : α → α} {s x : List α} :
    x ∈ rcClass comp s ↔ x = s ∨ x = rc comp s := by
  simp [rcClass]

theorem rcClass_rc {comp : α → α} (hcomp : Function.Involutive comp) (s : List α) :
    rcClass comp (rc comp s) = rcClass comp s := by
  ext x
  simp [rcClass, rc_rc hcomp, or_comm]

theorem rcClass_eq_iff {comp : α → α} (hcomp : Function.Involutive comp) {s t : List α} :
    rcClass comp s = rcClass comp t ↔ s = t ∨ s = rc comp t := by
  constructor
  · intro h
    have hm : s ∈ rcClass comp t := by rw [← h]; simp [rcClass]
    exact mem_rcClass_iff.mp hm
  · rintro (rfl | rfl)
    · rfl
    · exact rcClass_rc hcomp t

theorem mem_rcSet_of_mem {comp : α → α} {S : Finset (List α)} {s : List α} (h : s ∈ S) :
    s ∈ rcSet comp S :=
  Finset.mem_union_left _ h

theorem rc_mem_rcSet_of_mem {comp : α → α} {S : Finset (List α)} {s : List α} (h : s ∈ S) :
    rc comp s ∈ rcSet comp S :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem rc_mem_rcSet_iff {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {x : List α} :
    rc comp x ∈ rcSet comp S ↔ x ∈ rcSet comp S := by
  simp only [rcSet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨s, hs, heq⟩)
    · exact Or.inr ⟨rc comp x, h, rc_rc hcomp x⟩
    · exact Or.inl (by rw [← rc_injective hcomp heq]; exact hs)
  · rintro (h | ⟨s, hs, heq⟩)
    · exact Or.inr ⟨x, h, rfl⟩
    · rw [← heq, rc_rc hcomp]; exact Or.inl hs

/-- Standing validity conditions on an SCS-RC input instance `S`:
every string is nonempty, `S ∪ S̄^R` is substring-free (`main.tex` line 143), and `S` contains no
duplicate reverse-complement pairs (`s, s̄^R ∈ S → s = s̄^R`). -/
structure IsValidInstance (comp : α → α) (S : Finset (List α)) : Prop where
  /-- Every string in `S` is nonempty. -/
  nonempty_mem : ∀ s ∈ S, s ≠ []
  /-- `S ∪ S̄^R` is substring-free. -/
  substringFree : IsSubstringFree (rcSet comp S)
  /-- `S` does not contain two distinct strings that are reverse complements of each other. -/
  rcDisjoint : ∀ s ∈ S, rc comp s ∈ S → s = rc comp s

theorem IsValidInstance.ne_nil_of_mem_rcSet {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) {x : List α} (hx : x ∈ rcSet comp S) : x ≠ [] := by
  simp only [rcSet, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with h | ⟨s, hs, rfl⟩
  · exact hS.nonempty_mem x h
  · exact (rc_ne_nil_iff comp s).mpr (hS.nonempty_mem s hs)

theorem IsValidInstance.rcClass_injOn {comp : α → α}
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    Set.InjOn (rcClass comp) (S : Set (List α)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hmem : s₁ ∈ rcClass comp s₂ := by
    rw [← heq]; simp [rcClass]
  simp only [rcClass, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | h
  · rfl
  · have hrc : rc comp s₂ ∈ S := h ▸ hs₁
    rw [h, (hS.rcDisjoint s₂ hs₂ hrc).symm]

theorem IsValidInstance.card_image_rcClass {comp : α → α}
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    (S.image (rcClass comp)).card = S.card :=
  Finset.card_image_of_injOn hS.rcClass_injOn

theorem optLen_pos {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) (hne : S.Nonempty) : 0 < optLen comp S := by
  obtain ⟨w, hw, hlen⟩ := exists_optimal_superstring comp S
  obtain ⟨s, hs⟩ := hne
  have hs_pos : 0 < s.length := List.length_pos_iff.mpr (hS.nonempty_mem s hs)
  rcases hw s hs with h | h
  · have := h.length_le; omega
  · have := h.length_le; rw [rc_length] at this; omega

theorem IsValidInstance.eq_of_infix {comp : α → α} {S : Finset (List α)}
    (hS : IsValidInstance comp S) {x y : List α}
    (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S) (hxy : x <:+: y) : x = y :=
  hS.substringFree x hx y hy hxy

/-- An algorithm `alg` is a `ρ`-approximation in length ratio for SCS-RC
(`main.tex` lines 163–176). -/
def IsLengthApprox (comp : α → α) (alg : Finset (List α) → List α) (ρ : ℝ) : Prop :=
  ∀ S : Finset (List α), IsValidInstance comp S →
    IsSuperstringRC comp S (alg S) ∧ ((alg S).length : ℝ) ≤ ρ * (optLen comp S : ℝ)

theorem isLengthApprox_iff {comp : α → α} {alg : Finset (List α) → List α} {ρ : ℝ} :
    IsLengthApprox comp alg ρ ↔
      ∀ S : Finset (List α), IsValidInstance comp S →
        IsSuperstringRC comp S (alg S) ∧ ((alg S).length : ℝ) ≤ ρ * (optLen comp S : ℝ) :=
  Iff.rfl

/-- An algorithm `alg` achieves compression ratio `δ` for SCS-RC
(`main.tex` lines 163–176, 430). -/
def IsCompressionApprox (comp : α → α) (alg : Finset (List α) → List α) (δ : ℝ) : Prop :=
  ∀ S : Finset (List α), IsValidInstance comp S →
    IsSuperstringRC comp S (alg S) ∧
    δ * ((totalLen S : ℝ) - (optLen comp S : ℝ)) ≤ (totalLen S : ℝ) - ((alg S).length : ℝ)

theorem isCompressionApprox_iff {comp : α → α} {alg : Finset (List α) → List α} {δ : ℝ} :
    IsCompressionApprox comp alg δ ↔
      ∀ S : Finset (List α), IsValidInstance comp S →
        IsSuperstringRC comp S (alg S) ∧
        δ * ((totalLen S : ℝ) - (optLen comp S : ℝ)) ≤
          (totalLen S : ℝ) - ((alg S).length : ℝ) :=
  Iff.rfl

/-! #### Oriented selections and optimal superstring structure -/

/-- A list `l` is an oriented selection of `S` if it selects exactly one of `s` or `s̄^R`
for each `s ∈ S` (without repetition). -/
structure IsOrientedSelection (comp : α → α) (S : Finset (List α)) (l : List (List α)) : Prop where
  /-- The selection has length `|S|`. -/
  length_eq : l.length = S.card
  /-- The orientation pairs `{x, x̄^R}` of elements in `l` are pairwise distinct. -/
  nodup_rcClass : (l.map (rcClass comp)).Nodup
  /-- Every selected string belongs to `S ∪ S̄^R`. -/
  mem_rcSet : ∀ x ∈ l, x ∈ rcSet comp S

theorem IsOrientedSelection.nodup {comp : α → α} {S : Finset (List α)} {l : List (List α)}
    (hl : IsOrientedSelection comp S l) : l.Nodup :=
  List.Nodup.of_map (rcClass comp) hl.nodup_rcClass

theorem IsOrientedSelection.toFinset_map_rcClass {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {l : List (List α)} (hl : IsOrientedSelection comp S l) :
    (l.map (rcClass comp)).toFinset = S.image (rcClass comp) := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rw [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have hmem := hl.mem_rcSet x hx
    simp only [rcSet, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with hs | ⟨s, hs, rfl⟩
    · exact Finset.mem_image_of_mem _ hs
    · rw [rcClass_rc hcomp]
      exact Finset.mem_image_of_mem _ hs
  · rw [List.toFinset_card_of_nodup hl.nodup_rcClass, List.length_map, hl.length_eq,
      hS.card_image_rcClass]

theorem IsOrientedSelection.mem_or_rc_mem {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {l : List (List α)} (hl : IsOrientedSelection comp S l) {s : List α} (hs : s ∈ S) :
    s ∈ l ∨ rc comp s ∈ l := by
  have hmem : rcClass comp s ∈ (l.map (rcClass comp)).toFinset := by
    rw [hl.toFinset_map_rcClass hcomp hS]
    exact Finset.mem_image_of_mem _ hs
  rw [List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨x, hxl, hxeq⟩ := hmem
  have hxmem : x ∈ rcClass comp s := by
    rw [← hxeq]; simp [rcClass]
  simp only [rcClass, Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with rfl | rfl
  · exact Or.inl hxl
  · exact Or.inr hxl

/-- The merge of any oriented selection of `S` is a valid SCS-RC superstring for `S`. -/
theorem IsOrientedSelection.isSuperstringRC_mergeList {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} (hS : IsValidInstance comp S)
    {l : List (List α)} (hl : IsOrientedSelection comp S l) :
    IsSuperstringRC comp S (mergeList l) := by
  intro s hs
  rcases hl.mem_or_rc_mem hcomp hS hs with h | h
  · exact Or.inl (mem_isInfix_mergeList h)
  · exact Or.inr (mem_isInfix_mergeList h)

/-- Sum of lengths of an oriented selection equals `‖S‖`. -/
theorem IsOrientedSelection.sum_length {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {l : List (List α)} (hl : IsOrientedSelection comp S l) :
    (l.map List.length).sum = totalLen S := by
  have hperm : (l.map (rcClass comp)).Perm (S.toList.map (rcClass comp)) := by
    refine (List.perm_ext_iff_of_nodup hl.nodup_rcClass ?_).mpr ?_
    · refine List.Nodup.map_on ?_ (Finset.nodup_toList S)
      intro a ha b hb hab
      exact hS.rcClass_injOn (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
    · intro c
      rw [← List.mem_toFinset, hl.toFinset_map_rcClass hcomp hS]
      simp [Finset.mem_toList]
  let clsLen : Finset (List α) → ℕ := fun c ↦ c.sup List.length
  have hcls : ∀ x : List α, clsLen (rcClass comp x) = x.length := by
    intro x
    simp [clsLen, rcClass, rc_length]
  have h1 : (l.map List.length).sum = ((l.map (rcClass comp)).map clsLen).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun x _ ↦ (hcls x).symm)
  have h2 : (S.toList.map List.length).sum = ((S.toList.map (rcClass comp)).map clsLen).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun x _ ↦ (hcls x).symm)
  rw [h1, (hperm.map clsLen).sum_eq, ← h2, totalLen, sum_map_toList]

/-- Reverse-complementing an oriented selection yields an oriented selection. -/
theorem IsOrientedSelection.reverse_rc {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} {l : List (List α)} (hl : IsOrientedSelection comp S l) :
    IsOrientedSelection comp S (l.reverse.map (rc comp)) := by
  refine ⟨by simp [hl.length_eq], ?_, ?_⟩
  · rw [List.map_map]
    have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
    rw [hfun, List.map_reverse, List.nodup_reverse]
    exact hl.nodup_rcClass
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (rc_mem_rcSet_iff hcomp).mpr (hl.mem_rcSet y (List.mem_reverse.mp hy))

/-- Key geometric step: if `s₁` occurs at `a₁`, `s₂` occurs at `a₂` with `a₁ < a₂`, and neither is
a substring of the other, then `a₁ + dist s₁ s₂ ≤ a₂` and `a₁ + |s₁| < a₂ + |s₂|`. -/
theorem occursAt_step_dist {s₁ s₂ w : List α} {a₁ a₂ : ℕ}
    (h₁ : OccursAt s₁ w a₁) (h₂ : OccursAt s₂ w a₂)
    (hlt : a₁ < a₂) (hn21 : ¬ s₂ <:+: s₁) :
    a₁ + dist s₁ s₂ ≤ a₂ ∧ a₁ + s₁.length < a₂ + s₂.length := by
  have hend : a₁ + s₁.length < a₂ + s₂.length := by
    by_contra hge
    push Not at hge
    apply hn21
    rw [occursAt_iff_infix]
    refine ⟨a₂ - a₁, ⟨by omega, ?_⟩⟩
    rw [← h₁.take_drop_eq, List.drop_take, List.take_take, Nat.min_eq_left (by omega),
      List.drop_drop]
    have hadd : a₁ + (a₂ - a₁) = a₂ := by omega
    rw [hadd, h₂.take_drop_eq]
  refine ⟨?_, hend⟩
  by_cases hdisj : a₁ + s₁.length ≤ a₂
  · have := dist_add_ov s₁ s₂
    omega
  · push Not at hdisj
    set k := a₁ + s₁.length - a₂
    have hk_lt_1 : k < s₁.length := by omega
    have hk_lt_2 : k < s₂.length := by omega
    have hmatch : s₁.drop (s₁.length - k) = s₂.take k := by
      have hl1 : s₁.drop (s₁.length - k) = ((w.drop a₁).take s₁.length).drop (s₁.length - k) := by
        rw [h₁.take_drop_eq]
      have hl2 : s₂.take k = ((w.drop a₂).take s₂.length).take k := by
        rw [h₂.take_drop_eq]
      rw [hl1, hl2, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
      have hidx : a₁ + (s₁.length - k) = a₂ := by omega
      have hsub : s₁.length - (s₁.length - k) = k := by omega
      rw [hidx, hsub]
    have hle := le_ov_of_drop_take hk_lt_1 hk_lt_2 hmatch
    have := dist_add_ov s₁ s₂
    omega

private theorem pathDist_append_pair (u : List (List α)) (x y : List α) :
    pathDist (u ++ [x, y]) = pathDist (u ++ [x]) + dist x y := by
  induction u with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, pathDist_cons_cons] at ih ⊢
      omega

/-- From any valid superstring `w` of a valid instance `S`, one obtains an oriented selection `l`
with `|⟨l⟩| ≤ |w|` and strictly increasing occurrence intervals in `w`. -/
theorem exists_orientedSelection_of_superstringRC {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {w : List α} (hw : IsSuperstringRC comp S w) :
    ∃ (l : List (List α)) (pos : List ℕ) (hlen : l.length = pos.length),
      IsOrientedSelection comp S l ∧
      (∀ i (hi : i < l.length), OccursAt l[i] w (pos[i]'(hlen ▸ hi))) ∧
      (∀ i j (hi : i < pos.length) (hj : j < pos.length), i < j → pos[i] < pos[j]) ∧
      (mergeList l).length ≤ w.length := by
  classical
  have hex : ∀ s ∈ S, ∃ p : List α × ℕ, (p.1 = s ∨ p.1 = rc comp s) ∧ OccursAt p.1 w p.2 := by
    intro s hs
    rcases hw s hs with h | h
    · obtain ⟨pos, hpos⟩ := occursAt_iff_infix.mp h
      exact ⟨(s, pos), Or.inl rfl, hpos⟩
    · obtain ⟨pos, hpos⟩ := occursAt_iff_infix.mp h
      exact ⟨(rc comp s, pos), Or.inr rfl, hpos⟩
  let pick : List α → List α × ℕ := fun s ↦
    if hs : s ∈ S then Classical.choose (hex s hs) else (s, 0)
  have hpick_spec : ∀ s ∈ S,
      ((pick s).1 = s ∨ (pick s).1 = rc comp s) ∧ OccursAt (pick s).1 w (pick s).2 := by
    intro s hs
    simp only [pick, hs, ↓reduceDIte]
    exact Classical.choose_spec (hex s hs)
  let pairs := (S.toList.map pick).mergeSort (fun p q ↦ decide (p.2 ≤ q.2))
  have hperm : pairs.Perm (S.toList.map pick) := List.mergeSort_perm _ _
  have hsorted : pairs.Pairwise (fun p q ↦ p.2 ≤ q.2) := by
    refine List.Pairwise.imp (fun {a b} h ↦ of_decide_eq_true h) ?_
    exact List.pairwise_mergeSort (le := fun p q : List α × ℕ ↦ decide (p.2 ≤ q.2))
      (fun a b c hab hbc ↦ by simp_all; omega)
      (fun a b ↦ by simp; omega)
      (S.toList.map pick)
  let l := pairs.map Prod.fst
  let pos := pairs.map Prod.snd
  have hl_pos_len : l.length = pos.length := by simp [l, pos]
  have hl_orient : IsOrientedSelection comp S l := by
    have hrc_map : (S.toList.map pick).map (fun p ↦ rcClass comp p.1) =
        S.toList.map (rcClass comp) := by
      rw [List.map_map]
      refine List.map_congr_left (fun s hs ↦ ?_)
      simp only [Function.comp_apply]
      rcases (hpick_spec s (Finset.mem_toList.mp hs)).1 with h | h
      · rw [h]
      · rw [h, rcClass_rc hcomp]
    have hperm_rc : (l.map (rcClass comp)).Perm (S.toList.map (rcClass comp)) := by
      rw [← hrc_map, show l.map (rcClass comp) = pairs.map (fun p ↦ rcClass comp p.1) by
        simp [l, List.map_map]]
      exact hperm.map (fun p ↦ rcClass comp p.1)
    refine ⟨?_, ?_, ?_⟩
    · simp [l, hperm.length_eq]
    · rw [hperm_rc.nodup_iff]
      refine List.Nodup.map_on ?_ (Finset.nodup_toList S)
      intro a ha b hb hab
      exact hS.rcClass_injOn (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hp' := hperm.subset hp
      rw [List.mem_map] at hp'
      obtain ⟨s, hs, rfl⟩ := hp'
      rcases (hpick_spec s (Finset.mem_toList.mp hs)).1 with h | h
      · rw [h]; exact mem_rcSet_of_mem (Finset.mem_toList.mp hs)
      · rw [h]; exact rc_mem_rcSet_of_mem (Finset.mem_toList.mp hs)
  have hocc : ∀ i (hi : i < l.length), OccursAt l[i] w (pos[i]'(hl_pos_len ▸ hi)) := by
    intro i hi
    have hip : i < pairs.length := by simpa [l] using hi
    have hmem : pairs[i] ∈ S.toList.map pick := hperm.subset (List.getElem_mem hip)
    rw [List.mem_map] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    have hsp := (hpick_spec s (Finset.mem_toList.mp hs)).2
    simpa [l, pos, hseq] using hsp
  have hstrict : ∀ i j (hi : i < pos.length) (hj : j < pos.length), i < j → pos[i] < pos[j] := by
    intro i j hi hj hij
    have hip : i < pairs.length := by simpa [pos] using hi
    have hjp : j < pairs.length := by simpa [pos] using hj
    have hle : pairs[i].2 ≤ pairs[j].2 := List.pairwise_iff_getElem.mp hsorted i j hip hjp hij
    have hne : pairs[i].2 ≠ pairs[j].2 := by
      intro heq
      have h1 := hocc i (by simpa [l] using hip)
      have h2 := hocc j (by simpa [l] using hjp)
      simp only [l, pos, List.getElem_map] at h1 h2
      have hdist : pairs[i].1 ≠ pairs[j].1 := by
        intro hfeq
        have hinj := List.nodup_iff_injective_getElem.mp hl_orient.nodup
        have hidx : (⟨i, by simpa [l] using hip⟩ : Fin l.length) =
            ⟨j, by simpa [l] using hjp⟩ := hinj (by simpa [l] using hfeq)
        have : i = j := congrArg Fin.val hidx
        omega
      have hmem1 : pairs[i].1 ∈ rcSet comp S :=
        hl_orient.mem_rcSet pairs[i].1 (List.mem_map.mpr ⟨pairs[i], List.getElem_mem hip, rfl⟩)
      have hmem2 : pairs[j].1 ∈ rcSet comp S :=
        hl_orient.mem_rcSet pairs[j].1 (List.mem_map.mpr ⟨pairs[j], List.getElem_mem hjp, rfl⟩)
      by_cases hlen : pairs[i].1.length ≤ pairs[j].1.length
      · have hpref : pairs[i].1 <+: pairs[j].1 := by
          refine ⟨pairs[j].1.drop pairs[i].1.length, ?_⟩
          have ht : pairs[j].1.take pairs[i].1.length = pairs[i].1 := by
            rw [← h2.take_drop_eq, List.take_take, Nat.min_eq_left hlen, ← heq, h1.take_drop_eq]
          conv_rhs => rw [← List.take_append_drop pairs[i].1.length pairs[j].1]
          rw [ht]
        exact hdist (hS.substringFree _ hmem1 _ hmem2 hpref.isInfix)
      · push Not at hlen
        have hpref : pairs[j].1 <+: pairs[i].1 := by
          refine ⟨pairs[i].1.drop pairs[j].1.length, ?_⟩
          have ht : pairs[i].1.take pairs[j].1.length = pairs[j].1 := by
            rw [← h1.take_drop_eq, List.take_take, Nat.min_eq_left (le_of_lt hlen), heq,
              h2.take_drop_eq]
          conv_rhs => rw [← List.take_append_drop pairs[j].1.length pairs[i].1]
          rw [ht]
        exact hdist (hS.substringFree _ hmem2 _ hmem1 hpref.isInfix).symm
    simp only [pos, List.getElem_map]
    omega
  have hlen_le : (mergeList l).length ≤ w.length := by
    by_cases hl_empty : l = []
    · rw [hl_empty]; simp
    · rw [mergeList_length_eq_pathDist l hl_empty]
      suffices htel : ∀ k (hk : k < l.length),
          pos[0]'(hl_pos_len ▸ Nat.zero_lt_of_lt hk) +
            pathDist (l.take (k + 1)) ≤ pos[k]'(hl_pos_len ▸ hk) by
        have hlast_lt : l.length - 1 < l.length :=
          Nat.sub_lt (List.length_pos_iff.mpr hl_empty) Nat.one_pos
        have ht := htel (l.length - 1) hlast_lt
        have htake : l.take (l.length - 1 + 1) = l := by
          rw [Nat.sub_add_cancel (List.length_pos_iff.mpr hl_empty), List.take_length]
        rw [htake] at ht
        have hocc_last := hocc (l.length - 1) hlast_lt
        have hgetlast : l.getLast hl_empty = l[l.length - 1]'hlast_lt :=
          List.getLast_eq_getElem hl_empty
        rw [hgetlast]
        have := hocc_last.le_length
        omega
      intro k
      induction k with
      | zero =>
        intro hk
        have htake1 : l.take 1 = [l[0]'hk] := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_succ_eq_append_getElem hk, List.take_zero,
            List.nil_append]
        rw [htake1, pathDist_singleton]
        omega
      | succ m ih =>
        intro hm
        have hm_lt : m < l.length := Nat.lt_of_succ_lt hm
        have ihm := ih hm_lt
        have htake_succ : l.take (m + 2) = l.take m ++ [l[m]'hm_lt, l[m + 1]'hm] := by
          rw [List.take_succ_eq_append_getElem hm, List.take_succ_eq_append_getElem hm_lt,
            List.append_assoc, List.singleton_append]
        have htake_m : l.take (m + 1) = l.take m ++ [l[m]'hm_lt] :=
          List.take_succ_eq_append_getElem hm_lt
        have hpd_step : pathDist (l.take (m + 2)) =
            pathDist (l.take (m + 1)) + dist (l[m]'hm_lt) (l[m + 1]'hm) := by
          rw [htake_succ, htake_m, pathDist_append_pair]
        have hstep := occursAt_step_dist (hocc m hm_lt) (hocc (m + 1) hm)
          (hstrict m (m + 1) (hl_pos_len ▸ hm_lt) (hl_pos_len ▸ hm) (Nat.lt_succ_self m))
          (fun hinf ↦ by
            have heq := hS.substringFree _ (hl_orient.mem_rcSet _ (List.getElem_mem hm))
              _ (hl_orient.mem_rcSet _ (List.getElem_mem hm_lt)) hinf
            have hinj := List.nodup_iff_injective_getElem.mp hl_orient.nodup
            have hidx : (⟨m + 1, hm⟩ : Fin l.length) = ⟨m, hm_lt⟩ := hinj heq
            have : m + 1 = m := congrArg Fin.val hidx
            omega)
        rw [hpd_step]
        omega
  exact ⟨l, pos, hl_pos_len, hl_orient, hocc, hstrict, hlen_le⟩

/-- Blum et al. / Yamano–Shibuya (`main.tex` lines 201–203): every valid SCS-RC instance admits
an optimal superstring of the form `⟨s_{i₁}', ..., s_{iₘ}'⟩`. -/
theorem exists_optimal_superstring_mergeList {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    ∃ l : List (List α),
      IsOrientedSelection comp S l ∧
      (mergeList l).length = optLen comp S := by
  obtain ⟨w, hw, hlen⟩ := exists_optimal_superstring comp S
  obtain ⟨l, _, _, hl, _, _, hle⟩ := exists_orientedSelection_of_superstringRC hcomp hS hw
  have hge : optLen comp S ≤ (mergeList l).length :=
    optLen_le_length (hl.isSuperstringRC_mergeList hcomp hS)
  exact ⟨l, hl, by omega⟩

/-! #### Cycles and cycle covers in `G_S` -/

/-- Weight `w(C)` of a cycle `C = [x₁, ..., xᵣ]` in `G_S` (`main.tex` lines 210–213):
`∑_{i=1}^r dist(xᵢ, xᵢ₊₁)` with `x_{r+1} = x₁`. -/
def cycleWeight : List (List α) → ℕ
  | [] => 0
  | x :: rest => pathDist (x :: rest) + dist ((x :: rest).getLast (List.cons_ne_nil _ _)) x

/-- Total overlap of a cycle `C = [x₁, ..., xᵣ]` in `G_S`:
`∑_{i=1}^r ov(xᵢ, xᵢ₊₁)` with `x_{r+1} = x₁`. -/
def cycleOverlap : List (List α) → ℕ
  | [] => 0
  | x :: rest => pathOverlap (x :: rest) + ov ((x :: rest).getLast (List.cons_ne_nil _ _)) x

/-- Helper for `cycleFactor`: concatenates `pref` along `l` closing back to `x`. -/
private def cycleFactorGo (x : List α) : List (List α) → List α
  | [] => []
  | [y] => pref y x
  | y :: z :: zs => pref y z ++ cycleFactorGo x (z :: zs)

/-- Concatenated prefixes `pref(x₁, x₂) ++ ... ++ pref(xᵣ, x₁)` around a cycle `C`. -/
def cycleFactor : List (List α) → List α
  | [] => []
  | x :: rest => cycleFactorGo x (x :: rest)

/-- The string `⟨x₁, ..., xᵣ⟩` associated with a cycle `C = [x₁, ..., xᵣ]`. -/
def cycleMerge (c : List (List α)) : List α :=
  mergeList c

theorem cycleMerge_eq (c : List (List α)) : cycleMerge c = mergeList c := by
  unfold cycleMerge; rfl

@[simp]
theorem cycleMerge_nil : cycleMerge ([] : List (List α)) = [] := by
  rw [cycleMerge_eq, mergeList_nil]

/-- The closed cycle string `⟨x₁, ..., xᵣ, x₁⟩` associated with a cycle `C = [x₁, ..., xᵣ]`. -/
def cycleClosedMerge : List (List α) → List α
  | [] => []
  | x :: rest => mergeList ((x :: rest) ++ [x])

@[simp]
theorem cycleClosedMerge_nil : cycleClosedMerge ([] : List (List α)) = [] := by
  unfold cycleClosedMerge; rfl

theorem cycleClosedMerge_cons (x : List α) (rest : List (List α)) :
    cycleClosedMerge (x :: rest) = mergeList ((x :: rest) ++ [x]) := by
  unfold cycleClosedMerge; rfl

@[simp]
theorem cycleWeight_nil : cycleWeight ([] : List (List α)) = 0 := by
  unfold cycleWeight; rfl

theorem cycleWeight_cons (x : List α) (rest : List (List α)) :
    cycleWeight (x :: rest) =
      pathDist (x :: rest) + dist ((x :: rest).getLast (List.cons_ne_nil _ _)) x := by
  unfold cycleWeight; rfl

@[simp]
theorem cycleOverlap_nil : cycleOverlap ([] : List (List α)) = 0 := by
  unfold cycleOverlap; rfl

theorem cycleOverlap_cons (x : List α) (rest : List (List α)) :
    cycleOverlap (x :: rest) =
      pathOverlap (x :: rest) + ov ((x :: rest).getLast (List.cons_ne_nil _ _)) x := by
  unfold cycleOverlap; rfl

theorem cycleFactor_length : ∀ c : List (List α), (cycleFactor c).length = cycleWeight c
  | [] => by unfold cycleFactor; simp
  | x :: rest => by
    unfold cycleFactor
    rw [cycleWeight_cons]
    suffices ∀ (l : List (List α)) (hl : l ≠ []),
        (cycleFactorGo x l).length = pathDist l + dist (l.getLast hl) x from
      this (x :: rest) (List.cons_ne_nil _ _)
    intro l
    induction l with
    | nil => intro hl; exact absurd rfl hl
    | cons y ys ih =>
      intro _
      cases ys with
      | nil => simp [cycleFactorGo]
      | cons z zs =>
        have hne : z :: zs ≠ [] := List.cons_ne_nil _ _
        simp only [cycleFactorGo, List.length_append, pref_length, pathDist_cons_cons,
          List.getLast_cons hne]
        rw [ih hne]
        omega

/-- `⟨x₁, ..., xᵣ, x₁⟩ = cycleFactor C ++ x₁` (`main.tex` line 323). -/
theorem cycleClosedMerge_eq_cycleFactor_append :
    ∀ (x : List α) (rest : List (List α)),
      cycleClosedMerge (x :: rest) = cycleFactor (x :: rest) ++ x := by
  intro x rest
  unfold cycleClosedMerge cycleFactor
  suffices ∀ (l : List (List α)) (_ : l ≠ []),
      mergeList (l ++ [x]) = cycleFactorGo x l ++ x from
    this (x :: rest) (List.cons_ne_nil _ _)
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    intro _
    cases ys with
    | nil => simp [cycleFactorGo]
    | cons z zs =>
      simp only [List.cons_append, mergeList_cons_cons, cycleFactorGo, List.append_assoc]
      have h := ih (List.cons_ne_nil z zs)
      simp only [List.cons_append] at h
      rw [h]

/-- `⟨x₁, ..., xᵣ⟩` is a prefix of `⟨x₁, ..., xᵣ, x₁⟩`, specifically
`cycleMerge C = cycleFactor C ++ ovStr (last C) (head C)`. -/
theorem cycleMerge_eq_cycleFactor_append_ovStr :
    ∀ (x : List α) (rest : List (List α)),
      cycleMerge (x :: rest) =
        cycleFactor (x :: rest) ++ ovStr ((x :: rest).getLast (List.cons_ne_nil _ _)) x := by
  intro x rest
  unfold cycleMerge cycleFactor
  suffices ∀ (l : List (List α)) (hl : l ≠ []),
      mergeList l = cycleFactorGo x l ++ ovStr (l.getLast hl) x from
    this (x :: rest) (List.cons_ne_nil _ _)
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    intro _
    cases ys with
    | nil => simp [cycleFactorGo, pref_append_ovStr]
    | cons z zs =>
      have hne : z :: zs ≠ [] := List.cons_ne_nil _ _
      simp only [mergeList_cons_cons, cycleFactorGo, List.getLast_cons hne, List.append_assoc]
      rw [ih hne]

/-- Length of `⟨x₁, ..., xᵣ⟩` equals `w(C) + ov(xᵣ, x₁)` (`main.tex` line 479). -/
theorem cycleMerge_length (x : List α) (rest : List (List α)) :
    (cycleMerge (x :: rest)).length =
      cycleWeight (x :: rest) + ov ((x :: rest).getLast (List.cons_ne_nil _ _)) x := by
  rw [cycleMerge_eq_cycleFactor_append_ovStr, List.length_append, cycleFactor_length, ovStr_length]

/-- Conservation identity on a cycle: `w(C) + ov(C) = ∑_{x ∈ C} |x|`. -/
theorem cycleWeight_add_cycleOverlap (c : List (List α)) :
    cycleWeight c + cycleOverlap c = (c.map List.length).sum := by
  cases c with
  | nil => simp
  | cons x rest =>
    have h1 := mergeList_length_add_pathOverlap (x :: rest)
    have h2 := cycleMerge_length x rest
    unfold cycleMerge at h2
    rw [cycleOverlap_cons]
    omega

/-- Weight of a nonempty cycle of nonempty strings is strictly positive. -/
theorem cycleWeight_pos {c : List (List α)} (hc : c ≠ []) (hne : ∀ s ∈ c, s ≠ []) :
    0 < cycleWeight c := by
  cases c with
  | nil => exact absurd rfl hc
  | cons x rest =>
    rw [cycleWeight_cons]
    have hlast_ne : (x :: rest).getLast (List.cons_ne_nil _ _) ≠ [] :=
      hne _ (List.getLast_mem (List.cons_ne_nil _ _))
    have hpos := dist_pos hlast_ne x
    omega

private theorem pathDist_append_singleton (a : List α) (as : List (List α)) (x : List α) :
    pathDist ((a :: as) ++ [x]) =
      pathDist (a :: as) + dist ((a :: as).getLast (List.cons_ne_nil _ _)) x := by
  induction as generalizing a with
  | nil => simp
  | cons b bs ih =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
    simp only [List.cons_append, pathDist_cons_cons, List.getLast_cons hne]
    have h := ih b
    simp only [List.cons_append] at h
    rw [h]
    omega

/-- `cycleClosedMerge c` decomposes as the first edge prefix followed by `cycleMerge (c.rotate 1)`
for every nonempty cycle `c` (handling both 1-cycles and multi-vertex cycles uniformly). -/
theorem cycleClosedMerge_eq_pref_append_cycleMerge_rotate_one :
    ∀ (x : List α) (rest : List (List α)),
      cycleClosedMerge (x :: rest) =
        pref x (((x :: rest).rotate 1).head (by simp)) ++ cycleMerge ((x :: rest).rotate 1)
  | x, [] => by
    simp [cycleClosedMerge, cycleMerge]
  | x, y :: ys => by
    simp [cycleClosedMerge, cycleMerge]

private theorem cycleFactorGo_append_singleton (a x : List α) :
    ∀ (l : List (List α)), l ≠ [] →
      cycleFactorGo a (l ++ [x]) = cycleFactorGo x l ++ pref x a
  | [], hl => absurd rfl hl
  | [y], _ => by simp [cycleFactorGo]
  | y :: z :: zs, _ => by
    have ih := cycleFactorGo_append_singleton a x (z :: zs) (List.cons_ne_nil _ _)
    simp only [List.cons_append, cycleFactorGo, List.append_assoc] at ih ⊢
    rw [ih]

/-- `cycleFactor` undergoes a cyclic shift by `dist x (second)` under `List.rotate 1`. -/
theorem cycleFactor_rotate_one_split (x : List α) (rest : List (List α)) :
    ∃ mid : List α,
      cycleFactor (x :: rest) = pref x (((x :: rest).rotate 1).head (by simp)) ++ mid ∧
      cycleFactor ((x :: rest).rotate 1) =
        mid ++ pref x (((x :: rest).rotate 1).head (by simp)) := by
  cases rest with
  | nil =>
    refine ⟨[], ?_, ?_⟩ <;> simp [cycleFactor, cycleFactorGo]
  | cons y ys =>
    refine ⟨cycleFactorGo x (y :: ys), ?_, ?_⟩
    · simp [cycleFactor, cycleFactorGo]
    · simp only [List.rotate_cons_succ, List.rotate_zero, List.head_append_of_ne_nil
        (List.cons_ne_nil y ys), List.head_cons]
      have h := cycleFactorGo_append_singleton y x (y :: ys) (List.cons_ne_nil _ _)
      simpa only [cycleFactor, List.cons_append] using h

/-- `cycleWeight` is invariant under a single cyclic shift `x :: rest ↦ rest ++ [x]`. -/
theorem cycleWeight_rotate_one (x : List α) (rest : List (List α)) :
    cycleWeight (rest ++ [x]) = cycleWeight (x :: rest) := by
  cases rest with
  | nil => simp
  | cons y ys =>
    have hlast : ((y :: ys) ++ [x]).getLast (List.cons_ne_nil _ _) = x := by simp
    simp only [List.cons_append] at hlast ⊢
    rw [cycleWeight_cons, cycleWeight_cons, hlast, pathDist_cons_cons,
      List.getLast_cons (List.cons_ne_nil y ys)]
    have hpd := pathDist_append_singleton y ys x
    simp only [List.cons_append] at hpd
    rw [hpd]
    omega

/-- `cycleWeight` is invariant under arbitrary cyclic rotation `List.rotate`. -/
theorem cycleWeight_rotate (c : List (List α)) (k : ℕ) :
    cycleWeight (c.rotate k) = cycleWeight c := by
  induction k generalizing c with
  | zero => simp
  | succ n ih =>
    cases c with
    | nil => simp
    | cons x rest =>
      rw [List.rotate_cons_succ, ih, cycleWeight_rotate_one]

/-- Reverse complement of a cycle `C = [x₁, ..., xᵣ]` is `[x̄ᵣ^R, ..., x̄₁^R]`. -/
def rcCycle (comp : α → α) (c : List (List α)) : List (List α) :=
  c.reverse.map (rc comp)

omit [DecidableEq α] in
theorem rcCycle_eq (comp : α → α) (c : List (List α)) :
    rcCycle comp c = c.reverse.map (rc comp) := by
  unfold rcCycle; rfl

omit [DecidableEq α] in
theorem rcCycle_ne_nil_iff (comp : α → α) (c : List (List α)) :
    rcCycle comp c ≠ [] ↔ c ≠ [] := by
  simp [rcCycle]

omit [DecidableEq α] in
theorem rcCycle_rotate (comp : α → α) (c : List (List α)) (k : ℕ) :
    ∃ m : ℕ, rcCycle comp (c.rotate k) = (rcCycle comp c).rotate m := by
  by_cases hc : c = []
  · subst hc; exact ⟨0, by simp [rcCycle]⟩
  · refine ⟨c.length - k % c.length, ?_⟩
    unfold rcCycle
    rw [List.rotate_eq_drop_append_take_mod, List.reverse_append, List.map_append]
    have hrev_len : (c.reverse.map (rc comp)).length = c.length := by simp
    rw [List.rotate_eq_drop_append_take_mod, hrev_len]
    have hlt : k % c.length < c.length := Nat.mod_lt k (List.length_pos_iff.mpr hc)
    by_cases hk0 : k % c.length = 0
    · simp [hk0]
    · have hmod_sub : (c.length - k % c.length) % c.length = c.length - k % c.length :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod_sub]
      have hsub : c.length - (c.length - k % c.length) = k % c.length := by omega
      have hd : (c.reverse.map (rc comp)).drop (c.length - k % c.length) =
          (c.take (k % c.length)).reverse.map (rc comp) := by
        rw [← List.map_drop, List.drop_reverse, hsub]
      have ht : (c.reverse.map (rc comp)).take (c.length - k % c.length) =
          (c.drop (k % c.length)).reverse.map (rc comp) := by
        rw [← List.map_take, List.take_reverse, hsub]
      rw [hd, ht]

/-- `cycleOverlap` is invariant under reverse-complementing a cycle. -/
theorem cycleOverlap_rcCycle {comp : α → α} (hcomp : Function.Involutive comp)
    (c : List (List α)) :
    cycleOverlap (rcCycle comp c) = cycleOverlap c := by
  cases c with
  | nil => simp [rcCycle]
  | cons x rest =>
    have hne : rcCycle comp (x :: rest) ≠ [] := by simp [rcCycle]
    have hrev := pathOverlap_reverse_rc hcomp (x :: rest)
    cases hrc : rcCycle comp (x :: rest) with
    | nil => exact absurd hrc hne
    | cons a as =>
      rw [cycleOverlap_cons, cycleOverlap_cons]
      have hrc' : (x :: rest).reverse.map (rc comp) = a :: as := hrc
      have ha : a = rc comp ((x :: rest).getLast (List.cons_ne_nil _ _)) := by
        have := congrArg List.head? hrc'
        rw [List.head?_map, List.head?_reverse,
          List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil x rest)] at this
        simpa using this.symm
      have hlast' : (a :: as).getLast (List.cons_ne_nil _ _) = rc comp x := by
        have := congrArg List.getLast? hrc'
        rw [List.getLast?_map, List.getLast?_reverse,
          List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a as)] at this
        simpa using this.symm
      have hpo : pathOverlap (a :: as) = pathOverlap (x :: rest) := by
        rw [← hrc', hrev]
      rw [hpo, hlast', ha, ov_rc hcomp]

/-- `cycleWeight` is invariant under reverse-complementing a cycle. -/
theorem cycleWeight_rcCycle {comp : α → α} (hcomp : Function.Involutive comp)
    (c : List (List α)) :
    cycleWeight (rcCycle comp c) = cycleWeight c := by
  have h1 := cycleWeight_add_cycleOverlap c
  have h2 := cycleWeight_add_cycleOverlap (rcCycle comp c)
  rw [cycleOverlap_rcCycle hcomp] at h2
  have hsum : ((rcCycle comp c).map List.length).sum = (c.map List.length).sum := by
    unfold rcCycle
    rw [List.map_map]
    have hfun : (List.length ∘ rc comp) = List.length := funext (rc_length comp)
    rw [hfun, List.map_reverse, List.sum_reverse]
  omega

/-- A cycle cover of `G_S` (`main.tex` lines 214–215): a list of nonempty cycles whose vertices
select exactly one of `s` or `s̄^R` for each `s ∈ S`. -/
structure IsCycleCover (comp : α → α) (S : Finset (List α))
    (C : List (List (List α))) : Prop where
  /-- Every cycle in the cover is nonempty. -/
  nonempty_cycles : ∀ c ∈ C, c ≠ []
  /-- The flattened vertex list selects exactly one orientation per input string. -/
  oriented : IsOrientedSelection comp S C.flatten

/-- Total weight `w(C)` of a cycle cover `C`. -/
def coverWeight (C : List (List (List α))) : ℕ :=
  (C.map cycleWeight).sum

@[simp]
theorem coverWeight_nil : coverWeight ([] : List (List (List α))) = 0 := by
  simp [coverWeight]

@[simp]
theorem coverWeight_cons (c : List (List α)) (cs : List (List (List α))) :
    coverWeight (c :: cs) = cycleWeight c + coverWeight cs := by
  simp [coverWeight]

@[simp]
theorem coverWeight_append (C₁ C₂ : List (List (List α))) :
    coverWeight (C₁ ++ C₂) = coverWeight C₁ + coverWeight C₂ := by
  simp [coverWeight]

/-- Total overlap of a cycle cover `C`. -/
def coverOverlap (C : List (List (List α))) : ℕ :=
  (C.map cycleOverlap).sum

@[simp]
theorem coverOverlap_nil : coverOverlap ([] : List (List (List α))) = 0 := by
  simp [coverOverlap]

@[simp]
theorem coverOverlap_cons (c : List (List α)) (cs : List (List (List α))) :
    coverOverlap (c :: cs) = cycleOverlap c + coverOverlap cs := by
  simp [coverOverlap]

@[simp]
theorem coverOverlap_append (C₁ C₂ : List (List (List α))) :
    coverOverlap (C₁ ++ C₂) = coverOverlap C₁ + coverOverlap C₂ := by
  simp [coverOverlap]

/-- Conservation identity for a cycle cover: `w(C) + ov(C) = ‖S‖`. -/
theorem coverWeight_add_coverOverlap {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C) :
    coverWeight C + coverOverlap C = totalLen S := by
  have hsum : coverWeight C + coverOverlap C = (C.flatten.map List.length).sum := by
    unfold coverWeight coverOverlap
    clear hC
    induction C with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
      have hc := cycleWeight_add_cycleOverlap c
      omega
  rw [hsum, hC.oriented.sum_length hcomp hS]

omit [DecidableEq α] in
private theorem flatten_map_singleton (l : List (List α)) :
    (l.map (fun s ↦ [s])).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Every valid SCS-RC instance admits a cycle cover (e.g. one 1-cycle per string in `S`). -/
theorem exists_cycleCover (comp : α → α)
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    ∃ n : ℕ, ∃ C : List (List (List α)), IsCycleCover comp S C ∧ coverWeight C = n := by
  let C := S.toList.map (fun s ↦ [s])
  refine ⟨coverWeight C, C, ?_, rfl⟩
  have hflat : C.flatten = S.toList := flatten_map_singleton S.toList
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rw [List.mem_map] at hc
    obtain ⟨s, _, rfl⟩ := hc
    exact List.cons_ne_nil _ _
  · rw [hflat]
    refine ⟨by simp, ?_, fun x hx ↦ mem_rcSet_of_mem (Finset.mem_toList.mp hx)⟩
    refine List.Nodup.map_on ?_ (Finset.nodup_toList S)
    intro a ha b hb hab
    exact hS.rcClass_injOn (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab

/-- Optimal cycle cover weight `w(CYC(G_S))` (`main.tex` line 217). -/
noncomputable def optCycleCoverWeight (comp : α → α) (S : Finset (List α)) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ C : List (List (List α)), IsCycleCover comp S C ∧ coverWeight C = n then
    Nat.find h
  else 0

/-- A cycle cover `C` is optimal (`C = CYC(G_S)`) if it is a cycle cover of minimum total weight
(`main.tex` lines 216–217). -/
structure IsOptimalCycleCover (comp : α → α) (S : Finset (List α))
    (C : List (List (List α))) : Prop where
  /-- `C` is a valid cycle cover of `G_S`. -/
  isCover : IsCycleCover comp S C
  /-- `C` has minimum total weight among all cycle covers of `G_S`. -/
  min_weight : ∀ C', IsCycleCover comp S C' → coverWeight C ≤ coverWeight C'

theorem optCycleCoverWeight_le {comp : α → α}
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C) :
    optCycleCoverWeight comp S ≤ coverWeight C := by
  classical
  have hex := exists_cycleCover comp hS
  unfold optCycleCoverWeight
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨C, hC, rfl⟩

theorem IsOptimalCycleCover.weight_eq {comp : α → α}
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C) :
    coverWeight C = optCycleCoverWeight comp S := by
  classical
  have hex := exists_cycleCover comp hS
  apply le_antisymm
  · unfold optCycleCoverWeight
    simp only [hex, ↓reduceDIte]
    obtain ⟨C', hC', hlen'⟩ := Nat.find_spec hex
    rw [← hlen']
    exact hC.min_weight C' hC'
  · exact optCycleCoverWeight_le hS hC.isCover

/-- Equation (1) (`main.tex` line 222): `w(CYC(G_S)) ≤ OPT(S)`. -/
theorem optCycleCoverWeight_le_optLen {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S) :
    optCycleCoverWeight comp S ≤ optLen comp S := by
  obtain ⟨l, hl, hlen⟩ := exists_optimal_superstring_mergeList hcomp hS
  cases l with
  | nil =>
    have hcov : IsCycleCover comp S [] := ⟨(fun _ h ↦ nomatch h), by simpa using hl⟩
    have hle := optCycleCoverWeight_le hS hcov
    have h0 : coverWeight ([] : List (List (List α))) = 0 := coverWeight_nil
    omega
  | cons x rest =>
    have hcov : IsCycleCover comp S [x :: rest] := by
      refine ⟨fun c hc ↦ ?_, by simpa using hl⟩
      simp only [List.mem_singleton] at hc
      rw [hc]; exact List.cons_ne_nil _ _
    have hle := optCycleCoverWeight_le hS hcov
    have hw : coverWeight [x :: rest] ≤ (mergeList (x :: rest)).length := by
      simp only [coverWeight_cons, coverWeight_nil, Nat.add_zero]
      have hm := cycleMerge_length x rest
      rw [cycleMerge_eq] at hm
      omega
    omega

end DecidableProblem

end

end Papers.arxiv_2601_15814
