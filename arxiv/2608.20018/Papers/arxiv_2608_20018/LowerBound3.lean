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

public import Papers.arxiv_2608_20018.Greedy
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Lower Bound for Length-3 Strings (`ρ₃ ≥ 9/5`)

This file formalizes Section 4 of Chukhin, Kulikov, Mihajlin, and Smal (`arXiv:2608.20018`),
proving Theorem 4.1 (`thm:lower_3`): the greedy approximation ratio on length-3 strings satisfies
`ρ₃ ≥ 9 / 5`.

## Main definitions

* `Sym3 t`: the finite alphabet `{A, B, X₀, …, X_{t-1}}`.
* `optWord3 t`: the superstring `AB [X₀ A X₀ A B] … [X_{t-1} A X_{t-1} A B]` of length `5t + 2`.
* `inst3 t`: the 3-spectrum of `optWord3 t`, consisting of `5t` distinct 3-strings.

## Main results

* `approxRatio_three_ge`: Theorem 4.1 (`thm:lower_3`), `(9 : ℝ) / 5 ≤ approxRatio 3`.

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 4.
-/

namespace Papers.arxiv_2608_20018

public section

/-- Alphabet `{A, B, X₀, …, X_{t-1}}` used in the `ρ₃ ≥ 9/5` lower-bound construction. -/
inductive Sym3 (t : ℕ) : Type
  | A
  | B
  | X (i : Fin t)
  deriving DecidableEq

instance instFiniteSym3 (t : ℕ) : Finite (Sym3 t) := by
  refine Finite.of_surjective (f := fun o : Option (Option (Fin t)) ↦
    match o with
    | none => Sym3.A
    | some none => Sym3.B
    | some (some i) => Sym3.X i) ?_
  intro x
  cases x with
  | A => exact ⟨none, rfl⟩
  | B => exact ⟨some none, rfl⟩
  | X i => exact ⟨some (some i), rfl⟩

/-- The block `[X_i, A, X_i, A, B]` iterated in the optimal length-3 superstring. -/
def block3 {t : ℕ} (i : Fin t) : List (Sym3 t) :=
  [.X i, .A, .X i, .A, .B]

/-- The superstring `AB [X₀ A X₀ A B] … [X_{t-1} A X_{t-1} A B]` of length `5t + 2`. -/
def optWord3 (t : ℕ) : List (Sym3 t) :=
  [.A, .B] ++ (List.finRange t).flatMap block3

/-- The five 3-strings associated with block `i : Fin t`. -/
private def s3_1 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.A, .B, .X i]
private def s3_2 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.B, .X i, .A]
private def s3_3 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.X i, .A, .X i]
private def s3_4 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.A, .X i, .A]
private def s3_5 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.X i, .A, .B]

/-- The 5-element block of 3-strings for index `i`. -/
private def blockStrings3 {t : ℕ} (i : Fin t) : Finset (List (Sym3 t)) :=
  {s3_1 i, s3_2 i, s3_3 i, s3_4 i, s3_5 i}

/-- The length-4 and length-5 merged strings produced by `GREEDY` on block `i`. -/
private def u3 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.A, .X i, .A, .X i]
private def v3 {t : ℕ} (i : Fin t) : List (Sym3 t) := [.B, .X i, .A, .B, .X i]

/-- The 3-SCS instance `S_t = Spec₃(optWord3 t)`. -/
def inst3 (t : ℕ) : Finset (List (Sym3 t)) :=
  spectrum 3 (optWord3 t)

private def optWord3List {t : ℕ} (L : List (Fin t)) : List (Sym3 t) :=
  [.A, .B] ++ L.flatMap block3

private theorem optWord3List_length {t : ℕ} (L : List (Fin t)) :
    (optWord3List L).length = 5 * L.length + 2 := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
    simp only [optWord3List, List.flatMap_cons, List.length_append, block3, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem optWord3List_suffix_AB {t : ℕ} (L : List (Fin t)) :
    ∃ p : List (Sym3 t), optWord3List L = p ++ [.A, .B] := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨[], rfl⟩
  | append_singleton rest i _ =>
    refine ⟨[.A, .B] ++ rest.flatMap block3 ++ [.X i, .A, .X i], ?_⟩
    simp [optWord3List, List.flatMap_append, block3, List.append_assoc]

private theorem spectrum_three_append_block {t : ℕ} (p : List (Sym3 t)) (i : Fin t) :
    spectrum 3 ((p ++ [Sym3.A, Sym3.B]) ++ block3 i) =
      spectrum 3 (p ++ [Sym3.A, Sym3.B]) ∪ blockStrings3 i := by
  ext x
  simp only [Finset.mem_union, mem_spectrum_iff, blockStrings3, Finset.mem_insert,
    Finset.mem_singleton]
  have hlen1 : (p ++ [Sym3.A, Sym3.B]).length = p.length + 2 := by simp
  have hlen2 : ((p ++ [Sym3.A, Sym3.B]) ++ block3 i).length = p.length + 7 := by
    simp [block3]
  have hrew : (p ++ [Sym3.A, Sym3.B]) ++ block3 i =
      p ++ [Sym3.A, Sym3.B, .X i, .A, .X i, .A, .B] := by
    simp [block3, List.append_assoc]
  constructor
  · rintro ⟨hxlen, hinf⟩
    obtain ⟨j, hj, rfl⟩ := (isInfix_iff_exists_substr hxlen).mp hinf
    rw [hlen2] at hj
    by_cases hjp : j < p.length
    · left
      refine ⟨substr_length (by rw [hlen2]; omega), ?_⟩
      have hdrop : substr 3 ((p ++ [Sym3.A, Sym3.B]) ++ block3 i) j =
          substr 3 (p ++ [Sym3.A, Sym3.B]) j := by
        rw [substr_eq_take_drop, substr_eq_take_drop,
          List.drop_append_of_le_length (by rw [hlen1]; omega),
          List.take_append_of_le_length (by rw [List.length_drop, hlen1]; omega)]
      rw [hdrop]
      exact substr_isInfix 3 (p ++ [Sym3.A, Sym3.B]) j
    · right
      have hcases : j = p.length ∨ j = p.length + 1 ∨ j = p.length + 2 ∨
          j = p.length + 3 ∨ j = p.length + 4 := by omega
      rw [hrew, substr_eq_take_drop]
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · left
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp [s3_1]
      · right; left
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp [s3_2]
      · right; right; left
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp [s3_3]
      · right; right; right; left
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp [s3_4]
      · right; right; right; right
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp [s3_5]
  · intro h
    rcases h with ⟨hxlen, hinf⟩ | hmem
    · exact ⟨hxlen, hinf.trans (List.prefix_append _ _).isInfix⟩
    · rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, ⟨p, [.A, .X i, .A, .B], by simp [hrew, s3_1]⟩⟩
      · exact ⟨rfl, ⟨p ++ [.A], [.X i, .A, .B], by simp [hrew, s3_2]⟩⟩
      · exact ⟨rfl, ⟨p ++ [.A, .B], [.A, .B], by simp [hrew, s3_3]⟩⟩
      · exact ⟨rfl, ⟨p ++ [.A, .B, .X i], [.B], by simp [hrew, s3_4]⟩⟩
      · exact ⟨rfl, ⟨p ++ [.A, .B, .X i, .A], [], by simp [hrew, s3_5]⟩⟩

private theorem spectrum_optWord3List {t : ℕ} (L : List (Fin t)) :
    spectrum 3 (optWord3List L) = L.toFinset.biUnion blockStrings3 := by
  induction L using List.reverseRecOn with
  | nil =>
    ext x
    simp only [optWord3List, List.flatMap_nil, List.append_nil, mem_spectrum_iff,
      List.toFinset_nil, Finset.biUnion_empty, Finset.notMem_empty, iff_false, not_and]
    intro hxlen hinf
    have hle := hinf.length_le
    simp [hxlen] at hle
  | append_singleton rest i ih =>
    have hsplit : optWord3List (rest ++ [i]) = optWord3List rest ++ block3 i := by
      simp [optWord3List, List.flatMap_append]
    obtain ⟨p, hp⟩ := optWord3List_suffix_AB rest
    rw [hsplit, hp, spectrum_three_append_block, ← hp, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro (⟨a, ha, hxa⟩ | hxi)
      · exact ⟨a, Or.inl ha, hxa⟩
      · exact ⟨i, Or.inr rfl, hxi⟩
    · rintro ⟨a, ha | rfl, hxa⟩
      · exact Or.inl ⟨a, ha, hxa⟩
      · exact Or.inr hxa

/-- Explicit length of `optWord3 t`. -/
theorem optWord3_length (t : ℕ) : (optWord3 t).length = 5 * t + 2 := by
  change (optWord3List (List.finRange t)).length = 5 * t + 2
  rw [optWord3List_length, List.length_finRange]

/-- Explicit decomposition of `inst3 t` into `t` blocks of five 3-strings. -/
private theorem inst3_eq_biUnion (t : ℕ) :
    inst3 t = (Finset.univ : Finset (Fin t)).biUnion blockStrings3 := by
  change spectrum 3 (optWord3List (List.finRange t)) = _
  rw [spectrum_optWord3List]
  congr 1
  ext i
  simp

/-- `inst3 t` is a valid `3`-SCS instance for every `t ≥ 1`. -/
theorem isKInstance_inst3 {t : ℕ} (ht : 1 ≤ t) : IsKInstance 3 (inst3 t) := by
  rw [isKInstance_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨s3_1 ⟨0, by omega⟩, ?_⟩
    rw [inst3_eq_biUnion]
    exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [blockStrings3]⟩
  · intro s hs
    exact (mem_spectrum_iff.mp hs).1

/-- `optWord3 t` is a common superstring of `inst3 t`, hence `optLen (inst3 t) ≤ 5t + 2`. -/
theorem optLen_inst3_le (t : ℕ) : optLen (inst3 t) ≤ 5 * t + 2 := by
  have hsup : IsCommonSuperstring (inst3 t) (optWord3 t) := by
    rw [isCommonSuperstring_iff]
    intro s hs
    exact (mem_spectrum_iff.mp hs).2
  exact (optLen_le_of_isCommonSuperstring hsup).trans (optWord3_length t).le

/-! ### Overlap and disjointness facts for the length-3 construction -/

private theorem mem_s3_contains_X {t : ℕ} {i j : Fin t} {s : List (Sym3 t)}
    (hs : s ∈ blockStrings3 i) (hx : Sym3.X j ∈ s) : j = i := by
  simp only [blockStrings3, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp only [s3_1, s3_2, s3_3, s3_4, s3_5, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, Sym3.X.injEq] at hx
  · exact hx
  · exact hx
  · exact hx.elim id id
  · exact hx
  · exact hx

private theorem s3_has_X {t : ℕ} {i : Fin t} {s : List (Sym3 t)} (hs : s ∈ blockStrings3 i) :
    Sym3.X i ∈ s := by
  simp only [blockStrings3, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp [s3_1, s3_2, s3_3, s3_4, s3_5]

private theorem blockStrings3_disjoint {t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    Disjoint (blockStrings3 i) (blockStrings3 j) := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  exact hij (mem_s3_contains_X hsj (s3_has_X hsi))

private theorem u3_length {t : ℕ} (i : Fin t) : (u3 i).length = 4 := rfl
private theorem v3_length {t : ℕ} (i : Fin t) : (v3 i).length = 5 := rfl

private theorem overlap_s4_s3 {t : ℕ} (i : Fin t) : overlap (s3_4 i) (s3_3 i) = 2 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hov := hasOverlap_overlap (s3_4 i) (s3_3 i)
    rw [hasOverlap_iff] at hov
    have hw3 : overlap (s3_4 i) (s3_3 i) = 3 := by
      have : (s3_4 i).length = 3 := rfl
      omega
    rw [hw3] at hov
    have hcontra := hov.2.2
    simp [s3_4, s3_3] at hcontra
  · exact le_overlap_of_hasOverlap
      ((hasOverlap_iff _ _ _).mpr ⟨by simp [s3_4], by simp [s3_3], rfl⟩)

private theorem overlapMerge_s4_s3 {t : ℕ} (i : Fin t) :
    overlapMerge (s3_4 i) (s3_3 i) = u3 i := by
  rw [overlapMerge_eq_append_drop, overlap_s4_s3]
  rfl

private theorem overlap_s2_s5 {t : ℕ} (i : Fin t) : overlap (s3_2 i) (s3_5 i) = 2 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hov := hasOverlap_overlap (s3_2 i) (s3_5 i)
    rw [hasOverlap_iff] at hov
    have hw3 : overlap (s3_2 i) (s3_5 i) = 3 := by
      have : (s3_2 i).length = 3 := rfl
      omega
    rw [hw3] at hov
    have hcontra := hov.2.2
    simp [s3_2, s3_5] at hcontra
  · exact le_overlap_of_hasOverlap
      ((hasOverlap_iff _ _ _).mpr ⟨by simp [s3_2], by simp [s3_5], rfl⟩)

private theorem overlap_s5_s1 {t : ℕ} (i : Fin t) : overlap (s3_5 i) (s3_1 i) = 2 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hov := hasOverlap_overlap (s3_5 i) (s3_1 i)
    rw [hasOverlap_iff] at hov
    have hw3 : overlap (s3_5 i) (s3_1 i) = 3 := by
      have : (s3_5 i).length = 3 := rfl
      omega
    rw [hw3] at hov
    have hcontra := hov.2.2
    simp [s3_5, s3_1] at hcontra
  · exact le_overlap_of_hasOverlap
      ((hasOverlap_iff _ _ _).mpr ⟨by simp [s3_5], by simp [s3_1], rfl⟩)

private theorem overlap_s2_s5_merge_s1 {t : ℕ} (i : Fin t) :
    overlap (overlapMerge (s3_2 i) (s3_5 i)) (s3_1 i) = 2 := by
  have hm : overlapMerge (s3_2 i) (s3_5 i) = [.B, .X i, .A, .B] := by
    rw [overlapMerge_eq_append_drop, overlap_s2_s5]; rfl
  rw [hm]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hov := hasOverlap_overlap ([Sym3.B, .X i, .A, .B]) (s3_1 i)
    rw [hasOverlap_iff] at hov
    have hw3 : overlap ([Sym3.B, .X i, .A, .B]) (s3_1 i) = 3 := by
      have : (s3_1 i).length = 3 := rfl
      omega
    rw [hw3] at hov
    have hcontra := hov.2.2
    simp [s3_1] at hcontra
  · exact le_overlap_of_hasOverlap
      ((hasOverlap_iff _ _ _).mpr ⟨by simp, by simp [s3_1], rfl⟩)

private theorem foldOverlapMerge_v3 {t : ℕ} (i : Fin t) :
    foldOverlapMerge [s3_2 i, s3_5 i, s3_1 i] = v3 i := by
  rw [foldOverlapMerge_cons_cons, foldOverlapMerge_cons_cons, foldOverlapMerge_singleton]
  have hm1 : overlapMerge (s3_2 i) (s3_5 i) = [.B, .X i, .A, .B] := by
    rw [overlapMerge_eq_append_drop, overlap_s2_s5]; rfl
  rw [overlapMerge_eq_append_drop, overlap_s2_s5_merge_s1, hm1]
  rfl

private theorem overlap_u3_u3 {t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    overlap (u3 i) (u3 j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (u3 i) (u3 j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (u3 i) (u3 j)
  rw [hasOverlap_iff] at hov
  have hle : overlap (u3 i) (u3 j) ≤ 4 := hov.1
  have hcases : overlap (u3 i) (u3 j) = 1 ∨ overlap (u3 i) (u3 j) = 2 ∨
      overlap (u3 i) (u3 j) = 3 ∨ overlap (u3 i) (u3 j) = 4 := by omega
  rcases hcases with hw | hw | hw | hw <;> rw [hw] at hov <;>
    have h := hov.2.2 <;> simp [u3, hij] at h

private theorem overlap_u3_v3 {t : ℕ} (i j : Fin t) :
    overlap (u3 i) (v3 j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (u3 i) (v3 j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (u3 i) (v3 j)
  rw [hasOverlap_iff] at hov
  have hle : overlap (u3 i) (v3 j) ≤ 4 := hov.1
  have hcases : overlap (u3 i) (v3 j) = 1 ∨ overlap (u3 i) (v3 j) = 2 ∨
      overlap (u3 i) (v3 j) = 3 ∨ overlap (u3 i) (v3 j) = 4 := by omega
  rcases hcases with hw | hw | hw | hw <;> rw [hw] at hov <;>
    have h := hov.2.2 <;> simp [u3, v3] at h

private theorem overlap_v3_u3 {t : ℕ} (i j : Fin t) :
    overlap (v3 i) (u3 j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (v3 i) (u3 j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (v3 i) (u3 j)
  rw [hasOverlap_iff] at hov
  have hle : overlap (v3 i) (u3 j) ≤ 4 := hov.2.1
  have hcases : overlap (v3 i) (u3 j) = 1 ∨ overlap (v3 i) (u3 j) = 2 ∨
      overlap (v3 i) (u3 j) = 3 ∨ overlap (v3 i) (u3 j) = 4 := by omega
  rcases hcases with hw | hw | hw | hw <;> rw [hw] at hov <;>
    have h := hov.2.2 <;> simp [u3, v3] at h

private theorem overlap_v3_v3 {t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    overlap (v3 i) (v3 j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (v3 i) (v3 j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (v3 i) (v3 j)
  rw [hasOverlap_iff] at hov
  have hle : overlap (v3 i) (v3 j) ≤ 5 := hov.1
  have hcases : overlap (v3 i) (v3 j) = 1 ∨ overlap (v3 i) (v3 j) = 2 ∨
      overlap (v3 i) (v3 j) = 3 ∨ overlap (v3 i) (v3 j) = 4 ∨
      overlap (v3 i) (v3 j) = 5 := by omega
  rcases hcases with hw | hw | hw | hw | hw <;> rw [hw] at hov <;>
    have h := hov.2.2 <;> simp [v3, hij] at h

/-! ### Two-phase greedy execution producing length `9t` -/

/-- Intermediate greedy pool where blocks in `D` have been merged into `{u3 i, v3 i}` and blocks
outside `D` remain unmerged 3-strings. -/
private def midPool3 {t : ℕ} (D : Finset (Fin t)) : Finset (List (Sym3 t)) :=
  (D.biUnion fun i ↦ {u3 i, v3 i}) ∪ ((Finset.univ \ D).biUnion blockStrings3)

private theorem u3_inj {t : ℕ} {i j : Fin t} (h : u3 i = u3 j) : i = j := by
  simp only [u3, List.cons.injEq, Sym3.X.injEq, and_true, true_and] at h
  exact h.1

private theorem v3_inj {t : ℕ} {i j : Fin t} (h : v3 i = v3 j) : i = j := by
  simp only [v3, List.cons.injEq, Sym3.X.injEq, and_true, true_and] at h
  exact h.1

private theorem u3_ne_v3 {t : ℕ} (i j : Fin t) : u3 i ≠ v3 j := by
  intro h; have := congrArg List.length h; simp [u3, v3] at this

private theorem greedyReaches_midPool3 {t : ℕ} (ht : 1 ≤ t) (D : Finset (Fin t)) :
    GreedyReaches (inst3 t) (midPool3 D) := by
  induction D using Finset.induction_on with
  | empty =>
    have heq : midPool3 (∅ : Finset (Fin t)) = inst3 t := by
      simp [midPool3, inst3_eq_biUnion]
    rw [heq]
    exact GreedyReaches.refl _
  | @insert i D hi ih =>
    have hS : IsKInstance 3 (inst3 t) := isKInstance_inst3 ht
    have hi_sdiff : i ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hmem_block : ∀ s ∈ blockStrings3 i, s ∈ midPool3 D := fun s hs ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, hs⟩)
    -- Step 1: merge `[s3_4 i, s3_3 i]` into `u3 i`
    have hstep1 : GreedyReaches (midPool3 D)
        (insert (u3 i) (midPool3 D \ [s3_4 i, s3_3 i].toFinset)) := by
      have hfold : foldOverlapMerge [s3_4 i, s3_3 i] = u3 i := by
        rw [foldOverlapMerge_cons_cons, foldOverlapMerge_singleton, overlapMerge_s4_s3]
      rw [← hfold]
      refine greedyReaches_foldOverlapMerge_sub_one (by omega) hS [s3_4 i, s3_3 i]
        (midPool3 D) ih (by simp) ?_ ?_ ?_
      · simp [s3_4, s3_3]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hmem_block _ (by simp [blockStrings3])
        · exact hmem_block _ (by simp [blockStrings3])
      · rw [List.isChain_cons_cons]
        exact ⟨overlap_s4_s3 i, List.isChain_singleton _⟩
    let T₁ := insert (u3 i) (midPool3 D \ [s3_4 i, s3_3 i].toFinset)
    have hreach₁ : GreedyReaches (inst3 t) T₁ := ih.trans hstep1
    -- Step 2: merge `[s3_2 i, s3_5 i, s3_1 i]` into `v3 i`
    have hstep2 : GreedyReaches T₁
        (insert (v3 i) (T₁ \ [s3_2 i, s3_5 i, s3_1 i].toFinset)) := by
      rw [← foldOverlapMerge_v3 i]
      refine greedyReaches_foldOverlapMerge_sub_one (by omega) hS [s3_2 i, s3_5 i, s3_1 i]
        T₁ hreach₁ (by simp) ?_ ?_ ?_
      · simp [s3_2, s3_5, s3_1]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have hnot43 : x ∉ [s3_4 i, s3_3 i].toFinset := by
          rcases hx with rfl | rfl | rfl <;> simp [s3_1, s3_2, s3_3, s3_4, s3_5]
        have hxD : x ∈ midPool3 D := by
          rcases hx with rfl | rfl | rfl <;> exact hmem_block _ (by simp [blockStrings3])
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxD, hnot43⟩)
      · rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨overlap_s2_s5 i, overlap_s5_s1 i, List.isChain_singleton _⟩
    -- Identify final set with `midPool3 (insert i D)`
    have hfinal_eq : insert (v3 i) (T₁ \ [s3_2 i, s3_5 i, s3_1 i].toFinset) =
        midPool3 (insert i D) := by
      ext x
      simp only [T₁, midPool3, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_biUnion, List.toFinset_cons, List.toFinset_nil, Finset.mem_singleton,
        Finset.notMem_empty, or_false, Finset.mem_univ, true_and, not_or]
      constructor
      · intro hx
        rcases hx with rfl | ⟨rfl | ⟨hxD, hx4, hx3⟩, hx2, hx5, hx1⟩
        · exact Or.inl ⟨i, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl ⟨i, Or.inl rfl, Or.inl rfl⟩
        · rcases hxD with ⟨j, hjD, hjuv⟩ | ⟨j, hjD, hjb⟩
          · exact Or.inl ⟨j, Or.inr hjD, hjuv⟩
          · refine Or.inr ⟨j, ⟨fun hji ↦ ?_, hjD⟩, hjb⟩
            subst hji
            simp only [blockStrings3, Finset.mem_insert, Finset.mem_singleton] at hjb
            tauto
      · intro hx
        rcases hx with ⟨j, rfl | hjD, rfl | rfl⟩ | ⟨j, ⟨hji, hjD⟩, hjb⟩
        · right
          refine ⟨Or.inl rfl, ?_, ?_, ?_⟩ <;> intro h <;>
            have := congrArg List.length h <;> simp [u3, s3_1, s3_2, s3_5] at this
        · exact Or.inl rfl
        · right
          refine ⟨Or.inr ⟨Or.inl ⟨j, hjD, Or.inl rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro h <;>
            have := congrArg List.length h <;> simp [u3, s3_1, s3_2, s3_3, s3_4, s3_5] at this
        · right
          refine ⟨Or.inr ⟨Or.inl ⟨j, hjD, Or.inr rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro h <;>
            have := congrArg List.length h <;> simp [v3, s3_1, s3_2, s3_3, s3_4, s3_5] at this
        · have hdisj : Disjoint (blockStrings3 i) (blockStrings3 j) :=
            blockStrings3_disjoint (Ne.symm hji)
          have hnoti : x ∉ blockStrings3 i := Finset.disjoint_right.mp hdisj hjb
          simp only [blockStrings3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnoti
          exact Or.inr ⟨Or.inr ⟨Or.inr ⟨j, hjD, hjb⟩, hnoti.2.2.2.1, hnoti.2.2.1⟩,
            hnoti.2.1, hnoti.2.2.2.2, hnoti.1⟩
    rw [← hfinal_eq]
    exact ih.trans (hstep1.trans hstep2)

private theorem totalLength_midPool3_univ (t : ℕ) :
    totalLength (midPool3 (Finset.univ : Finset (Fin t))) = 9 * t := by
  have hpool : midPool3 (Finset.univ : Finset (Fin t)) =
      (Finset.univ : Finset (Fin t)).biUnion (fun i ↦ ({u3 i, v3 i} : Finset (List (Sym3 t)))) := by
    simp [midPool3]
  rw [hpool, totalLength_eq_sum, Finset.sum_biUnion]
  · calc
      ∑ i : Fin t, ∑ s ∈ ({u3 i, v3 i} : Finset (List (Sym3 t))), s.length
          = ∑ i : Fin t, ((u3 i).length + (v3 i).length) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_pair (u3_ne_v3 i i)]
      _ = ∑ _i : Fin t, 9 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [u3_length, v3_length]
      _ = 9 * t := by
            simp [Nat.mul_comm]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hsi hsj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsi hsj
    rcases hsi with rfl | rfl <;> rcases hsj with h | h
    · exact hij (u3_inj h)
    · exact u3_ne_v3 i j h
    · exact u3_ne_v3 j i h.symm
    · exact hij (v3_inj h)

/-- For every `t ≥ 1`, `GREEDY` can output a superstring of `inst3 t` of length `9t`. -/
theorem exists_greedyOutput_inst3 {t : ℕ} (ht : 1 ≤ t) :
    ∃ g : List (Sym3 t), GreedyOutput (inst3 t) g ∧ g.length = 9 * t := by
  let P := midPool3 (Finset.univ : Finset (Fin t))
  have hreachP : GreedyReaches (inst3 t) P := greedyReaches_midPool3 ht Finset.univ
  have hPne : P.Nonempty := ⟨u3 ⟨0, by omega⟩, by
    simp only [P, midPool3, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl ⟨⟨0, by omega⟩, Or.inl rfl⟩⟩
  have hzero : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → overlap x y = 0 := by
    intro x hx y hy hxy
    simp only [P, midPool3, Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx hy
    rcases hx with ⟨i, rfl | rfl⟩ <;> rcases hy with ⟨j, rfl | rfl⟩
    · exact overlap_u3_u3 (fun h ↦ hxy (by rw [h]))
    · exact overlap_u3_v3 i j
    · exact overlap_v3_u3 i j
    · exact overlap_v3_v3 (fun h ↦ hxy (by rw [h]))
  obtain ⟨g, hreachg, hglen⟩ :=
    exists_greedyOutput_of_all_overlap_zero (isKInstance_inst3 ht) hreachP hPne hzero
  exact ⟨g, greedyOutput_iff.mpr (hreachP.trans hreachg), hglen.trans (totalLength_midPool3_univ t)⟩

/-- **Theorem 4.1 (`thm:lower_3`)**: the greedy approximation ratio on length-3 strings is at least
`9 / 5`. -/
theorem approxRatio_three_ge : (9 : ℝ) / 5 ≤ approxRatio 3 := by
  refine div_le_of_forall_linear_div_le (a := 9) (b := 5) (c := 2) (by omega) ?_
  intro t ht
  obtain ⟨g, hg, hglen⟩ := exists_greedyOutput_inst3 ht
  have hS : IsKInstance 3 (inst3 t) := isKInstance_inst3 ht
  have hopt_le : optLen (inst3 t) ≤ 5 * t + 2 := optLen_inst3_le t
  have hopt_pos : 0 < optLen (inst3 t) := hS.optLen_pos (by omega)
  have hratio : (g.length : ℝ) / (optLen (inst3 t) : ℝ) ≤ approxRatio 3 :=
    ratio_le_approxRatio (by omega) hS hg
  have hdiv_le : ((9 * t : ℕ) : ℝ) / ((5 * t + 2 : ℕ) : ℝ) ≤
      (g.length : ℝ) / (optLen (inst3 t) : ℝ) := by
    rw [hglen]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr hopt_pos) (Nat.cast_le.mpr hopt_le)
  exact hdiv_le.trans hratio

end

end Papers.arxiv_2608_20018
