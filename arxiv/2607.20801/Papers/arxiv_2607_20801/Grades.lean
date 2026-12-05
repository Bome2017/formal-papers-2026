module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.String.Basic

/-!
# Type-Level Knightian Name Grading

Formalizes the finite-set grading monoid of Knightian uncertainty names represented as strictly
ordered lists of strings, together with order-preserving disjoint union (`mergeGrades`, matching
the `Merge`/`MergeH` type families) and hierarchical name tagging (`tagGrade`, matching `TagAll`).

## Main declarations

- `Papers.arxiv_2607_20801.KnightName`: type alias (`String`) for Knightian uncertainty names.
- `Papers.arxiv_2607_20801.IsSortedGrade`: predicate asserting strict lexicographic ordering.
- `Papers.arxiv_2607_20801.mergeGrades`: order-preserving disjoint union returning `none` on
  duplicate names.
- `Papers.arxiv_2607_20801.tagGrade`: prepends a tag prefix `"t."` to every name in a grade.
- `Papers.arxiv_2607_20801.mergeGrades_some_iff_disjoint`: characterization of successful merge
  by set disjointness on sorted grades.
- `Papers.arxiv_2607_20801.mergeGrades_comm`, `Papers.arxiv_2607_20801.mergeGrades_assoc`:
  commutativity and associativity of `mergeGrades` on disjoint sorted grades.

## Source correspondence

- `pearl.tex` §3, §3.5 (`\label{sec:type-machinery}`, `Merge`,
  `MergeH`, `TagAll`), and §3.6 (graded monad laws and partiality).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-- A name identifying a source of epistemic (Knightian) uncertainty. -/
abbrev KnightName := String

/-- A grade is canonically represented as a strictly sorted list of Knightian names. -/
@[expose]
def IsSortedGrade (g : List KnightName) : Prop :=
  g.Pairwise (· < ·)

theorem isSortedGrade_iff (g : List KnightName) :
    IsSortedGrade g ↔ g.Pairwise (· < ·) := Iff.rfl

/-- Empty grade `[]` is strictly sorted. -/
@[simp]
theorem isSortedGrade_nil : IsSortedGrade [] :=
  List.Pairwise.nil

/-- Singleton grade `[n]` is strictly sorted. -/
@[simp]
theorem isSortedGrade_singleton (n : KnightName) : IsSortedGrade [n] :=
  List.pairwise_singleton _ _

/-- Order-preserving merge of two strictly sorted lists of Knightian names, returning `none` when
a duplicate name is encountered (corresponding to GHC `TypeError` in `MergeH`). -/
@[expose]
def mergeGrades : List KnightName → List KnightName → Option (List KnightName)
  | [], ys => some ys
  | xs, [] => some xs
  | x :: xs, y :: ys =>
    if x < y then
      (mergeGrades xs (y :: ys)).map (x :: ·)
    else if y < x then
      (mergeGrades (x :: xs) ys).map (y :: ·)
    else
      none

/-- Left unit law for `mergeGrades`. -/
@[simp]
theorem mergeGrades_nil_left (ys : List KnightName) :
    mergeGrades [] ys = some ys := by
  cases ys <;> simp [mergeGrades]

/-- Right unit law for `mergeGrades`. -/
@[simp]
theorem mergeGrades_nil_right (xs : List KnightName) :
    mergeGrades xs [] = some xs := by
  cases xs <;> simp [mergeGrades]

theorem mergeGrades_cons_cons (x : KnightName) (xs : List KnightName)
    (y : KnightName) (ys : List KnightName) :
    mergeGrades (x :: xs) (y :: ys) =
      if x < y then (mergeGrades xs (y :: ys)).map (x :: ·)
      else if y < x then (mergeGrades (x :: xs) ys).map (y :: ·)
      else none := by
  simp [mergeGrades]

/-- Every element of a successful `mergeGrades xs ys` comes from `xs` or `ys`. -/
theorem mem_of_mergeGrades_eq_some {xs ys zs : List KnightName}
    (h : mergeGrades xs ys = some zs) {z : KnightName} (hz : z ∈ zs) :
    z ∈ xs ∨ z ∈ ys := by
  generalize hn : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys zs with
  | ind n ih =>
    cases xs with
    | nil =>
      rw [mergeGrades_nil_left, Option.some.injEq] at h
      subst h
      exact Or.inr hz
    | cons x xs =>
      cases ys with
      | nil =>
        rw [mergeGrades_nil_right, Option.some.injEq] at h
        subst h
        exact Or.inl hz
      | cons y ys =>
        simp only [mergeGrades] at h
        split_ifs at h with hxy hyx
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨zs', hzs', rfl⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl List.mem_cons_self
          · rcases ih (xs.length + (y :: ys).length)
              (by simp only [List.length_cons] at hn ⊢; omega) hzs' hz' rfl with
              h1 | h2
            · exact Or.inl (List.mem_cons_of_mem x h1)
            · exact Or.inr h2
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨zs', hzs', rfl⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inr List.mem_cons_self
          · rcases ih ((x :: xs).length + ys.length)
              (by simp only [List.length_cons] at hn ⊢; omega) hzs' hz' rfl with
              h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem y h2)

/-- Membership equivalence for `mergeGrades xs ys = some zs`. -/
theorem mem_mergeGrades_iff {xs ys zs : List KnightName}
    (h : mergeGrades xs ys = some zs) (z : KnightName) :
    z ∈ zs ↔ z ∈ xs ∨ z ∈ ys := by
  constructor
  · exact mem_of_mergeGrades_eq_some h
  · intro hz
    generalize hn : xs.length + ys.length = n
    induction n using Nat.strong_induction_on generalizing xs ys zs with
    | ind n ih =>
      cases xs with
      | nil =>
        rw [mergeGrades_nil_left, Option.some.injEq] at h
        subst h
        simpa using hz
      | cons x xs =>
        cases ys with
        | nil =>
          rw [mergeGrades_nil_right, Option.some.injEq] at h
          subst h
          simpa using hz
        | cons y ys =>
          simp only [mergeGrades] at h
          split_ifs at h with hxy hyx
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨zs', hzs', rfl⟩
            have hrec := fun hmem ↦ ih (xs.length + (y :: ys).length)
              (by simp only [List.length_cons] at hn ⊢; omega) hzs' hmem rfl
            rcases hz with hx | hy
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem x (hrec (Or.inl hx'))
            · exact List.mem_cons_of_mem x (hrec (Or.inr hy))
          · simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨zs', hzs', rfl⟩
            have hrec := fun hmem ↦ ih ((x :: xs).length + ys.length)
              (by simp only [List.length_cons] at hn ⊢; omega) hzs' hmem rfl
            rcases hz with hx | hy
            · exact List.mem_cons_of_mem y (hrec (Or.inl hx))
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem y (hrec (Or.inr hy'))

/-- `mergeGrades` preserves strict lexicographic ordering. -/
theorem isSortedGrade_of_mergeGrades {xs ys zs : List KnightName}
    (hxs : IsSortedGrade xs) (hys : IsSortedGrade ys)
    (h : mergeGrades xs ys = some zs) : IsSortedGrade zs := by
  generalize hn : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys zs with
  | ind n ih =>
    cases xs with
    | nil =>
      rw [mergeGrades_nil_left, Option.some.injEq] at h
      subst h
      exact hys
    | cons x xs =>
      cases ys with
      | nil =>
        rw [mergeGrades_nil_right, Option.some.injEq] at h
        subst h
        exact hxs
      | cons y ys =>
        simp only [mergeGrades] at h
        split_ifs at h with hxy hyx
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨zs', hzs', rfl⟩
          rw [IsSortedGrade, List.pairwise_cons] at hxs ⊢
          refine ⟨fun z hz ↦ ?_,
            ih (xs.length + (y :: ys).length)
              (by simp only [List.length_cons] at hn ⊢; omega) hxs.2 hys hzs' rfl⟩
          rcases mem_of_mergeGrades_eq_some hzs' hz with hzxs | hzys
          · exact hxs.1 z hzxs
          · rcases List.mem_cons.mp hzys with rfl | hzys'
            · exact hxy
            · exact lt_trans hxy ((List.pairwise_cons.mp hys).1 z hzys')
        · simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨zs', hzs', rfl⟩
          rw [IsSortedGrade, List.pairwise_cons] at hys ⊢
          refine ⟨fun z hz ↦ ?_,
            ih ((x :: xs).length + ys.length)
              (by simp only [List.length_cons] at hn ⊢; omega) hxs hys.2 hzs' rfl⟩
          rcases mem_of_mergeGrades_eq_some hzs' hz with hzxs | hzys
          · rcases List.mem_cons.mp hzxs with rfl | hzxs'
            · exact hyx
            · exact lt_trans hyx ((List.pairwise_cons.mp hxs).1 z hzxs')
          · exact hys.1 z hzys

/-- On strictly sorted grades, `mergeGrades xs ys` succeeds if and only if `xs` and `ys` are
disjoint. -/
theorem mergeGrades_some_iff_disjoint {xs ys : List KnightName}
    (hxs : IsSortedGrade xs) (hys : IsSortedGrade ys) :
    (∃ zs, mergeGrades xs ys = some zs) ↔ List.Disjoint xs ys := by
  generalize hn : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp
      | cons y ys =>
        simp only [mergeGrades]
        split_ifs with hxy hyx
        · have hxs' := (List.pairwise_cons.mp hxs).2
          have hrec := ih (xs.length + (y :: ys).length)
            (by simp only [List.length_cons] at hn ⊢; omega) hxs' hys rfl
          have h_ex : (∃ zs, (mergeGrades xs (y :: ys)).map (x :: ·) = some zs) ↔
              ∃ a, mergeGrades xs (y :: ys) = some a := by
            simp only [Option.map_eq_some_iff]
            exact ⟨fun ⟨_, a, ha, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨x :: a, a, ha, rfl⟩⟩
          rw [h_ex, hrec]
          constructor
          · intro hdisj z hzx hzy
            rcases List.mem_cons.mp hzx with rfl | hzx'
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact lt_irrefl z hxy
              · exact lt_irrefl z (lt_trans hxy ((List.pairwise_cons.mp hys).1 z hzy'))
            · exact hdisj hzx' hzy
          · intro hdisj z hzx' hzy
            exact hdisj (List.mem_cons_of_mem x hzx') hzy
        · have hys' := (List.pairwise_cons.mp hys).2
          have hrec := ih ((x :: xs).length + ys.length)
            (by simp only [List.length_cons] at hn ⊢; omega) hxs hys' rfl
          have h_ex : (∃ zs, (mergeGrades (x :: xs) ys).map (y :: ·) = some zs) ↔
              ∃ a, mergeGrades (x :: xs) ys = some a := by
            simp only [Option.map_eq_some_iff]
            exact ⟨fun ⟨_, a, ha, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨y :: a, a, ha, rfl⟩⟩
          rw [h_ex, hrec]
          constructor
          · intro hdisj z hzx hzy
            rcases List.mem_cons.mp hzy with rfl | hzy'
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact lt_irrefl z hyx
              · exact lt_irrefl z (lt_trans hyx ((List.pairwise_cons.mp hxs).1 z hzx'))
            · exact hdisj hzx hzy'
          · intro hdisj z hzx hzy'
            exact hdisj hzx (List.mem_cons_of_mem y hzy')
        · have heq : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
          subst heq
          simp only [exists_false, false_iff]
          intro hdisj
          exact hdisj List.mem_cons_self List.mem_cons_self

/-- Commutativity of `mergeGrades` for any two lists of Knightian names. -/
theorem mergeGrades_comm (xs ys : List KnightName) :
    mergeGrades xs ys = mergeGrades ys xs := by
  generalize hn : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil => rw [mergeGrades_nil_left, mergeGrades_nil_right]
    | cons x xs =>
      cases ys with
      | nil => rw [mergeGrades_nil_right, mergeGrades_nil_left]
      | cons y ys =>
        simp only [mergeGrades]
        by_cases hxy : x < y
        · simp only [hxy, lt_asymm hxy, ↓reduceIte]
          rw [ih (xs.length + (y :: ys).length)
            (by simp only [List.length_cons] at hn ⊢; omega) xs (y :: ys) rfl]
        · by_cases hyx : y < x
          · simp only [hxy, hyx, ↓reduceIte]
            rw [ih ((x :: xs).length + ys.length)
              (by simp only [List.length_cons] at hn ⊢; omega) (x :: xs) ys rfl]
          · simp [hxy, hyx]

/-- Strictly sorted grades with identical elements are equal. -/
theorem eq_of_isSortedGrade_of_mem_iff {xs ys : List KnightName}
    (hxs : IsSortedGrade xs) (hys : IsSortedGrade ys)
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List KnightName) := (hmem y).mpr List.mem_cons_self
      nomatch this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List KnightName) := (hmem x).mp List.mem_cons_self
      nomatch this
    | cons y ys =>
      have hyx_le : y ≤ x := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hx
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hys).1 x hx)
      have hxy_le : x ≤ y := by
        rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hy
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hxs).1 y hy)
      have hxy : x = y := le_antisymm hxy_le hyx_le
      subst hxy
      congr 1
      refine ih (List.pairwise_cons.mp hxs).2 (List.pairwise_cons.mp hys).2 fun z ↦ ?_
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with rfl | hzy
        · exact absurd hzx (fun h ↦ lt_irrefl z ((List.pairwise_cons.mp hxs).1 z h))
        · exact hzy
      · intro hzy
        rcases hz.mpr (Or.inr hzy) with rfl | hzx
        · exact absurd hzy (fun h ↦ lt_irrefl z ((List.pairwise_cons.mp hys).1 z h))
        · exact hzx

/-- Associativity of `mergeGrades` on strictly sorted grades. -/
theorem mergeGrades_assoc {xs ys zs : List KnightName}
    (hxs : IsSortedGrade xs) (hys : IsSortedGrade ys) (hzs : IsSortedGrade zs) :
    (mergeGrades xs ys).bind (mergeGrades · zs) =
      (mergeGrades ys zs).bind (mergeGrades xs ·) := by
  by_cases hxy : List.Disjoint xs ys
  · rcases (mergeGrades_some_iff_disjoint hxs hys).mpr hxy with ⟨xy, hxy_eq⟩
    have hxy_s := isSortedGrade_of_mergeGrades hxs hys hxy_eq
    by_cases hyz : List.Disjoint ys zs
    · rcases (mergeGrades_some_iff_disjoint hys hzs).mpr hyz with ⟨yz, hyz_eq⟩
      have hyz_s := isSortedGrade_of_mergeGrades hys hzs hyz_eq
      rw [hxy_eq, hyz_eq, Option.bind_some, Option.bind_some]
      by_cases hxz : List.Disjoint xs zs
      · have hxyz_disj : List.Disjoint xy zs := by
          intro w hwxy hwz
          rcases (mem_mergeGrades_iff hxy_eq w).mp hwxy with hwx | hwy
          · exact hxz hwx hwz
          · exact hyz hwy hwz
        have hx_yz_disj : List.Disjoint xs yz := by
          intro w hwx hwyz
          rcases (mem_mergeGrades_iff hyz_eq w).mp hwyz with hwy | hwz
          · exact hxy hwx hwy
          · exact hxz hwx hwz
        rcases (mergeGrades_some_iff_disjoint hxy_s hzs).mpr hxyz_disj with ⟨xyz₁, h1⟩
        rcases (mergeGrades_some_iff_disjoint hxs hyz_s).mpr hx_yz_disj with ⟨xyz₂, h2⟩
        rw [h1, h2, Option.some.injEq]
        refine eq_of_isSortedGrade_of_mem_iff
          (isSortedGrade_of_mergeGrades hxy_s hzs h1)
          (isSortedGrade_of_mergeGrades hxs hyz_s h2) fun w ↦ ?_
        rw [mem_mergeGrades_iff h1, mem_mergeGrades_iff hxy_eq,
            mem_mergeGrades_iff h2, mem_mergeGrades_iff hyz_eq, or_assoc]
      · have h1_none : mergeGrades xy zs = none := by
          by_contra hne
          rcases Option.ne_none_iff_exists'.mp hne with ⟨xyz, hxyz⟩
          have hd := (mergeGrades_some_iff_disjoint hxy_s hzs).mp ⟨xyz, hxyz⟩
          exact hxz fun w hwx hwz ↦ hd ((mem_mergeGrades_iff hxy_eq w).mpr (Or.inl hwx)) hwz
        have h2_none : mergeGrades xs yz = none := by
          by_contra hne
          rcases Option.ne_none_iff_exists'.mp hne with ⟨xyz, hxyz⟩
          have hd := (mergeGrades_some_iff_disjoint hxs hyz_s).mp ⟨xyz, hxyz⟩
          exact hxz fun w hwx hwz ↦ hd hwx ((mem_mergeGrades_iff hyz_eq w).mpr (Or.inr hwz))
        rw [h1_none, h2_none]
    · have hyz_none : mergeGrades ys zs = none := by
        by_contra hne
        rcases Option.ne_none_iff_exists'.mp hne with ⟨yz, hyz_eq⟩
        exact hyz ((mergeGrades_some_iff_disjoint hys hzs).mp ⟨yz, hyz_eq⟩)
      have h1_none : mergeGrades xy zs = none := by
        by_contra hne
        rcases Option.ne_none_iff_exists'.mp hne with ⟨xyz, hxyz⟩
        have hd := (mergeGrades_some_iff_disjoint hxy_s hzs).mp ⟨xyz, hxyz⟩
        exact hyz fun w hwy hwz ↦ hd ((mem_mergeGrades_iff hxy_eq w).mpr (Or.inr hwy)) hwz
      rw [hxy_eq, hyz_none, Option.bind_some, Option.bind_none, h1_none]
  · have hxy_none : mergeGrades xs ys = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨xy, hxy_eq⟩
      exact hxy ((mergeGrades_some_iff_disjoint hxs hys).mp ⟨xy, hxy_eq⟩)
    rw [hxy_none, Option.bind_none]
    cases hyz_eq : mergeGrades ys zs with
    | none => rfl
    | some yz =>
      have hyz_s := isSortedGrade_of_mergeGrades hys hzs hyz_eq
      symm
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨xyz, hxyz⟩
      have hd := (mergeGrades_some_iff_disjoint hxs hyz_s).mp ⟨xyz, hxyz⟩
      exact hxy fun w hwx hwy ↦ hd hwx ((mem_mergeGrades_iff hyz_eq w).mpr (Or.inl hwy))

/-- Prepend a hierarchical tag prefix `"t."` to a single Knightian name. -/
@[expose]
def tagName (t n : KnightName) : KnightName :=
  t ++ "." ++ n

theorem tagName_def (t n : KnightName) : tagName t n = t ++ "." ++ n := by rfl

theorem tagName_tagName (p t n : KnightName) :
    tagName (tagName p t) n = tagName p (tagName t n) := by
  simp only [tagName, String.append_assoc]

/-- Prepend a tag `t` to every Knightian name in a grade (`TagAll t g` in §3.5). -/
@[expose]
def tagGrade (t : KnightName) (g : List KnightName) : List KnightName :=
  g.map (tagName t)

/-- Unfolding lemma for `tagGrade`. -/
theorem tagGrade_def (t : KnightName) (g : List KnightName) :
    tagGrade t g = g.map (tagName t) := by rfl

/-- Membership in `tagGrade t g`. -/
@[simp]
theorem mem_tagGrade_iff (t : KnightName) (g : List KnightName) (y : KnightName) :
    y ∈ tagGrade t g ↔ ∃ x ∈ g, tagName t x = y :=
  List.mem_map

private lemma string_append_left_lt_iff (p s₁ s₂ : String) :
    p ++ s₁ < p ++ s₂ ↔ s₁ < s₂ := by
  simp only [String.lt_iff_toList_lt, String.toList_append]
  suffices ∀ l : List Char, l ++ s₁.toList < l ++ s₂.toList ↔ s₁.toList < s₂.toList from
    this p.toList
  intro l
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, List.cons_lt_cons_iff]
    simp [ih]

/-- `tagName t` is strictly order-preserving (hence injective) for any fixed prefix `t`. -/
theorem tagName_lt_tagName_iff (t n₁ n₂ : KnightName) :
    tagName t n₁ < tagName t n₂ ↔ n₁ < n₂ := by
  simpa [tagName, String.append_assoc] using string_append_left_lt_iff (t ++ ".") n₁ n₂

/-- `tagName t` is injective for any fixed tag `t`. -/
theorem tagName_injective (t : KnightName) : Function.Injective (tagName t) := by
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (ne_of_lt ((tagName_lt_tagName_iff t a b).mpr h))
  · rfl
  · exact absurd hab (ne_of_gt ((tagName_lt_tagName_iff t b a).mpr h))

private lemma list_dot_split_inj {a b c d : List Char} (ha : '.' ∉ a) (hb : '.' ∉ b)
    (h : a ++ '.' :: c = b ++ '.' :: d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons y bs =>
      exfalso; apply hb
      have : '.' = y := (List.cons.inj h).1
      exact this ▸ List.mem_cons_self
  | cons x xs ih =>
    cases b with
    | nil =>
      exfalso; apply ha
      have : x = '.' := (List.cons.inj h).1
      exact this ▸ List.mem_cons_self
    | cons y bs =>
      have hxy := List.cons.inj h
      rcases ih (fun hmem ↦ ha (List.mem_cons_of_mem x hmem))
        (fun hmem ↦ hb (List.mem_cons_of_mem y hmem)) hxy.2 with ⟨rfl, rfl⟩
      exact ⟨congrArg (· :: _) hxy.1, rfl⟩

/-- Two tagged names with dot-free tag prefixes are equal iff both their tags and base names
are equal. -/
theorem tagName_eq_iff_of_not_dot {t₁ t₂ n₁ n₂ : KnightName}
    (ht1 : '.' ∉ t₁.toList) (ht2 : '.' ∉ t₂.toList) :
    tagName t₁ n₁ = tagName t₂ n₂ ↔ t₁ = t₂ ∧ n₁ = n₂ := by
  constructor
  · intro heq
    have hlist : t₁.toList ++ '.' :: n₁.toList = t₂.toList ++ '.' :: n₂.toList := by
      have h := congrArg String.toList heq
      simpa [tagName, String.toList_append] using h
    rcases list_dot_split_inj ht1 ht2 hlist with ⟨ht, hn⟩
    exact ⟨String.ext ht, String.ext hn⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `tagGrade t` preserves strict lexicographic ordering. -/
theorem isSortedGrade_tagGrade (t : KnightName) {g : List KnightName}
    (hg : IsSortedGrade g) : IsSortedGrade (tagGrade t g) := by
  unfold IsSortedGrade tagGrade
  rw [List.pairwise_map]
  exact hg.imp fun h ↦ (tagName_lt_tagName_iff t _ _).mpr h

/-- `tagGrade t` distributes over `mergeGrades`. -/
theorem tagGrade_mergeGrades (t : KnightName) (xs ys : List KnightName) :
    (mergeGrades xs ys).map (tagGrade t) = mergeGrades (tagGrade t xs) (tagGrade t ys) := by
  generalize hn : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil => simp [tagGrade]
    | cons x xs =>
      cases ys with
      | nil => simp [tagGrade]
      | cons y ys =>
        simp only [tagGrade, List.map_cons, mergeGrades]
        by_cases hxy : x < y
        · have htxy : tagName t x < tagName t y := (tagName_lt_tagName_iff t x y).mpr hxy
          simp only [hxy, htxy, ↓reduceIte]
          have hrec := ih (xs.length + (y :: ys).length)
            (by simp only [List.length_cons] at hn ⊢; omega) xs (y :: ys) rfl
          simp only [tagGrade, List.map_cons] at hrec ⊢
          cases hmer : mergeGrades xs (y :: ys) with
          | none =>
            rw [hmer] at hrec
            simp [← hrec]
          | some zs' =>
            rw [hmer] at hrec
            simp [← hrec, tagGrade]
        · by_cases hyx : y < x
          · have htyx : tagName t y < tagName t x := (tagName_lt_tagName_iff t y x).mpr hyx
            simp only [hxy, hyx, lt_asymm htyx, htyx, ↓reduceIte]
            have hrec := ih ((x :: xs).length + ys.length)
              (by simp only [List.length_cons] at hn ⊢; omega) (x :: xs) ys rfl
            simp only [tagGrade, List.map_cons] at hrec ⊢
            cases hmer : mergeGrades (x :: xs) ys with
            | none =>
              rw [hmer] at hrec
              simp [← hrec]
            | some zs' =>
              rw [hmer] at hrec
              simp [← hrec, tagGrade]
          · have heq : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
            subst heq
            simp

/-- Numbered tag names `"t1"`, `"t2"`, ..., `"tk"` used by `tagN` and `foldN` (strictly
lexicographically ordered when `k ≤ 9`, matching the unpadded decimal labels in `§3.4`). -/
def numberedTags (prefixName : KnightName) (k : ℕ) : List KnightName :=
  (List.range k).map fun i ↦ prefixName ++ toString (i + 1)

theorem numberedTags_def (prefixName : KnightName) (k : ℕ) :
    numberedTags prefixName k = (List.range k).map fun i ↦ prefixName ++ toString (i + 1) := by
  rfl

@[simp]
theorem numberedTags_zero (prefixName : KnightName) :
    numberedTags prefixName 0 = [] := by rfl

theorem numberedTags_succ (prefixName : KnightName) (k : ℕ) :
    numberedTags prefixName (k + 1) =
      numberedTags prefixName k ++ [prefixName ++ toString (k + 1)] := by
  simp [numberedTags_def, List.range_succ]

@[simp]
theorem numberedTags_length (prefixName : KnightName) (k : ℕ) :
    (numberedTags prefixName k).length = k := by
  simp [numberedTags_def]

theorem mem_numberedTags_iff (prefixName : KnightName) (k : ℕ) (s : KnightName) :
    s ∈ numberedTags prefixName k ↔ ∃ i < k, prefixName ++ toString (i + 1) = s := by
  simp [numberedTags_def]

/-- Numbered Knightian names `"a1"`, `"a2"`, ..., `"ak"` used by `knightN` and `intervalN`
(strictly lexicographically ordered when `k ≤ 9`). -/
def numberedNames (prefixName : KnightName) (k : ℕ) : List KnightName :=
  numberedTags prefixName k

theorem numberedNames_def (prefixName : KnightName) (k : ℕ) :
    numberedNames prefixName k = numberedTags prefixName k := by rfl

@[simp]
theorem numberedNames_zero (prefixName : KnightName) :
    numberedNames prefixName 0 = [] := by rfl

theorem numberedNames_succ (prefixName : KnightName) (k : ℕ) :
    numberedNames prefixName (k + 1) =
      numberedNames prefixName k ++ [prefixName ++ toString (k + 1)] :=
  numberedTags_succ prefixName k

@[simp]
theorem numberedNames_length (prefixName : KnightName) (k : ℕ) :
    (numberedNames prefixName k).length = k :=
  numberedTags_length prefixName k

private lemma toString_succ_eq_of_lt_nine {k : ℕ} (hk : k < 9) :
    toString (k + 1) =
      (["1", "2", "3", "4", "5", "6", "7", "8", "9"][k]?.getD "") := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rw [Nat.digitChar_eq_one.mpr rfl]; decide
  · rw [Nat.digitChar_eq_two.mpr rfl]; decide
  · rw [Nat.digitChar_eq_three.mpr rfl]; decide
  · rw [Nat.digitChar_eq_four.mpr rfl]; decide
  · rw [Nat.digitChar_eq_five.mpr rfl]; decide
  · rw [Nat.digitChar_eq_six.mpr rfl]; decide
  · rw [Nat.digitChar_eq_seven.mpr rfl]; decide
  · rw [Nat.digitChar_eq_eight.mpr rfl]; decide
  · rw [Nat.digitChar_eq_nine.mpr rfl]; decide
  · omega

theorem numberedTags_one (prefixName : KnightName) :
    numberedTags prefixName 1 = [prefixName ++ "1"] := by
  simp only [numberedTags_succ, numberedTags_zero, List.nil_append]
  rw [toString_succ_eq_of_lt_nine (by omega)]
  rfl

theorem numberedTags_two (prefixName : KnightName) :
    numberedTags prefixName 2 = [prefixName ++ "1", prefixName ++ "2"] := by
  rw [numberedTags_succ, numberedTags_one, toString_succ_eq_of_lt_nine (by omega)]
  rfl

private lemma toString_succ_lt_of_lt_nine {i j : ℕ} (hij : i < j) (hj : j < 9) :
    toString (i + 1) < toString (j + 1) := by
  rw [toString_succ_eq_of_lt_nine (by omega), toString_succ_eq_of_lt_nine hj,
    String.lt_iff_toList_lt]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | omega | decide

/-- For `k ≤ 9`, the unpadded labels `"p1", ..., "pk"` form a strictly sorted grade. -/
theorem isSortedGrade_numberedTags (prefixName : KnightName) {k : ℕ} (hk : k ≤ 9) :
    IsSortedGrade (numberedTags prefixName k) := by
  rw [isSortedGrade_iff, numberedTags_def, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j _ hj hij
  rw [List.mem_range] at hj
  exact (string_append_left_lt_iff prefixName _ _).mpr
    (toString_succ_lt_of_lt_nine hij (lt_of_lt_of_le hj hk))

/-- For `k ≤ 9`, `numberedNames prefixName k` is strictly sorted. -/
theorem isSortedGrade_numberedNames (prefixName : KnightName) {k : ℕ} (hk : k ≤ 9) :
    IsSortedGrade (numberedNames prefixName k) :=
  isSortedGrade_numberedTags prefixName hk

/-- Every strictly sorted grade has no duplicate names. -/
theorem nodup_of_isSortedGrade {g : List KnightName} (hg : IsSortedGrade g) : g.Nodup :=
  ((isSortedGrade_iff g).mp hg).imp fun h ↦ ne_of_lt h

/-- If `prefixName` contains no `'.'`, then for `k ≤ 9`, every tag in `numberedTags prefixName k`
contains no `'.'`. -/
theorem not_dot_mem_numberedTags (prefixName : KnightName) (hdot : '.' ∉ prefixName.toList)
    {k : ℕ} (hk : k ≤ 9) :
    ∀ t ∈ numberedTags prefixName k, '.' ∉ t.toList := by
  intro t ht
  rw [mem_numberedTags_iff] at ht
  rcases ht with ⟨i, hi, rfl⟩
  rw [toString_succ_eq_of_lt_nine (lt_of_lt_of_le hi hk), String.toList_append, List.mem_append]
  rintro (hp | hd)
  · exact hdot hp
  · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | omega | (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hd; revert hd; decide)

end Papers.arxiv_2607_20801
