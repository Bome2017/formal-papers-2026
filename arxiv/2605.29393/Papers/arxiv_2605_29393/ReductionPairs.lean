module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Unifying
   Semantic Path Order and Weighted Path Order", arXiv:2605.29393,
   https://arxiv.org/abs/2605.29393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29393.Defs

import Mathlib.Tactic.Linarith

/-!
# GWPO and MSPO as Reduction Pairs (Section 3)

This module formalizes Section 3 (`sec:rp`) of Saito and Hirokawa, *Unifying Semantic Path Order
and Weighted Path Order* (`arXiv:2605.29393`), including partial-status GWPO and SPO reduction
pairs, their reduction-pair theorems, and the inclusion / identity simulation theorem comparing
MGWPO and MSPO reduction pairs.

## Main definitions

- `gwpoPairGe`, `gwpoPairGt`, `mgwpoPairGe`: partial-status GWPO and MGWPO reduction pair
  (`def:gwpo-reduction-pair`).
- `spoPairGe`, `spoPairGt`, `mspoPairGe`: partial-status SPO and MSPO reduction pair
  (`def:spo-reduction-pair`).

## Main results

- `isReductionPair_mgwpoPair`: `(≥_\mgwpo, >_\gwpo)` is a reduction pair whenever `⊒_A` is simple
  with respect to `π` (`thm:gwpo-reduction-pair`).
- `isReductionPair_mspoPair`: `(≥_\mspo, >_\spo)` is a reduction pair (`cor:mspo-reduction-pair`).
- `mspoPairGe_le_mgwpoPairGe`, `spoPairGt_le_gwpoPairGt`: inclusions `≥_\mspo ⊆ ≥_\mgwpo` and
  `>_\spo ⊆ >_\gwpo` when `⊒_A` is `π`-simple (`thm:mgwpo-mspo2`, part 1).
- `mspoPairGe_eq_mgwpoPairGe_of_isTotal`, `spoPairGt_eq_gwpoPairGt_of_isTotal`: identity
  `(≥_\mspo, >_\spo) = (≥_\mgwpo, >_\gwpo)` when `π` is total (`thm:mgwpo-mspo2`, part 2).
-/

public section

namespace Papers.arxiv_2605_29393

open FirstOrder Language Relation

universe u v w

section SectionThree

variable {L : Language.{u, v}} {α : Type w}

/-- Simultaneous size-guarded weak and strict lexicographic helper on subterm lists. -/
private def lexPairSub {s t : L.Term α}
    (rel : ∀ u v : L.Term α, termSize u + termSize v < termSize s + termSize t → Prop × Prop) :
    List { u : L.Term α // termSize u < termSize s } →
    List { v : L.Term α // termSize v < termSize t } → Prop × Prop
  | [], [] => (True, False)
  | [], _ :: _ => (False, False)
  | _ :: _, [] => (True, True)
  | a :: l₁, b :: l₂ =>
      let ab := rel a.1 b.1 (Nat.add_lt_add a.2 b.2)
      let tl := lexPairSub rel l₁ l₂
      (ab.2 ∨ (ab.1 ∧ tl.1), ab.2 ∨ (ab.1 ∧ tl.2))

private theorem lexPairSub_iff {s t : L.Term α} (ge gt : L.Term α → L.Term α → Prop)
    (l₁ : List { u : L.Term α // termSize u < termSize s })
    (l₂ : List { v : L.Term α // termSize v < termSize t }) :
    ((lexPairSub (fun u v _ ↦ (ge u v, gt u v)) l₁ l₂).1 ↔
      LexGe ge gt (l₁.map Subtype.val) (l₂.map Subtype.val)) ∧
    ((lexPairSub (fun u v _ ↦ (ge u v, gt u v)) l₁ l₂).2 ↔
      LexGt ge gt (l₁.map Subtype.val) (l₂.map Subtype.val)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      refine ⟨⟨fun _ ↦ .nil [], fun _ ↦ trivial⟩, ⟨fun h ↦ h.elim, fun h ↦ by cases h⟩⟩
    | cons _ _ =>
      refine ⟨⟨fun h ↦ h.elim, fun h ↦ by cases h⟩, ⟨fun h ↦ h.elim, fun h ↦ by cases h⟩⟩
  | cons a tl₁ ih =>
    cases l₂ with
    | nil =>
      refine ⟨⟨fun _ ↦ .nil _, fun _ ↦ trivial⟩, ⟨fun _ ↦ .nil _, fun _ ↦ trivial⟩⟩
    | cons b tl₂ =>
      obtain ⟨ih1, ih2⟩ := ih tl₂
      simp only [lexPairSub, List.map_cons]
      refine ⟨?_, ?_⟩
      · constructor
        · rintro (hgt | ⟨hge, htl⟩)
          · exact .head hgt
          · exact .tail hge (ih1.mp htl)
        · intro h
          cases h with
          | head hgt => exact Or.inl hgt
          | tail hge htl => exact Or.inr ⟨hge, ih1.mpr htl⟩
      · constructor
        · rintro (hgt | ⟨hge, htl⟩)
          · exact .head hgt
          · exact .tail hge (ih2.mp htl)
        · intro h
          cases h with
          | head hgt => exact Or.inl hgt
          | tail hge htl => exact Or.inr ⟨hge, ih2.mpr htl⟩

private theorem map_subtype_positions (π : PartialStatus L) {m : ℕ} (f : L.Functions m)
    (ss : Fin m → L.Term α) (h : ∀ i : Fin m, termSize (ss i) < termSize (.func f ss)) :
    ((π.positions f).map fun i ↦ (⟨ss i, h i⟩ : { u // termSize u < termSize (.func f ss) })).map
      Subtype.val = π.apply f ss := by
  rw [List.map_map, PartialStatus.apply_eq_map]
  rfl

/-- Simultaneous recursive construction of `(≥_\gwpo, >_\gwpo)` for Definition
`def:gwpo-reduction-pair`. -/
private def gwpoPairAux (π : PartialStatus L)
    (sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop) :
    L.Term α → L.Term α → Prop × Prop
  | .var x, t =>
      (sqgtA (.var x) t ∨ (sqgeA (.var x) t ∧ .var x = t),
       sqgtA (.var x) t)
  | .func f ss, t =>
      let sub : Prop := ∃ i ∈ π.positions f, (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB (ss i) t).1
      let comp : Prop × Prop :=
        match t with
        | .var _ => (False, False)
        | .func g ts =>
            let hall : Prop := ∀ j ∈ π.positions g,
              (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB (.func f ss) (ts j)).2
            let lex := lexPairSub (s := .func f ss) (t := .func g ts)
              (fun u v _ ↦ gwpoPairAux π sqgeA sqgtA sqgeB sqgtB u v)
              ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
              ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)
            (hall ∧ (sqgtB (.func f ss) (.func g ts) ∨
              (sqgeB (.func f ss) (.func g ts) ∧ lex.1)),
             hall ∧ (sqgtB (.func f ss) (.func g ts) ∨
              (sqgeB (.func f ss) (.func g ts) ∧ lex.2)))
      (sqgtA (.func f ss) t ∨ (sqgeA (.func f ss) t ∧ (sub ∨ comp.1)),
       sqgtA (.func f ss) t ∨ (sqgeA (.func f ss) t ∧ (sub ∨ comp.2)))
termination_by s t => termSize s + termSize t
decreasing_by
  · exact Nat.add_lt_add_right (termSize_arg_lt f ss i) _
  · exact Nat.add_lt_add_left (termSize_arg_lt g ts j) _
  · assumption

/-- Weak generalized weighted path order `≥_\gwpo` with partial status `π`
(Definition `def:gwpo-reduction-pair`). -/
def gwpoPairGe (π : PartialStatus L) (sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB s t).1

/-- Strict generalized weighted path order `>_\gwpo` with partial status `π`
(Definition `def:gwpo-reduction-pair`). -/
def gwpoPairGt (π : PartialStatus L) (sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB s t).2

/-- Monotonic generalized weighted path order weak relation `≥_\mgwpo = ≥_A ∩ ≥_B ∩ ≥_\gwpo`
(Definition `def:gwpo-reduction-pair`). -/
def mgwpoPairGe (π : PartialStatus L)
    (geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop) (s t : L.Term α) : Prop :=
  geA s t ∧ geB s t ∧ gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t

/-- Unfolding characterization of `mgwpoPairGe`. -/
theorem mgwpoPairGe_iff {π : PartialStatus L}
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB s t ↔
      geA s t ∧ geB s t ∧ gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t := Iff.rfl

/-- Unfolding characterization of `gwpoPairGe` matching Definition `def:gwpo-reduction-pair`
verbatim. -/
theorem gwpoPairGe_iff {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t ↔
      sqgtA s t ∨
        (sqgeA s t ∧
          ((∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
              ∃ i ∈ π.positions f, gwpoPairGe π sqgeA sqgtA sqgeB sqgtB (ss i) t) ∨
            (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
              (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
              s = .func f ss ∧ t = .func g ts ∧
              (∀ j ∈ π.positions g, gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s (ts j)) ∧
              (sqgtB s t ∨
                (sqgeB s t ∧
                  LexGe (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB)
                    (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB)
                    (π.apply f ss) (π.apply g ts)))) ∨
            (∃ x : α, s = .var x ∧ s = t))) := by
  unfold gwpoPairGe gwpoPairGt
  cases s with
  | var x =>
    rw [gwpoPairAux.eq_def]
    constructor
    · rintro (h | ⟨hA, heq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hA, Or.inr (Or.inr ⟨x, rfl, heq⟩)⟩
    · rintro (h | ⟨hA, ⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩ | ⟨y, hEq, heq⟩⟩)
      · exact Or.inl h
      · cases hEq
      · cases hEq
      · cases hEq
        exact Or.inr ⟨hA, heq⟩
  | func f ss =>
    rw [gwpoPairAux.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (h | ⟨hA, hsub | hFalse⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, Or.inl ⟨_, f, ss, rfl, hsub⟩⟩
        · exact hFalse.elim
      · rintro (h | ⟨hA, ⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩ | ⟨_, hEq, _⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq
        · cases hEq
    | func g ts =>
      have hlex := (lexPairSub_iff (s := .func f ss) (t := .func g ts)
        (fun u v ↦ (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB u v).1)
        (fun u v ↦ (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB u v).2)
        ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)).1
      rw [map_subtype_positions, map_subtype_positions] at hlex
      constructor
      · rintro (h | ⟨hA, hsub | ⟨hall, hB | ⟨hB, hl⟩⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, Or.inl ⟨_, f, ss, rfl, hsub⟩⟩
        · exact Or.inr ⟨hA, Or.inr (Or.inl ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inl hB⟩)⟩
        · exact Or.inr ⟨hA, Or.inr (Or.inl
            ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩)⟩
      · rintro (h | ⟨hA, ⟨_, _, _, hEq, hsub⟩ |
          ⟨_, _, _, _, _, _, hEq1, hEq2, hall, hB | ⟨hB, hl⟩⟩ | ⟨_, hEq, _⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inl hB⟩⟩
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩⟩
        · cases hEq

/-- Unfolding characterization of `gwpoPairGt` matching Definition `def:gwpo-reduction-pair`
verbatim. -/
theorem gwpoPairGt_iff {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t ↔
      sqgtA s t ∨
        (sqgeA s t ∧
          ((∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
              ∃ i ∈ π.positions f, gwpoPairGe π sqgeA sqgtA sqgeB sqgtB (ss i) t) ∨
            (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
              (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
              s = .func f ss ∧ t = .func g ts ∧
              (∀ j ∈ π.positions g, gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s (ts j)) ∧
              (sqgtB s t ∨
                (sqgeB s t ∧
                  LexGt (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB)
                    (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB)
                    (π.apply f ss) (π.apply g ts)))))) := by
  unfold gwpoPairGe gwpoPairGt
  cases s with
  | var x =>
    rw [gwpoPairAux.eq_def]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, ⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩⟩)
      · exact h
      · cases hEq
      · cases hEq
  | func f ss =>
    rw [gwpoPairAux.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (h | ⟨hA, hsub | hFalse⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, Or.inl ⟨_, f, ss, rfl, hsub⟩⟩
        · exact hFalse.elim
      · rintro (h | ⟨hA, ⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq
    | func g ts =>
      have hlex := (lexPairSub_iff (s := .func f ss) (t := .func g ts)
        (fun u v ↦ (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB u v).1)
        (fun u v ↦ (gwpoPairAux π sqgeA sqgtA sqgeB sqgtB u v).2)
        ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)).2
      rw [map_subtype_positions, map_subtype_positions] at hlex
      constructor
      · rintro (h | ⟨hA, hsub | ⟨hall, hB | ⟨hB, hl⟩⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, Or.inl ⟨_, f, ss, rfl, hsub⟩⟩
        · exact Or.inr ⟨hA, Or.inr ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inl hB⟩⟩
        · exact Or.inr ⟨hA, Or.inr
            ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩⟩
      · rintro (h | ⟨hA, ⟨_, _, _, hEq, hsub⟩ |
          ⟨_, _, _, _, _, _, hEq1, hEq2, hall, hB | ⟨hB, hl⟩⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inl hB⟩⟩
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩⟩

/-- Strict `gwpoPairGt` implies weak `gwpoPairGe`. -/
theorem gwpoPairGt_to_ge {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α}
    (h : gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t) :
    gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t := by
  rcases gwpoPairGt_iff.mp h with h1 | ⟨hA, h2a | ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩⟩
  · exact gwpoPairGe_iff.mpr (Or.inl h1)
  · exact gwpoPairGe_iff.mpr (Or.inr ⟨hA, Or.inl h2a⟩)
  · refine gwpoPairGe_iff.mpr
      (Or.inr ⟨hA, Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, hall, ?_⟩)⟩)
    rcases hB with hBgt | ⟨hBge, hlex⟩
    · exact Or.inl hBgt
    · exact Or.inr ⟨hBge, hlex.to_lexGe⟩

/-- `gwpoPairGe s t` implies `sqgtA s t ∨ sqgeA s t`. -/
theorem gwpoPairGe_to_sqgtA_or_sqgeA {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α}
    (h : gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t) : sqgtA s t ∨ sqgeA s t := by
  rcases gwpoPairGe_iff.mp h with h1 | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Under `π`-simplicity of `sqgeA`, `ss i ≥_\gwpo t` for `i ∈ π(f)` yields `f(ss) >_\gwpo t`
directly without a separate `sqgeA` check. -/
theorem gwpoPairGt_of_arg_ge {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hsimp : π.IsSimple sqgeA)
    {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term α} {i : Fin m} {t : L.Term α}
    (hi : i ∈ π.positions f) (hge : gwpoPairGe π sqgeA sqgtA sqgeB sqgtB (ss i) t) :
    gwpoPairGt π sqgeA sqgtA sqgeB sqgtB (.func f ss) t := by
  rcases gwpoPairGe_to_sqgtA_or_sqgeA hge with hgtA | hgeA
  · exact gwpoPairGt_iff.mpr (Or.inl (hopA.ge_gt_trans (hsimp.rel f ss i hi) hgtA))
  · exact gwpoPairGt_iff.mpr
      (Or.inr ⟨hopA.ge_trans (hsimp.rel f ss i hi) hgeA, Or.inl ⟨m, f, ss, rfl, i, hi, hge⟩⟩)

/-- Reflexivity of `gwpoPairGe` whenever `sqgeA` is `π`-simple and `sqgeA, sqgeB` are reflexive. -/
theorem gwpoPairGe_refl {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hopB : IsOrderPair sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) (s : L.Term α) :
    gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s s := by
  induction s with
  | var x =>
    exact gwpoPairGe_iff.mpr (Or.inr ⟨hopA.ge_refl _, Or.inr (Or.inr ⟨x, rfl, rfl⟩)⟩)
  | func f ss ih =>
    refine gwpoPairGe_iff.mpr (Or.inr ⟨hopA.ge_refl _,
      Or.inr (Or.inl ⟨_, f, ss, _, f, ss, rfl, rfl, fun j hj ↦ ?_,
        Or.inr ⟨hopB.ge_refl _, ?_⟩⟩)⟩)
    · exact gwpoPairGt_of_arg_ge hopA hsimp hj (ih j)
    · refine lexGe_refl_of_forall fun u hu ↦ ?_
      rcases PartialStatus.mem_apply_iff.mp hu with ⟨i, _, rfl⟩
      exact ih i

/-- Joint transitivity and compatibility of `(gwpoPairGe, gwpoPairGt)`. -/
theorem gwpoPair_trans_compat {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hopB : IsOrderPair sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) (s t u : L.Term α) :
    (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
      gwpoPairGe π sqgeA sqgtA sqgeB sqgtB t u →
      gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s u) ∧
    (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
      gwpoPairGt π sqgeA sqgtA sqgeB sqgtB t u →
      gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u) ∧
    (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t →
      gwpoPairGe π sqgeA sqgtA sqgeB sqgtB t u →
      gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u) := by
  suffices ∀ k : ℕ, ∀ s t u : L.Term α, termSize s + termSize t + termSize u = k →
      (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
        gwpoPairGe π sqgeA sqgtA sqgeB sqgtB t u →
        gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s u) ∧
      (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB t u →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u) ∧
      (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t →
        gwpoPairGe π sqgeA sqgtA sqgeB sqgtB t u →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u) from
    this (termSize s + termSize t + termSize u) s t u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t u hsz
    -- Helper handling Case 1 (`sqgtA`) on either side.
    have hgtA_left : sqgtA s t → gwpoPairGe π sqgeA sqgtA sqgeB sqgtB t u →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u := by
      intro hst htu
      rcases gwpoPairGe_to_sqgtA_or_sqgeA htu with htu' | htu'
      · exact gwpoPairGt_iff.mpr (Or.inl (hopA.gt_trans hst htu'))
      · exact gwpoPairGt_iff.mpr (Or.inl (hopA.gt_ge_trans hst htu'))
    have hgtA_right : gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t → sqgtA t u →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s u := by
      intro hst htu
      rcases gwpoPairGe_to_sqgtA_or_sqgeA hst with hst' | hst'
      · exact gwpoPairGt_iff.mpr (Or.inl (hopA.gt_trans hst' htu))
      · exact gwpoPairGt_iff.mpr (Or.inl (hopA.ge_gt_trans hst' htu))
    -- Unified core for compound Case 2b vs Case 2b.
    have h2b_2b_aux :
        ∀ {m n p : ℕ} (f : L.Functions m) (ss : Fin m → L.Term α)
          (g : L.Functions n) (ts : Fin n → L.Term α)
          (h : L.Functions p) (us : Fin p → L.Term α),
          s = .func f ss → t = .func g ts → u = .func h us →
          sqgeA s t → sqgeA t u →
          gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
          (∀ l ∈ π.positions h, gwpoPairGt π sqgeA sqgtA sqgeB sqgtB t (us l)) →
          (∀ l ∈ π.positions h, gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s (us l)) := by
      rintro m n p f ss g ts h us rfl rfl rfl _ _ hst hallt l hl
      have hlt : termSize (.func f ss) + termSize (.func g ts) + termSize (us l) < k := by
        linarith [termSize_arg_lt h us l]
      exact (ih _ hlt _ _ _ rfl).2.1 hst (hallt l hl)
    have hlex_mem_ge_ge :
        ∀ {m n p : ℕ} (f : L.Functions m) (ss : Fin m → L.Term α)
          (g : L.Functions n) (ts : Fin n → L.Term α)
          (h : L.Functions p) (us : Fin p → L.Term α),
          s = .func f ss → t = .func g ts → u = .func h us →
          (∀ a ∈ π.apply f ss, ∀ b ∈ π.apply g ts, ∀ c ∈ π.apply h us,
            gwpoPairGe π sqgeA sqgtA sqgeB sqgtB a b →
            gwpoPairGe π sqgeA sqgtA sqgeB sqgtB b c →
            gwpoPairGe π sqgeA sqgtA sqgeB sqgtB a c) ∧
          (∀ a ∈ π.apply f ss, ∀ b ∈ π.apply g ts, ∀ c ∈ π.apply h us,
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB a b →
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB b c →
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB a c) ∧
          (∀ a ∈ π.apply f ss, ∀ b ∈ π.apply g ts, ∀ c ∈ π.apply h us,
            gwpoPairGe π sqgeA sqgtA sqgeB sqgtB a b →
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB b c →
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB a c) ∧
          (∀ a ∈ π.apply f ss, ∀ b ∈ π.apply g ts, ∀ c ∈ π.apply h us,
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB a b →
            gwpoPairGe π sqgeA sqgtA sqgeB sqgtB b c →
            gwpoPairGt π sqgeA sqgtA sqgeB sqgtB a c) := by
      rintro m n p f ss g ts h us rfl rfl rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a ha b hb c hc h1 h2
        rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hc with ⟨l, _, rfl⟩
        have hlt : termSize (ss i) + termSize (ts j) + termSize (us l) < k := by
          linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j, termSize_arg_lt h us l]
        exact (ih _ hlt _ _ _ rfl).1 h1 h2
      · intro a ha b hb c hc h1 h2
        rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hc with ⟨l, _, rfl⟩
        have hlt : termSize (ss i) + termSize (ts j) + termSize (us l) < k := by
          linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j, termSize_arg_lt h us l]
        exact (ih _ hlt _ _ _ rfl).2.2 h1 (gwpoPairGt_to_ge h2)
      · intro a ha b hb c hc h1 h2
        rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hc with ⟨l, _, rfl⟩
        have hlt : termSize (ss i) + termSize (ts j) + termSize (us l) < k := by
          linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j, termSize_arg_lt h us l]
        exact (ih _ hlt _ _ _ rfl).2.1 h1 h2
      · intro a ha b hb c hc h1 h2
        rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
        rcases PartialStatus.mem_apply_iff.mp hc with ⟨l, _, rfl⟩
        have hlt : termSize (ss i) + termSize (ts j) + termSize (us l) < k := by
          linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j, termSize_arg_lt h us l]
        exact (ih _ hlt _ _ _ rfl).2.2 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · -- (1) `ge · ge → ge`
      intro hst htu
      rcases gwpoPairGe_iff.mp hst with hgtA | ⟨hgeA1, hst2⟩
      · exact gwpoPairGt_to_ge (hgtA_left hgtA htu)
      · rcases gwpoPairGe_iff.mp htu with hgtA2 | ⟨hgeA2, htu2⟩
        · exact gwpoPairGt_to_ge (hgtA_right hst hgtA2)
        · rcases hst2 with ⟨m, f, ss, rfl, i, hi, hsi⟩ |
            ⟨m, f, ss, n, g, ts, rfl, rfl, halls, hB1⟩ | ⟨x, rfl, heq⟩
          · have hlt : termSize (ss i) + termSize t + termSize u < k := by
              linarith [termSize_arg_lt f ss i]
            exact gwpoPairGt_to_ge
              (gwpoPairGt_of_arg_ge hopA hsimp hi ((ih _ hlt _ _ _ rfl).1 hsi htu))
          · rcases htu2 with ⟨n', g', ts', hEq, j, hj, htj⟩ |
              ⟨n', g', ts', p, h, us, hEq, rfl, hallt, hB2⟩ | ⟨y, hEq, _⟩
            · cases hEq
              have hlt : termSize (.func f ss) + termSize (ts j) + termSize u < k := by
                linarith [termSize_arg_lt g ts j]
              exact gwpoPairGt_to_ge ((ih _ hlt _ _ _ rfl).2.2 (halls j hj) htj)
            · cases hEq
              have hall_su := h2b_2b_aux f ss g ts h us rfl rfl rfl hgeA1 hgeA2 hst hallt
              refine gwpoPairGe_iff.mpr (Or.inr ⟨hopA.ge_trans hgeA1 hgeA2,
                Or.inr (Or.inl ⟨m, f, ss, p, h, us, rfl, rfl, hall_su, ?_⟩)⟩)
              rcases hB1 with hgt1 | ⟨hge1, hlex1⟩ <;> rcases hB2 with hgt2 | ⟨hge2, hlex2⟩
              · exact Or.inl (hopB.gt_trans hgt1 hgt2)
              · exact Or.inl (hopB.gt_ge_trans hgt1 hge2)
              · exact Or.inl (hopB.ge_gt_trans hge1 hgt2)
              · obtain ⟨c1, c2, c3, c4⟩ := hlex_mem_ge_ge f ss g ts h us rfl rfl rfl
                exact Or.inr ⟨hopB.ge_trans hge1 hge2, hlex1.trans_of_mem c1 c2 c3 c4 hlex2⟩
            · cases hEq
          · rwa [heq]
    · -- (2) `ge · gt → gt`
      intro hst htu
      rcases gwpoPairGe_iff.mp hst with hgtA | ⟨hgeA1, hst2⟩
      · exact hgtA_left hgtA (gwpoPairGt_to_ge htu)
      · rcases gwpoPairGt_iff.mp htu with hgtA2 | ⟨hgeA2, htu2⟩
        · exact hgtA_right hst hgtA2
        · rcases hst2 with ⟨m, f, ss, rfl, i, hi, hsi⟩ |
            ⟨m, f, ss, n, g, ts, rfl, rfl, halls, hB1⟩ | ⟨x, rfl, heq⟩
          · have hlt : termSize (ss i) + termSize t + termSize u < k := by
              linarith [termSize_arg_lt f ss i]
            exact gwpoPairGt_of_arg_ge hopA hsimp hi
              ((ih _ hlt _ _ _ rfl).1 hsi (gwpoPairGt_to_ge htu))
          · rcases htu2 with ⟨n', g', ts', hEq, j, hj, htj⟩ |
              ⟨n', g', ts', p, h, us, hEq, rfl, hallt, hB2⟩
            · cases hEq
              have hlt : termSize (.func f ss) + termSize (ts j) + termSize u < k := by
                linarith [termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ _ rfl).2.2 (halls j hj) htj
            · cases hEq
              have hall_su := h2b_2b_aux f ss g ts h us rfl rfl rfl hgeA1 hgeA2 hst hallt
              refine gwpoPairGt_iff.mpr (Or.inr ⟨hopA.ge_trans hgeA1 hgeA2,
                Or.inr ⟨m, f, ss, p, h, us, rfl, rfl, hall_su, ?_⟩⟩)
              rcases hB1 with hgt1 | ⟨hge1, hlex1⟩ <;> rcases hB2 with hgt2 | ⟨hge2, hlex2⟩
              · exact Or.inl (hopB.gt_trans hgt1 hgt2)
              · exact Or.inl (hopB.gt_ge_trans hgt1 hge2)
              · exact Or.inl (hopB.ge_gt_trans hge1 hgt2)
              · obtain ⟨c1, c2, c3, c4⟩ := hlex_mem_ge_ge f ss g ts h us rfl rfl rfl
                exact Or.inr ⟨hopB.ge_trans hge1 hge2, hlex1.trans_lexGt_of_mem c1 c2 c3 c4 hlex2⟩
          · rwa [heq]
    · -- (3) `gt · ge → gt`
      intro hst htu
      rcases gwpoPairGt_iff.mp hst with hgtA | ⟨hgeA1, hst2⟩
      · exact hgtA_left hgtA htu
      · rcases gwpoPairGe_iff.mp htu with hgtA2 | ⟨hgeA2, htu2⟩
        · exact hgtA_right (gwpoPairGt_to_ge hst) hgtA2
        · rcases hst2 with ⟨m, f, ss, rfl, i, hi, hsi⟩ |
            ⟨m, f, ss, n, g, ts, rfl, rfl, halls, hB1⟩
          · have hlt : termSize (ss i) + termSize t + termSize u < k := by
              linarith [termSize_arg_lt f ss i]
            exact gwpoPairGt_of_arg_ge hopA hsimp hi ((ih _ hlt _ _ _ rfl).1 hsi htu)
          · rcases htu2 with ⟨n', g', ts', hEq, j, hj, htj⟩ |
              ⟨n', g', ts', p, h, us, hEq, rfl, hallt, hB2⟩ | ⟨y, hEq, _⟩
            · cases hEq
              have hlt : termSize (.func f ss) + termSize (ts j) + termSize u < k := by
                linarith [termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ _ rfl).2.2 (halls j hj) htj
            · cases hEq
              have hall_su :=
                h2b_2b_aux f ss g ts h us rfl rfl rfl hgeA1 hgeA2 (gwpoPairGt_to_ge hst) hallt
              refine gwpoPairGt_iff.mpr (Or.inr ⟨hopA.ge_trans hgeA1 hgeA2,
                Or.inr ⟨m, f, ss, p, h, us, rfl, rfl, hall_su, ?_⟩⟩)
              rcases hB1 with hgt1 | ⟨hge1, hlex1⟩ <;> rcases hB2 with hgt2 | ⟨hge2, hlex2⟩
              · exact Or.inl (hopB.gt_trans hgt1 hgt2)
              · exact Or.inl (hopB.gt_ge_trans hgt1 hge2)
              · exact Or.inl (hopB.ge_gt_trans hge1 hgt2)
              · obtain ⟨c1, c2, c3, c4⟩ := hlex_mem_ge_ge f ss g ts h us rfl rfl rfl
                exact Or.inr ⟨hopB.ge_trans hge1 hge2, hlex1.trans_lexGe_of_mem c1 c2 c3 c4 hlex2⟩
            · cases hEq

/-- Irreflexivity of `gwpoPairGt`. -/
theorem gwpoPairGt_irrefl {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hopB : IsOrderPair sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) (s : L.Term α) :
    ¬ gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s s := by
  induction s with
  | var x =>
    intro h
    rcases gwpoPairGt_iff.mp h with h1 | ⟨_, ⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩⟩
    · exact hopA.gt_irrefl _ h1
    · cases hEq
    · cases hEq
  | func f ss ih =>
    intro h
    rcases gwpoPairGt_iff.mp h with h1 | ⟨_, ⟨_, _, _, hEq, i, hi, hsi⟩ |
      ⟨_, _, _, _, _, _, hEq1, hEq2, _, hBgt | ⟨_, hlex⟩⟩⟩
    · exact hopA.gt_irrefl _ h1
    · cases hEq
      have hsub : gwpoPairGt π sqgeA sqgtA sqgeB sqgtB (.func f ss) (ss i) :=
        gwpoPairGt_of_arg_ge hopA hsimp hi (gwpoPairGe_refl hopA hopB hsimp (ss i))
      exact ih i ((gwpoPair_trans_compat hopA hopB hsimp _ _ _).2.1 hsi hsub)
    · cases hEq1; cases hEq2
      exact hopB.gt_irrefl _ hBgt
    · cases hEq1; cases hEq2
      refine not_lexGt_self (fun u hu ↦ ?_) hlex
      rcases PartialStatus.mem_apply_iff.mp hu with ⟨i, _, rfl⟩
      exact ih i

/-- `(gwpoPairGe, gwpoPairGt)` is an order pair whenever `sqgeA` is `π`-simple. -/
theorem gwpoPair_isOrderPair {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hopB : IsOrderPair sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    IsOrderPair (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB)
      (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB) where
  ge_refl := gwpoPairGe_refl hopA hopB hsimp
  ge_trans _ _ _ h1 h2 := (gwpoPair_trans_compat hopA hopB hsimp _ _ _).1 h1 h2
  gt_irrefl := gwpoPairGt_irrefl hopA hopB hsimp
  gt_trans _ _ _ h1 h2 :=
    (gwpoPair_trans_compat hopA hopB hsimp _ _ _).2.2 h1 (gwpoPairGt_to_ge h2)
  ge_gt_trans _ _ _ h1 h2 := (gwpoPair_trans_compat hopA hopB hsimp _ _ _).2.1 h1 h2
  gt_ge_trans _ _ _ h1 h2 := (gwpoPair_trans_compat hopA hopB hsimp _ _ _).2.2 h1 h2

/-- Both `gwpoPairGe` and `gwpoPairGt` are closed under substitutions. -/
theorem gwpoPair_closedUnderSubst {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hopB : IsOrderPair sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA)
    (hgeA : ClosedUnderSubst sqgeA) (hgtA : ClosedUnderSubst sqgtA)
    (hgeB : ClosedUnderSubst sqgeB) (hgtB : ClosedUnderSubst sqgtB) :
    ClosedUnderSubst (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB) ∧
    ClosedUnderSubst (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB) := by
  have main : ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k → ∀ σ : α → L.Term α,
      (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
        gwpoPairGe π sqgeA sqgtA sqgeB sqgtB (s.subst σ) (t.subst σ)) ∧
      (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB (s.subst σ) (t.subst σ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s t hsz σ
      refine ⟨?_, ?_⟩
      · intro hst
        rcases gwpoPairGe_iff.mp hst with h1 | ⟨hA, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
          ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩ | ⟨x, rfl, heq⟩⟩
        · exact gwpoPairGe_iff.mpr (Or.inl (hgtA.apply σ h1))
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact gwpoPairGe_iff.mpr (Or.inr ⟨hgeA.apply σ hA,
            Or.inl ⟨m, f, fun j ↦ (ss j).subst σ, rfl, i, hi, (ih _ hlt _ _ rfl σ).1 hsi⟩⟩)
        · refine gwpoPairGe_iff.mpr (Or.inr ⟨hgeA.apply σ hA,
            Or.inr (Or.inl ⟨m, f, fun i ↦ (ss i).subst σ, n, g, fun j ↦ (ts j).subst σ,
              rfl, rfl, fun j hj ↦ ?_, ?_⟩)⟩)
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl σ).2 (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl (hgtB.apply σ hBgt)
            · refine Or.inr ⟨hgeB.apply σ hBge, ?_⟩
              rw [← π.map_apply f ss (·.subst σ), ← π.map_apply g ts (·.subst σ)]
              refine hlex.map (·.subst σ) (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl σ).1 hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl σ).2 hab
        · rw [← heq]
          exact gwpoPairGe_refl hopA hopB hsimp _
      · intro hst
        rcases gwpoPairGt_iff.mp hst with h1 | ⟨hA, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
          ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩⟩
        · exact gwpoPairGt_iff.mpr (Or.inl (hgtA.apply σ h1))
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact gwpoPairGt_iff.mpr (Or.inr ⟨hgeA.apply σ hA,
            Or.inl ⟨m, f, fun j ↦ (ss j).subst σ, rfl, i, hi, (ih _ hlt _ _ rfl σ).1 hsi⟩⟩)
        · refine gwpoPairGt_iff.mpr (Or.inr ⟨hgeA.apply σ hA,
            Or.inr ⟨m, f, fun i ↦ (ss i).subst σ, n, g, fun j ↦ (ts j).subst σ,
              rfl, rfl, fun j hj ↦ ?_, ?_⟩⟩)
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl σ).2 (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl (hgtB.apply σ hBgt)
            · refine Or.inr ⟨hgeB.apply σ hBge, ?_⟩
              rw [← π.map_apply f ss (·.subst σ), ← π.map_apply g ts (·.subst σ)]
              refine hlex.map (·.subst σ) (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl σ).1 hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl σ).2 hab
  exact ⟨closedUnderSubst_iff.mpr fun s t σ h ↦ (main _ s t rfl σ).1 h,
    closedUnderSubst_iff.mpr fun s t σ h ↦ (main _ s t rfl σ).2 h⟩

/-- `mgwpoPairGe` is closed under contexts. -/
theorem mgwpoPairGe_closedUnderContext {π : PartialStatus L}
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    ClosedUnderContext (mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB) := by
  rw [closedUnderContext_iff_arg]
  intro n f ts i u hiu
  refine ⟨closedUnderContext_iff_arg.mp hA.rewritePreorder.closedUnderContext f ts i hiu.1,
    closedUnderContext_iff_arg.mp hB.rewritePreorder.closedUnderContext f ts i hiu.2.1, ?_⟩
  refine gwpoPairGe_iff.mpr (Or.inr ⟨hA.harmonious.apply f ts i hiu.1,
    Or.inr (Or.inl ⟨n, f, ts, n, f, Function.update ts i u, rfl, rfl, fun j hj ↦ ?_,
      Or.inr ⟨hB.harmonious.apply f ts i hiu.2.1, ?_⟩⟩)⟩)
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact gwpoPairGt_of_arg_ge hA.orderPair hsimp hj hiu.2.2
    · rw [Function.update_of_ne hji]
      exact gwpoPairGt_of_arg_ge hA.orderPair hsimp hj
        (gwpoPairGe_refl hA.orderPair hB.orderPair hsimp (ts j))
  · refine lexGe_of_forall₂ ?_
    simp only [PartialStatus.apply_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact hiu.2.2
    · rw [Function.update_of_ne hji]
      exact gwpoPairGe_refl hA.orderPair hB.orderPair hsimp (ts j)

/-- Well-foundedness of `gwpoPairGt` on any bounded-arity signature when `sqgeA` is `π`-simple. -/
theorem gwpoPairGt_terminating (hL : HasBoundedArity L) {π : PartialStatus L}
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    Terminating (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB) := by
  obtain ⟨K, hK⟩ := hasBoundedArity_iff.mp hL
  let ge := gwpoPairGe π sqgeA sqgtA sqgeB sqgtB
  let gt := gwpoPairGt π sqgeA sqgtA sqgeB sqgtB
  have hop : IsOrderPair ge gt := gwpoPair_isOrderPair hA.orderPair hB.orderPair hsimp
  have hsn_var : ∀ x : α, SN gt (.var x) := by
    intro x
    refine SN.intro fun t ht ↦ ?_
    rcases gwpoPairGt_iff.mp ht with hgtA | ⟨_, ⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩⟩
    · exact (not_rel_of_var_of_stable_terminating hA.sqgt_closedUnderSubst hA.terminating
        x t hgtA).elim
    · cases hEq
    · cases hEq
  let LexStep : List {x : L.Term α // SN gt x} → List {x : L.Term α // SN gt x} → Prop :=
    fun l' l ↦ l'.length ≤ K ∧ LexGt ge gt (l.map Subtype.val) (l'.map Subtype.val)
  have hlexAcc : ∀ l : List {x : L.Term α // SN gt x}, l.length ≤ K → Acc LexStep l :=
    acc_lexGt_of_length_le hop K
  have aux : ∀ a : L.Term α, SN sqgtA a →
      ∀ b : L.Term α, SN sqgtB b →
      ∀ l : List {u : L.Term α // SN gt u}, Acc LexStep l →
      ∀ {m : ℕ} (f : L.Functions m) (ss : Fin m → L.Term α),
        sqgeA a (.func f ss) → sqgeB b (.func f ss) →
        l.map Subtype.val = π.apply f ss →
        SN gt (.func f ss) := by
    intro a ha
    induction ha with
    | intro a _ iha =>
      intro b hb
      induction hb with
      | intro b _ ihb =>
        intro l hl
        induction hl with
        | intro l _ ihl =>
          intro m f ss has hbs hlEq
          have hsn_ss : ∀ i ∈ π.positions f, SN gt (ss i) := by
            intro i hi
            have hmem : ss i ∈ l.map Subtype.val := by
              rw [hlEq]
              exact PartialStatus.mem_apply_iff.mpr ⟨i, hi, rfl⟩
            rcases List.mem_map.mp hmem with ⟨⟨u, hu⟩, _, rfl⟩
            exact hu
          refine SN.intro fun t hst ↦ ?_
          induction t with
          | var y => exact hsn_var y
          | func g ts ih_t =>
            have mkList : (∀ j ∈ π.positions g, SN gt (ts j)) →
                ∃ l' : List {u : L.Term α // SN gt u},
                  l'.length ≤ K ∧ l'.map Subtype.val = π.apply g ts := by
              intro hsn_ts
              let l' : List {u : L.Term α // SN gt u} :=
                (π.positions g).pmap (fun j hj ↦ ⟨ts j, hsn_ts j hj⟩) (fun _ hj ↦ hj)
              refine ⟨l', ?_, ?_⟩
              · rw [List.length_pmap]
                exact le_trans (π.length_positions_le g) (hK g)
              · rw [List.map_pmap, PartialStatus.apply_eq_map]
                simp only [List.pmap_eq_map]
            rcases gwpoPairGt_iff.mp hst with hgtA | ⟨hgeA, ⟨_, _, _, hEq, i, hi, hsi⟩ |
              ⟨_, _, _, _, _, _, hEq1, hEq2, hall, hBcase⟩⟩
            · have hsn_ts : ∀ j ∈ π.positions g, SN gt (ts j) := by
                intro j hj
                have hgt_tj : sqgtA (.func f ss) (ts j) :=
                  hA.orderPair.gt_ge_trans hgtA (hsimp.rel g ts j hj)
                exact ih_t j (gwpoPairGt_iff.mpr (Or.inl hgt_tj))
              obtain ⟨l', hl'len, hl'map⟩ := mkList hsn_ts
              exact iha (.func g ts) (hA.orderPair.ge_gt_trans has hgtA)
                (.func g ts) (hB.terminating.apply _) l' (hlexAcc l' hl'len)
                g ts (hA.orderPair.ge_refl _) (hB.orderPair.ge_refl _) hl'map
            · cases hEq
              exact sn_of_ge hop (hsn_ss i hi) hsi
            · cases hEq1; cases hEq2
              have hsn_ts : ∀ j ∈ π.positions g, SN gt (ts j) := fun j hj ↦ ih_t j (hall j hj)
              obtain ⟨l', hl'len, hl'map⟩ := mkList hsn_ts
              rcases hBcase with hBgt | ⟨hBge, hlex⟩
              · exact ihb (.func g ts) (hB.orderPair.ge_gt_trans hbs hBgt)
                  l' (hlexAcc l' hl'len) g ts
                  (hA.orderPair.ge_trans has hgeA) (hB.orderPair.ge_refl _) hl'map
              · have hstep : LexStep l' l := by
                  refine ⟨hl'len, ?_⟩
                  rw [hlEq, hl'map]
                  exact hlex
                exact ihl l' hstep g ts
                  (hA.orderPair.ge_trans has hgeA) (hB.orderPair.ge_trans hbs hBge) hl'map
  refine Terminating.iff_forall_sn.mpr fun s ↦ ?_
  induction s with
  | var x => exact hsn_var x
  | func f ss ih =>
    let l : List {u : L.Term α // SN gt u} := (π.positions f).map fun i ↦ ⟨ss i, ih i⟩
    have hllen : l.length ≤ K := by
      rw [List.length_map]
      exact le_trans (π.length_positions_le f) (hK f)
    have hlmap : l.map Subtype.val = π.apply f ss := by
      rw [List.map_map, PartialStatus.apply_eq_map]
      rfl
    exact aux (.func f ss) (hA.terminating.apply _) (.func f ss) (hB.terminating.apply _)
      l (hlexAcc l hllen) f ss (hA.orderPair.ge_refl _) (hB.orderPair.ge_refl _) hlmap

/-- **Theorem `thm:gwpo-reduction-pair`**: For a partial status `π` and reduction triples
`(≥_A, ⊒_A, ⊐_A)` and `(≥_B, ⊒_B, ⊐_B)` on a bounded-arity (hence any finite) signature, if
`⊒_A` is simple with respect to `π`, then `(≥_\mgwpo, >_\gwpo)` is a reduction pair. -/
theorem isReductionPair_mgwpoPair (hL : HasBoundedArity L) {π : PartialStatus L}
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    IsReductionPair (mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB)
      (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB) := by
  have hop := gwpoPair_isOrderPair (π := π) hA.orderPair hB.orderPair hsimp
  have hsub := gwpoPair_closedUnderSubst (π := π) hA.orderPair hB.orderPair hsimp
    hA.sqge_closedUnderSubst hA.sqgt_closedUnderSubst
    hB.sqge_closedUnderSubst hB.sqgt_closedUnderSubst
  have hrw : IsRewritePreorder (mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB) :=
    { refl := fun s ↦ ⟨hA.rewritePreorder.refl s, hB.rewritePreorder.refl s, hop.ge_refl s⟩
      trans := fun _ _ _ h1 h2 ↦
        ⟨hA.rewritePreorder.trans h1.1 h2.1,
          hB.rewritePreorder.trans h1.2.1 h2.2.1,
          hop.ge_trans h1.2.2 h2.2.2⟩
      closedUnderSubst := closedUnderSubst_iff.mpr fun _ _ σ h ↦
        ⟨hA.rewritePreorder.closedUnderSubst.apply σ h.1,
          hB.rewritePreorder.closedUnderSubst.apply σ h.2.1,
          hsub.1.apply σ h.2.2⟩
      closedUnderContext := mgwpoPairGe_closedUnderContext hA hB hsimp }
  refine
    { orderPair :=
        { ge_refl := hrw.refl
          ge_trans := hrw.trans
          gt_irrefl := hop.gt_irrefl
          gt_trans := hop.gt_trans
          ge_gt_trans := fun _ _ _ h1 h2 ↦ hop.ge_gt_trans h1.2.2 h2
          gt_ge_trans := fun _ _ _ h1 h2 ↦ hop.gt_ge_trans h1 h2.2.2 }
      rewritePreorder := hrw
      terminating := gwpoPairGt_terminating hL hA hB hsimp
      gt_closedUnderSubst := hsub.2 }

/-! ### Semantic Path Order as a Reduction Pair (Definition `def:spo-reduction-pair`) -/

/-- Simultaneous recursive construction of `(≥_\spo, >_\spo)` for Definition
`def:spo-reduction-pair`. -/
private def spoPairAux (π : PartialStatus L) (sqge sqgt : L.Term α → L.Term α → Prop) :
    L.Term α → L.Term α → Prop × Prop
  | .var x, t => (.var x = t, False)
  | .func f ss, t =>
      let sub : Prop := ∃ i ∈ π.positions f, (spoPairAux π sqge sqgt (ss i) t).1
      let comp : Prop × Prop :=
        match t with
        | .var _ => (False, False)
        | .func g ts =>
            let hall : Prop := ∀ j ∈ π.positions g,
              (spoPairAux π sqge sqgt (.func f ss) (ts j)).2
            let lex := lexPairSub (s := .func f ss) (t := .func g ts)
              (fun u v _ ↦ spoPairAux π sqge sqgt u v)
              ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
              ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)
            (hall ∧ (sqgt (.func f ss) (.func g ts) ∨
              (sqge (.func f ss) (.func g ts) ∧ lex.1)),
             hall ∧ (sqgt (.func f ss) (.func g ts) ∨
              (sqge (.func f ss) (.func g ts) ∧ lex.2)))
      (sub ∨ comp.1, sub ∨ comp.2)
termination_by s t => termSize s + termSize t
decreasing_by
  · exact Nat.add_lt_add_right (termSize_arg_lt f ss i) _
  · exact Nat.add_lt_add_left (termSize_arg_lt g ts j) _
  · assumption

/-- Weak semantic path order `≥_\spo` with partial status `π`
(Definition `def:spo-reduction-pair`). -/
def spoPairGe (π : PartialStatus L) (sqge sqgt : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  (spoPairAux π sqge sqgt s t).1

/-- Strict semantic path order `>_\spo` with partial status `π`
(Definition `def:spo-reduction-pair`). -/
def spoPairGt (π : PartialStatus L) (sqge sqgt : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  (spoPairAux π sqge sqgt s t).2

/-- Monotonic semantic path order weak relation `≥_\mspo = ≥ ∩ ≥_\spo`
(Definition `def:spo-reduction-pair`). -/
def mspoPairGe (π : PartialStatus L) (ge sqge sqgt : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  ge s t ∧ spoPairGe π sqge sqgt s t

/-- Unfolding characterization of `mspoPairGe`. -/
theorem mspoPairGe_iff {π : PartialStatus L} {ge sqge sqgt : L.Term α → L.Term α → Prop}
    {s t : L.Term α} :
    mspoPairGe π ge sqge sqgt s t ↔ ge s t ∧ spoPairGe π sqge sqgt s t := Iff.rfl

/-- Unfolding characterization of `spoPairGe` matching Definition `def:spo-reduction-pair`
verbatim. -/
theorem spoPairGe_iff {π : PartialStatus L} {sqge sqgt : L.Term α → L.Term α → Prop}
    {s t : L.Term α} :
    spoPairGe π sqge sqgt s t ↔
      (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
          ∃ i ∈ π.positions f, spoPairGe π sqge sqgt (ss i) t) ∨
        (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
          (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
          s = .func f ss ∧ t = .func g ts ∧
          (∀ j ∈ π.positions g, spoPairGt π sqge sqgt s (ts j)) ∧
          (sqgt s t ∨
            (sqge s t ∧
              LexGe (spoPairGe π sqge sqgt) (spoPairGt π sqge sqgt)
                (π.apply f ss) (π.apply g ts)))) ∨
        (∃ x : α, s = .var x ∧ s = t) := by
  unfold spoPairGe spoPairGt
  cases s with
  | var x =>
    rw [spoPairAux.eq_def]
    constructor
    · intro heq; exact Or.inr (Or.inr ⟨x, rfl, heq⟩)
    · rintro (⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩ | ⟨y, hEq, heq⟩)
      · cases hEq
      · cases hEq
      · cases hEq
        exact heq
  | func f ss =>
    rw [spoPairAux.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (hsub | hFalse)
        · exact Or.inl ⟨_, f, ss, rfl, hsub⟩
        · exact hFalse.elim
      · rintro (⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩ | ⟨_, hEq, _⟩)
        · cases hEq; exact Or.inl hsub
        · cases hEq
        · cases hEq
    | func g ts =>
      have hlex := (lexPairSub_iff (s := .func f ss) (t := .func g ts)
        (fun u v ↦ (spoPairAux π sqge sqgt u v).1)
        (fun u v ↦ (spoPairAux π sqge sqgt u v).2)
        ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)).1
      rw [map_subtype_positions, map_subtype_positions] at hlex
      constructor
      · rintro (hsub | ⟨hall, hB | ⟨hB, hl⟩⟩)
        · exact Or.inl ⟨_, f, ss, rfl, hsub⟩
        · exact Or.inr (Or.inl ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inl hB⟩)
        · exact Or.inr (Or.inl ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩)
      · rintro (⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, hEq1, hEq2, hall, hB | ⟨hB, hl⟩⟩ |
          ⟨_, hEq, _⟩)
        · cases hEq; exact Or.inl hsub
        · cases hEq1; cases hEq2; exact Or.inr ⟨hall, Or.inl hB⟩
        · cases hEq1; cases hEq2; exact Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩
        · cases hEq

/-- Unfolding characterization of `spoPairGt` matching Definition `def:spo-reduction-pair`
verbatim. -/
theorem spoPairGt_iff {π : PartialStatus L} {sqge sqgt : L.Term α → L.Term α → Prop}
    {s t : L.Term α} :
    spoPairGt π sqge sqgt s t ↔
      (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
          ∃ i ∈ π.positions f, spoPairGe π sqge sqgt (ss i) t) ∨
        (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
          (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
          s = .func f ss ∧ t = .func g ts ∧
          (∀ j ∈ π.positions g, spoPairGt π sqge sqgt s (ts j)) ∧
          (sqgt s t ∨
            (sqge s t ∧
              LexGt (spoPairGe π sqge sqgt) (spoPairGt π sqge sqgt)
                (π.apply f ss) (π.apply g ts)))) := by
  unfold spoPairGe spoPairGt
  cases s with
  | var x =>
    rw [spoPairAux.eq_def]
    constructor
    · intro h; exact h.elim
    · rintro (⟨_, _, _, hEq, _⟩ | ⟨_, _, _, _, _, _, hEq, _⟩)
      · cases hEq
      · cases hEq
  | func f ss =>
    rw [spoPairAux.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (hsub | hFalse)
        · exact Or.inl ⟨_, f, ss, rfl, hsub⟩
        · exact hFalse.elim
      · rintro (⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩)
        · cases hEq; exact Or.inl hsub
        · cases hEq
    | func g ts =>
      have hlex := (lexPairSub_iff (s := .func f ss) (t := .func g ts)
        (fun u v ↦ (spoPairAux π sqge sqgt u v).1)
        (fun u v ↦ (spoPairAux π sqge sqgt u v).2)
        ((π.positions f).map fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        ((π.positions g).map fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)).2
      rw [map_subtype_positions, map_subtype_positions] at hlex
      constructor
      · rintro (hsub | ⟨hall, hB | ⟨hB, hl⟩⟩)
        · exact Or.inl ⟨_, f, ss, rfl, hsub⟩
        · exact Or.inr ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inl hB⟩
        · exact Or.inr ⟨_, f, ss, _, g, ts, rfl, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩
      · rintro (⟨_, _, _, hEq, hsub⟩ | ⟨_, _, _, _, _, _, hEq1, hEq2, hall, hB | ⟨hB, hl⟩⟩)
        · cases hEq; exact Or.inl hsub
        · cases hEq1; cases hEq2; exact Or.inr ⟨hall, Or.inl hB⟩
        · cases hEq1; cases hEq2; exact Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩

/-- `(spoPairGe, spoPairGt)` coincides with `(gwpoPairGe, gwpoPairGt)` using the trivial first
pair `(T × T, ∅)`. -/
theorem spoPair_iff_gwpoPair_trivial (π : PartialStatus L)
    (sqge sqgt : L.Term α → L.Term α → Prop) (s t : L.Term α) :
    (spoPairGe π sqge sqgt s t ↔
      gwpoPairGe π (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt s t) ∧
    (spoPairGt π sqge sqgt s t ↔
      gwpoPairGt π (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt s t) := by
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (spoPairGe π sqge sqgt s t ↔
        gwpoPairGe π (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt s t) ∧
      (spoPairGt π sqge sqgt s t ↔
        gwpoPairGt π (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz
    refine ⟨?_, ?_⟩
    · rw [spoPairGe_iff, gwpoPairGe_iff]
      constructor
      · rintro (⟨m, f, ss, rfl, i, hi, hsi⟩ |
          ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩ | ⟨x, rfl, heq⟩)
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact Or.inr ⟨trivial, Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1.mp hsi⟩⟩
        · refine Or.inr ⟨trivial, Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩)⟩
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2.mp (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl hBgt
            · refine Or.inr ⟨hBge, hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)⟩
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1.mp hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2.mp hab
        · exact Or.inr ⟨trivial, Or.inr (Or.inr ⟨x, rfl, heq⟩)⟩
      · rintro (hFalse | ⟨_, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
          ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩ | ⟨x, rfl, heq⟩⟩)
        · exact hFalse.elim
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1.mpr hsi⟩
        · refine Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩)
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2.mpr (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl hBgt
            · refine Or.inr ⟨hBge, hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)⟩
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1.mpr hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2.mpr hab
        · exact Or.inr (Or.inr ⟨x, rfl, heq⟩)
    · rw [spoPairGt_iff, gwpoPairGt_iff]
      constructor
      · rintro (⟨m, f, ss, rfl, i, hi, hsi⟩ | ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩)
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact Or.inr ⟨trivial, Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1.mp hsi⟩⟩
        · refine Or.inr ⟨trivial, Or.inr ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩⟩
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2.mp (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl hBgt
            · refine Or.inr ⟨hBge, hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)⟩
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1.mp hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2.mp hab
      · rintro (hFalse | ⟨_, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
          ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩⟩)
        · exact hFalse.elim
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1.mpr hsi⟩
        · refine Or.inr ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩
          · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2.mpr (hall j hj)
          · rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact Or.inl hBgt
            · refine Or.inr ⟨hBge, hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)⟩
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1.mpr hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2.mpr hab

/-- Equality of `mspoPairGe` and `mgwpoPairGe` at the trivial first reduction triple. -/
theorem mspoPairGe_eq_mgwpoPairGe_trivial (π : PartialStatus L)
    (ge sqge sqgt : L.Term α → L.Term α → Prop) :
    mspoPairGe π ge sqge sqgt =
      mgwpoPairGe π (fun _ _ ↦ True) (fun _ _ ↦ True) (fun _ _ ↦ False) ge sqge sqgt := by
  funext s t
  apply propext
  simp only [mspoPairGe_iff, mgwpoPairGe_iff, true_and,
    (spoPair_iff_gwpoPair_trivial π sqge sqgt s t).1]

/-- Equality of `spoPairGt` and `gwpoPairGt` at the trivial first reduction triple. -/
theorem spoPairGt_eq_gwpoPairGt_trivial (π : PartialStatus L)
    (sqge sqgt : L.Term α → L.Term α → Prop) :
    spoPairGt π sqge sqgt = gwpoPairGt π (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt := by
  funext s t
  exact propext (spoPair_iff_gwpoPair_trivial π sqge sqgt s t).2

/-- **Corollary `cor:mspo-reduction-pair`**: For any partial status `π` and reduction triple
`(≥, ⊒, ⊐)` on a bounded-arity (hence any finite) signature, `(≥_\mspo, >_\spo)` is a reduction
pair. -/
theorem isReductionPair_mspoPair (hL : HasBoundedArity L) {π : PartialStatus L}
    {ge sqge sqgt : L.Term α → L.Term α → Prop}
    (hT : IsReductionTriple ge sqge sqgt) :
    IsReductionPair (mspoPairGe π ge sqge sqgt) (spoPairGt π sqge sqgt) := by
  rw [mspoPairGe_eq_mgwpoPairGe_trivial, spoPairGt_eq_gwpoPairGt_trivial]
  exact isReductionPair_mgwpoPair hL isReductionTriple_trivial hT
    (PartialStatus.isSimple_iff.mpr fun _ _ _ _ ↦ trivial)

/-! ### Simulation Theorem Between Reduction-Pair GWPO and MSPO (`thm:mgwpo-mspo2`) -/

/-- Part 1 of Theorem `thm:mgwpo-mspo2` at the base `(spoPair, gwpoPair)` level:
when `sqgeA` is `π`-simple, `≥_\spo ⊆ ≥_\gwpo` and `>_\spo ⊆ >_\gwpo`. -/
theorem spoPair_le_gwpoPair {π : PartialStatus L}
    {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hsimp : π.IsSimple sqgeA) (s t : L.Term α) :
    (spoPairGe π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t →
      gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t) ∧
    (spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t →
      gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t) := by
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (spoPairGe π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t →
        gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t) ∧
      (spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t →
        gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz
    refine ⟨?_, ?_⟩
    · intro hsp
      rcases spoPairGe_iff.mp hsp with ⟨m, f, ss, rfl, i, hi, hsi⟩ |
        ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩ | ⟨x, rfl, heq⟩
      · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
        exact gwpoPairGt_to_ge
          (gwpoPairGt_of_arg_ge hopA hsimp hi ((ih _ hlt _ _ rfl).1 hsi))
      · rcases hB with hBgt | ⟨hBge, hlex⟩
        · rcases lexCombGt_iff.mp hBgt with hgtA | ⟨hgeA, hgtB⟩
          · exact gwpoPairGe_iff.mpr (Or.inl hgtA)
          · refine gwpoPairGe_iff.mpr (Or.inr ⟨hgeA,
              Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, Or.inl hgtB⟩)⟩)
            have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2 (hall j hj)
        · rcases lexCombGe_iff.mp hBge with hgtA | ⟨hgeA, hgeB⟩
          · exact gwpoPairGe_iff.mpr (Or.inl hgtA)
          · refine gwpoPairGe_iff.mpr (Or.inr ⟨hgeA,
              Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, Or.inr ⟨hgeB, ?_⟩⟩)⟩)
            · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
                linarith [termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).2 (hall j hj)
            · refine hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1 hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2 hab
      · subst heq
        exact gwpoPairGe_iff.mpr (Or.inr ⟨hopA.ge_refl _, Or.inr (Or.inr ⟨x, rfl, rfl⟩)⟩)
    · intro hsp
      rcases spoPairGt_iff.mp hsp with ⟨m, f, ss, rfl, i, hi, hsi⟩ |
        ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hB⟩
      · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
        exact gwpoPairGt_of_arg_ge hopA hsimp hi ((ih _ hlt _ _ rfl).1 hsi)
      · rcases hB with hBgt | ⟨hBge, hlex⟩
        · rcases lexCombGt_iff.mp hBgt with hgtA | ⟨hgeA, hgtB⟩
          · exact gwpoPairGt_iff.mpr (Or.inl hgtA)
          · refine gwpoPairGt_iff.mpr (Or.inr ⟨hgeA,
              Or.inr ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, Or.inl hgtB⟩⟩)
            have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).2 (hall j hj)
        · rcases lexCombGe_iff.mp hBge with hgtA | ⟨hgeA, hgeB⟩
          · exact gwpoPairGt_iff.mpr (Or.inl hgtA)
          · refine gwpoPairGt_iff.mpr (Or.inr ⟨hgeA,
              Or.inr ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, Or.inr ⟨hgeB, ?_⟩⟩⟩)
            · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
                linarith [termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).2 (hall j hj)
            · refine hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).1 hab
              · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
                rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
                have hlt : termSize (ss i) + termSize (ts j) < k := by
                  linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
                exact (ih _ hlt _ _ rfl).2 hab

/-- **Theorem `thm:mgwpo-mspo2` (part 1a)**: When `sqgeA` is simple with respect to `π`,
`≥_\mspo ⊆ ≥_\mgwpo`. -/
theorem mspoPairGe_le_mgwpoPairGe {π : PartialStatus L}
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hsimp : π.IsSimple sqgeA) {s t : L.Term α}
    (h : mspoPairGe π (fun u v ↦ geA u v ∧ geB u v)
      (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) :
    mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB s t :=
  ⟨h.1.1, h.1.2, (spoPair_le_gwpoPair hA.orderPair hsimp s t).1 h.2⟩

/-- **Theorem `thm:mgwpo-mspo2` (part 1b)**: When `sqgeA` is simple with respect to `π`,
`>_\spo ⊆ >_\gwpo`. -/
theorem spoPairGt_le_gwpoPairGt {π : PartialStatus L}
    {geA sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hsimp : π.IsSimple sqgeA) {s t : L.Term α}
    (h : spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) :
    gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t :=
  (spoPair_le_gwpoPair hA.orderPair hsimp s t).2 h

/-- When `π` is total and `sqge` is reflexive, every proper subterm is strictly smaller under
`spoPairGt` (and weakly smaller under `spoPairGe`). -/
theorem spoPairGt_of_properSubterm_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {sqge sqgt : L.Term α → L.Term α → Prop} (hop : IsOrderPair sqge sqgt)
    {s t : L.Term α} (hsub : ProperSubterm t s) :
    spoPairGt π sqge sqgt s t := by
  have hrefl : ∀ u : L.Term α, spoPairGe π sqge sqgt u u := fun u ↦
    (spoPair_iff_gwpoPair_trivial π sqge sqgt u u).1.mpr
      (gwpoPairGe_refl isReductionTriple_trivial.orderPair hop
        (PartialStatus.isSimple_iff.mpr fun _ _ _ _ ↦ trivial) u)
  have hgt_to_ge : ∀ {u v}, spoPairGt π sqge sqgt u v → spoPairGe π sqge sqgt u v := by
    intro u v h
    exact (spoPair_iff_gwpoPair_trivial π sqge sqgt u v).1.mpr
      (gwpoPairGt_to_ge ((spoPair_iff_gwpoPair_trivial π sqge sqgt u v).2.mp h))
  induction hsub with
  | immediate f ts i =>
    exact spoPairGt_iff.mpr
      (Or.inl ⟨_, f, ts, rfl, i, PartialStatus.mem_positions_of_isTotal hπ f i, hrefl (ts i)⟩)
  | step f ts i _ ih =>
    exact spoPairGt_iff.mpr
      (Or.inl ⟨_, f, ts, rfl, i, PartialStatus.mem_positions_of_isTotal hπ f i, hgt_to_ge ih⟩)

/-- Reverse inclusion when `π` is total: `≥_\gwpo ⊆ ≥_\spo` and `>_\gwpo ⊆ >_\spo`. -/
theorem gwpoPair_le_spoPair_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) (s t : L.Term α) :
    (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
      spoPairGe π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) ∧
    (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t →
      spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) := by
  have hopAB := hA.orderPair.lexComb hB.orderPair
  have hgt_to_ge : ∀ {u v},
      spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) u v →
      spoPairGe π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) u v := by
    intro u v h
    exact (spoPair_iff_gwpoPair_trivial π _ _ u v).1.mpr
      (gwpoPairGt_to_ge ((spoPair_iff_gwpoPair_trivial π _ _ u v).2.mp h))
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (gwpoPairGe π sqgeA sqgtA sqgeB sqgtB s t →
        spoPairGe π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) ∧
      (gwpoPairGt π sqgeA sqgtA sqgeB sqgtB s t →
        spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz
    have hcase1 : sqgtA s t →
        spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t := by
      intro hgtA
      cases s with
      | var x =>
        exact (not_rel_of_var_of_stable_terminating hA.sqgt_closedUnderSubst hA.terminating
          x t hgtA).elim
      | func f ss =>
        cases t with
        | var y =>
          have hvar : HasVar y (.func f ss) :=
            hasVar_of_stable_irrefl_rel_var hA.sqgt_closedUnderSubst hA.orderPair.gt_irrefl hgtA
          exact spoPairGt_of_properSubterm_of_isTotal hπ hopAB
            (properSubterm_var_of_hasVar_func f ss hvar)
        | func g ts =>
          refine spoPairGt_iff.mpr (Or.inr ⟨_, f, ss, _, g, ts, rfl, rfl, fun j hj ↦ ?_,
            Or.inl (lexCombGt_iff.mpr (Or.inl hgtA))⟩)
          have hgt_tj : sqgtA (.func f ss) (ts j) :=
            hA.orderPair.gt_ge_trans hgtA (hsimp.rel g ts j hj)
          have hlt : termSize (.func f ss) + termSize (ts j) < k := by
            linarith [termSize_arg_lt g ts j]
          exact (ih _ hlt _ _ rfl).2 (gwpoPairGt_iff.mpr (Or.inl hgt_tj))
    refine ⟨?_, ?_⟩
    · intro hgw
      rcases gwpoPairGe_iff.mp hgw with hgtA | ⟨hgeA, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
        ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hBcase⟩ | ⟨x, rfl, heq⟩⟩
      · exact hgt_to_ge (hcase1 hgtA)
      · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
        exact spoPairGe_iff.mpr (Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1 hsi⟩)
      · refine spoPairGe_iff.mpr
          (Or.inr (Or.inl ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩))
        · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
            linarith [termSize_arg_lt g ts j]
          exact (ih _ hlt _ _ rfl).2 (hall j hj)
        · rcases hBcase with hBgt | ⟨hBge, hlex⟩
          · exact Or.inl (lexCombGt_iff.mpr (Or.inr ⟨hgeA, hBgt⟩))
          · refine Or.inr ⟨lexCombGe_iff.mpr (Or.inr ⟨hgeA, hBge⟩), ?_⟩
            refine hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
            · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
              rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
              have hlt : termSize (ss i) + termSize (ts j) < k := by
                linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).1 hab
            · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
              rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
              have hlt : termSize (ss i) + termSize (ts j) < k := by
                linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).2 hab
      · exact spoPairGe_iff.mpr (Or.inr (Or.inr ⟨x, rfl, heq⟩))
    · intro hgw
      rcases gwpoPairGt_iff.mp hgw with hgtA | ⟨hgeA, ⟨m, f, ss, rfl, i, hi, hsi⟩ |
        ⟨m, f, ss, n, g, ts, rfl, rfl, hall, hBcase⟩⟩
      · exact hcase1 hgtA
      · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
        exact spoPairGt_iff.mpr (Or.inl ⟨m, f, ss, rfl, i, hi, (ih _ hlt _ _ rfl).1 hsi⟩)
      · refine spoPairGt_iff.mpr (Or.inr ⟨m, f, ss, n, g, ts, rfl, rfl, fun j hj ↦ ?_, ?_⟩)
        · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
            linarith [termSize_arg_lt g ts j]
          exact (ih _ hlt _ _ rfl).2 (hall j hj)
        · rcases hBcase with hBgt | ⟨hBge, hlex⟩
          · exact Or.inl (lexCombGt_iff.mpr (Or.inr ⟨hgeA, hBgt⟩))
          · refine Or.inr ⟨lexCombGe_iff.mpr (Or.inr ⟨hgeA, hBge⟩), ?_⟩
            refine hlex.imp (fun a ha b hb hab ↦ ?_) (fun a ha b hb hab ↦ ?_)
            · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
              rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
              have hlt : termSize (ss i) + termSize (ts j) < k := by
                linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).1 hab
            · rcases PartialStatus.mem_apply_iff.mp ha with ⟨i, _, rfl⟩
              rcases PartialStatus.mem_apply_iff.mp hb with ⟨j, _, rfl⟩
              have hlt : termSize (ss i) + termSize (ts j) < k := by
                linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).2 hab

/-- **Theorem `thm:mgwpo-mspo2` (part 2a)**: When `sqgeA` is simple with respect to `π` and `π`
is total, `≥_\mspo = ≥_\mgwpo`. -/
theorem mspoPairGe_eq_mgwpoPairGe_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    mspoPairGe π (fun u v ↦ geA u v ∧ geB u v)
      (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) =
      mgwpoPairGe π geA sqgeA sqgtA geB sqgeB sqgtB := by
  funext s t
  apply propext
  constructor
  · exact mspoPairGe_le_mgwpoPairGe hA hsimp
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, (gwpoPair_le_spoPair_of_isTotal hπ hA hB hsimp s t).1 h.2.2⟩

/-- **Theorem `thm:mgwpo-mspo2` (part 2b)**: When `sqgeA` is simple with respect to `π` and `π`
is total, `>_\spo = >_\gwpo`. -/
theorem spoPairGt_eq_gwpoPairGt_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsimp : π.IsSimple sqgeA) :
    spoPairGt π (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) =
      gwpoPairGt π sqgeA sqgtA sqgeB sqgtB := by
  funext s t
  apply propext
  constructor
  · exact spoPairGt_le_gwpoPairGt hA hsimp
  · exact (gwpoPair_le_spoPair_of_isTotal hπ hA hB hsimp s t).2

end SectionThree

end Papers.arxiv_2605_29393

end
