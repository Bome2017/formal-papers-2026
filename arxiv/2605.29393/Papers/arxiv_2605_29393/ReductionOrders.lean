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

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Generalized Weighted Path Orders and Monotonic Semantic Path Orders (Section 2)

This module formalizes Section 2 (`sec:ro`) of Saito and Hirokawa, *Unifying Semantic Path Order
and Weighted Path Order* (`arXiv:2605.29393`), including GWPO, MGWPO, SPO, MSPO, their mutual
simulations, the reduction-order theorems, the WPO specialization, and the KBO-like
characterization.

## Main definitions

- `gwpo`, `mgwpo`: Generalized Weighted Path Order and Monotonic GWPO (`def:gwpo`).
- `spo`, `mspo`: Semantic Path Order and Monotonic SPO (`def:spo`).
- `gwpoKbo`: KBO-style recursive formulation of GWPO (`prop:kbo-like-gwpo`).
- `wpo`: Weighted Path Order as an instance of MGWPO from an algebra and precedence.

## Main results

- `mspo_eq_mgwpo_trivial`: MSPO coincides with MGWPO using the trivial first reduction triple.
- `isReductionOrder_mspo`: every MSPO is a reduction order (`thm:mspo`, Borralleras–Ferreira–Rubio
  2000), proved unconditionally under standard Lean axioms.
- `mgwpo_eq_mspo_lexComb`: MGWPO equals the MSPO induced by the lexicographic combination of the
  two reduction triples (`thm:mgwpo-mspo`).
- `isReductionOrder_mgwpo`: every MGWPO with `sqgeA` having the subterm property is a reduction
  order (`thm:mgwpo`).
- `gwpo_iff_kbo`, `gwpo_eq_gwpoKbo`: KBO-like characterization of GWPO when `sqgtA` has the
  subterm property (`prop:kbo-like-gwpo`).
-/

public section

namespace Papers.arxiv_2605_29393

open FirstOrder Language Relation

universe u v w

section SectionTwo

variable {L : Language.{u, v}} {α : Type w}

/-- Size-guarded lexicographic recursion helper on lists of strict subterms of `s` and `t`. -/
private def lexSub {s t : L.Term α}
    (r : ∀ u v : L.Term α, termSize u + termSize v < termSize s + termSize t → Prop) :
    List { u : L.Term α // termSize u < termSize s } →
    List { v : L.Term α // termSize v < termSize t } → Prop
  | [], [] => False
  | [], _ :: _ => False
  | _ :: _, [] => True
  | a :: l₁, b :: l₂ =>
      r a.1 b.1 (Nat.add_lt_add a.2 b.2) ∨ (a.1 = b.1 ∧ lexSub r l₁ l₂)

private theorem lexSub_iff_lexRel {s t : L.Term α} (r : L.Term α → L.Term α → Prop)
    (l₁ : List { u : L.Term α // termSize u < termSize s })
    (l₂ : List { v : L.Term α // termSize v < termSize t }) :
    lexSub (fun u v _ ↦ r u v) l₁ l₂ ↔ LexRel r (l₁.map Subtype.val) (l₂.map Subtype.val) := by
  rw [lexRel_iff_lexGt_eq]
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; exact h.elim
      · intro h; cases h
    | cons _ _ =>
      constructor
      · intro h; exact h.elim
      · intro h; cases h
  | cons a tl₁ ih =>
    cases l₂ with
    | nil =>
      simp only [lexSub, List.map_cons, List.map_nil, true_iff]
      exact .nil _
    | cons b tl₂ =>
      simp only [lexSub, List.map_cons]
      constructor
      · rintro (hab | ⟨heq, htl⟩)
        · exact .head hab
        · exact .tail heq ((ih tl₂).mp htl)
      · intro h
        cases h with
        | head hab => exact Or.inl hab
        | tail heq htl => exact Or.inr ⟨heq, (ih tl₂).mpr htl⟩

private theorem map_subtype_ofFn {m : ℕ} {P : L.Term α → Prop}
    (ts : Fin m → L.Term α) (h : ∀ i : Fin m, P (ts i)) :
    (List.ofFn fun i : Fin m ↦ (⟨ts i, h i⟩ : Subtype P)).map Subtype.val = List.ofFn ts := by
  rw [List.map_ofFn]
  rfl

private theorem lexRel_ofFn_imp {r₁ r₂ : L.Term α → L.Term α → Prop} {m n : ℕ}
    {ss : Fin m → L.Term α} {ts : Fin n → L.Term α}
    (h : ∀ (i : Fin m) (j : Fin n), r₁ (ss i) (ts j) → r₂ (ss i) (ts j))
    (hlex : LexRel r₁ (List.ofFn ss) (List.ofFn ts)) :
    LexRel r₂ (List.ofFn ss) (List.ofFn ts) := by
  rw [lexRel_iff_lexGt_eq] at hlex ⊢
  refine hlex.imp (fun _ _ _ _ heq ↦ heq) (fun a ha b hb hab ↦ ?_)
  rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
  exact h i j hab

/-- Generalized weighted path order `>_\gwpo` induced by two pairs of term relations
`(sqgeA, sqgtA)` and `(sqgeB, sqgtB)` (Definition `def:gwpo`). -/
def gwpo (sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop) :
    L.Term α → L.Term α → Prop
  | .var x, t => sqgtA (.var x) t
  | .func f ss, t =>
      sqgtA (.func f ss) t ∨
        (sqgeA (.func f ss) t ∧
          ((∃ i : Fin _, ss i = t ∨ gwpo sqgeA sqgtA sqgeB sqgtB (ss i) t) ∨
            match t with
            | .var _ => False
            | .func g ts =>
                (∀ j : Fin _, gwpo sqgeA sqgtA sqgeB sqgtB (.func f ss) (ts j)) ∧
                  (sqgtB (.func f ss) (.func g ts) ∨
                    (sqgeB (.func f ss) (.func g ts) ∧
                      lexSub (s := .func f ss) (t := .func g ts)
                        (fun u v _ ↦ gwpo sqgeA sqgtA sqgeB sqgtB u v)
                        (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
                        (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)))))
termination_by s t => termSize s + termSize t
decreasing_by
  · exact Nat.add_lt_add_right (termSize_arg_lt f ss i) _
  · exact Nat.add_lt_add_left (termSize_arg_lt g ts j) _
  · assumption

/-- Unfolding characterization of `gwpo` matching Definition `def:gwpo` verbatim. -/
theorem gwpo_iff {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    gwpo sqgeA sqgtA sqgeB sqgtB s t ↔
      sqgtA s t ∨
        (sqgeA s t ∧
          ∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
            ((∃ i : Fin m, ss i = t ∨ gwpo sqgeA sqgtA sqgeB sqgtB (ss i) t) ∨
              (∃ (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α), t = .func g ts ∧
                (∀ j : Fin n, gwpo sqgeA sqgtA sqgeB sqgtB s (ts j)) ∧
                (sqgtB s t ∨
                  (sqgeB s t ∧
                    LexRel (gwpo sqgeA sqgtA sqgeB sqgtB)
                      (List.ofFn ss) (List.ofFn ts)))))) := by
  cases s with
  | var x =>
    rw [gwpo.eq_def]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, m, f, ss, hEq, _⟩)
      · exact h
      · cases hEq
  | func f ss =>
    rw [gwpo.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (h | ⟨hA, hsub | hFalse⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, _, f, ss, rfl, Or.inl hsub⟩
        · exact hFalse.elim
      · rintro (h | ⟨hA, m, f', ss', hEq, hsub | ⟨n, g, ts, hEq', _⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq'
    | func g ts =>
      have hlex := lexSub_iff_lexRel (s := .func f ss) (t := .func g ts)
        (gwpo sqgeA sqgtA sqgeB sqgtB)
        (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)
      rw [map_subtype_ofFn, map_subtype_ofFn] at hlex
      constructor
      · rintro (h | ⟨hA, hsub | ⟨hall, hB | ⟨hB, hl⟩⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, _, f, ss, rfl, Or.inl hsub⟩
        · exact Or.inr ⟨hA, _, f, ss, rfl, Or.inr ⟨_, g, ts, rfl, hall, Or.inl hB⟩⟩
        · exact Or.inr ⟨hA, _, f, ss, rfl, Or.inr ⟨_, g, ts, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩⟩
      · rintro (h | ⟨hA, m, f', ss', hEq, hsub | ⟨n, g', ts', hEq', hall, hB | ⟨hB, hl⟩⟩⟩)
        · exact Or.inl h
        · cases hEq
          exact Or.inr ⟨hA, Or.inl hsub⟩
        · cases hEq; cases hEq'
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inl hB⟩⟩
        · cases hEq; cases hEq'
          exact Or.inr ⟨hA, Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩⟩

/-- Monotonic generalized weighted path order `>_\mgwpo` (Definition `def:gwpo`): the intersection
`≥_A ∩ ≥_B ∩ >_\gwpo`. -/
def mgwpo (geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop)
    (s t : L.Term α) : Prop :=
  geA s t ∧ geB s t ∧ gwpo sqgeA sqgtA sqgeB sqgtB s t

/-- Unfolding characterization of `mgwpo`. -/
theorem mgwpo_iff {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    {s t : L.Term α} :
    mgwpo geA sqgeA sqgtA geB sqgeB sqgtB s t ↔
      geA s t ∧ geB s t ∧ gwpo sqgeA sqgtA sqgeB sqgtB s t := Iff.rfl

/-- Semantic path order `>_\spo` induced by a pair of term relations `(sqge, sqgt)`
(Definition `def:spo`). -/
def spo (sqge sqgt : L.Term α → L.Term α → Prop) : L.Term α → L.Term α → Prop
  | .var _, _ => False
  | .func f ss, t =>
      (∃ i : Fin _, ss i = t ∨ spo sqge sqgt (ss i) t) ∨
        match t with
        | .var _ => False
        | .func g ts =>
            (∀ j : Fin _, spo sqge sqgt (.func f ss) (ts j)) ∧
              (sqgt (.func f ss) (.func g ts) ∨
                (sqge (.func f ss) (.func g ts) ∧
                  lexSub (s := .func f ss) (t := .func g ts)
                    (fun u v _ ↦ spo sqge sqgt u v)
                    (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
                    (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)))
termination_by s t => termSize s + termSize t
decreasing_by
  · exact Nat.add_lt_add_right (termSize_arg_lt f ss i) _
  · exact Nat.add_lt_add_left (termSize_arg_lt g ts j) _
  · assumption

/-- Unfolding characterization of `spo` matching Definition `def:spo` verbatim. -/
theorem spo_iff {sqge sqgt : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    spo sqge sqgt s t ↔
      ∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α), s = .func f ss ∧
        ((∃ i : Fin m, ss i = t ∨ spo sqge sqgt (ss i) t) ∨
          (∃ (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α), t = .func g ts ∧
            (∀ j : Fin n, spo sqge sqgt s (ts j)) ∧
            (sqgt s t ∨
              (sqge s t ∧ LexRel (spo sqge sqgt) (List.ofFn ss) (List.ofFn ts))))) := by
  cases s with
  | var x =>
    rw [spo.eq_def]
    constructor
    · intro h; exact h.elim
    · rintro ⟨m, f, ss, hEq, _⟩; cases hEq
  | func f ss =>
    rw [spo.eq_def]
    cases t with
    | var y =>
      constructor
      · rintro (hsub | hFalse)
        · exact ⟨_, f, ss, rfl, Or.inl hsub⟩
        · exact hFalse.elim
      · rintro ⟨m, f', ss', hEq, hsub | ⟨n, g, ts, hEq', _⟩⟩
        · cases hEq
          exact Or.inl hsub
        · cases hEq'
    | func g ts =>
      have hlex := lexSub_iff_lexRel (s := .func f ss) (t := .func g ts)
        (spo sqge sqgt)
        (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)
      rw [map_subtype_ofFn, map_subtype_ofFn] at hlex
      constructor
      · rintro (hsub | ⟨hall, hB | ⟨hB, hl⟩⟩)
        · exact ⟨_, f, ss, rfl, Or.inl hsub⟩
        · exact ⟨_, f, ss, rfl, Or.inr ⟨_, g, ts, rfl, hall, Or.inl hB⟩⟩
        · exact ⟨_, f, ss, rfl, Or.inr ⟨_, g, ts, rfl, hall, Or.inr ⟨hB, hlex.mp hl⟩⟩⟩
      · rintro ⟨m, f', ss', hEq, hsub | ⟨n, g', ts', hEq', hall, hB | ⟨hB, hl⟩⟩⟩
        · cases hEq
          exact Or.inl hsub
        · cases hEq; cases hEq'
          exact Or.inr ⟨hall, Or.inl hB⟩
        · cases hEq; cases hEq'
          exact Or.inr ⟨hall, Or.inr ⟨hB, hlex.mpr hl⟩⟩

/-- Monotonic semantic path order `>_\mspo` (Definition `def:spo`): the intersection
`≥ ∩ >_\spo`. -/
def mspo (ge sqge sqgt : L.Term α → L.Term α → Prop) (s t : L.Term α) : Prop :=
  ge s t ∧ spo sqge sqgt s t

/-- Unfolding characterization of `mspo`. -/
theorem mspo_iff {ge sqge sqgt : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    mspo ge sqge sqgt s t ↔ ge s t ∧ spo sqge sqgt s t := Iff.rfl

/-- SPO coincides with GWPO whose first pair of relations is `(T × T, ∅)` (Section 2). -/
theorem spo_eq_gwpo_trivial (sqge sqgt : L.Term α → L.Term α → Prop) :
    spo sqge sqgt = gwpo (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt := by
  funext s t
  apply propext
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (spo sqge sqgt s t ↔ gwpo (fun _ _ ↦ True) (fun _ _ ↦ False) sqge sqgt s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hst
    rw [spo_iff, gwpo_iff]
    constructor
    · rintro ⟨m, f, ss, rfl, hsub | ⟨n, g, ts, rfl, hall, hB | ⟨hB, hlex⟩⟩⟩
      · refine Or.inr ⟨trivial, m, f, ss, rfl, Or.inl ?_⟩
        rcases hsub with ⟨i, rfl | hi⟩
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr ((ih _ (by linarith [termSize_arg_lt f ss i]) (ss i) t rfl).mp hi)⟩
      · refine Or.inr ⟨trivial, m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, Or.inl hB⟩⟩
        exact (ih _ (by linarith [termSize_arg_lt g ts j]) (.func f ss) (ts j) rfl).mp (hall j)
      · refine Or.inr ⟨trivial, m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, Or.inr ⟨hB, ?_⟩⟩⟩
        · exact (ih _ (by linarith [termSize_arg_lt g ts j]) (.func f ss) (ts j) rfl).mp (hall j)
        · exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
            (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
            (ss i) (ts j) rfl).mp hab) hlex
    · rintro (hFalse | ⟨_, m, f, ss, rfl, hsub | ⟨n, g, ts, rfl, hall, hB | ⟨hB, hlex⟩⟩⟩)
      · exact hFalse.elim
      · refine ⟨m, f, ss, rfl, Or.inl ?_⟩
        rcases hsub with ⟨i, rfl | hi⟩
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr ((ih _ (by linarith [termSize_arg_lt f ss i]) (ss i) t rfl).mpr hi)⟩
      · refine ⟨m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, Or.inl hB⟩⟩
        exact (ih _ (by linarith [termSize_arg_lt g ts j]) (.func f ss) (ts j) rfl).mpr (hall j)
      · refine ⟨m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, Or.inr ⟨hB, ?_⟩⟩⟩
        · exact (ih _ (by linarith [termSize_arg_lt g ts j]) (.func f ss) (ts j) rfl).mpr (hall j)
        · exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
            (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
            (ss i) (ts j) rfl).mpr hab) hlex

/-- MSPO coincides with MGWPO using the trivial first reduction triple `(T × T, T × T, ∅)`. -/
theorem mspo_eq_mgwpo_trivial (ge sqge sqgt : L.Term α → L.Term α → Prop) :
    mspo ge sqge sqgt = mgwpo (fun _ _ ↦ True) (fun _ _ ↦ True) (fun _ _ ↦ False) ge sqge sqgt := by
  funext s t
  simp only [mspo, mgwpo, true_and, spo_eq_gwpo_trivial]

/-- Every proper subterm of `s` is strictly smaller than `s` under `spo`. -/
theorem spo_of_properSubterm {sqge sqgt : L.Term α → L.Term α → Prop} {s t : L.Term α}
    (h : ProperSubterm t s) : spo sqge sqgt s t := by
  induction h with
  | immediate f ts i =>
    exact spo_iff.mpr ⟨_, f, ts, rfl, Or.inl ⟨i, Or.inl rfl⟩⟩
  | step f ts i _ ih =>
    exact spo_iff.mpr ⟨_, f, ts, rfl, Or.inl ⟨i, Or.inr ih⟩⟩

/-- `spo` is transitive whenever `(sqge, sqgt)` is an order pair. -/
theorem spo_trans {sqge sqgt : L.Term α → L.Term α → Prop} (hop : IsOrderPair sqge sqgt)
    {s t u : L.Term α} (hst : spo sqge sqgt s t) (htu : spo sqge sqgt t u) :
    spo sqge sqgt s u := by
  suffices ∀ k : ℕ, ∀ s t u : L.Term α, termSize s + termSize t + termSize u = k →
      spo sqge sqgt s t → spo sqge sqgt t u → spo sqge sqgt s u from
    this (termSize s + termSize t + termSize u) s t u rfl hst htu
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t u hsz hst htu
    rcases spo_iff.mp hst with ⟨m, f, ss, rfl, ⟨i, rfl | hsi⟩ | ⟨n, g, ts, rfl, halls, hB1⟩⟩
    · exact spo_iff.mpr ⟨m, f, ss, rfl, Or.inl ⟨i, Or.inr htu⟩⟩
    · have hlt : termSize (ss i) + termSize t + termSize u < k := by
        linarith [termSize_arg_lt f ss i]
      exact spo_iff.mpr ⟨m, f, ss, rfl, Or.inl ⟨i, Or.inr (ih _ hlt _ _ _ rfl hsi htu)⟩⟩
    · rcases spo_iff.mp htu with ⟨n', g', ts', hEq, hsub | ⟨p, h, us, rfl, hallt, hB2⟩⟩
      · cases hEq
        rcases hsub with ⟨j, rfl | htj⟩
        · exact halls j
        · have hlt : termSize (.func f ss) + termSize (ts j) + termSize u < k := by
            linarith [termSize_arg_lt g ts j]
          exact ih _ hlt _ _ _ rfl (halls j) htj
      · cases hEq
        have hall_su : ∀ l : Fin p, spo sqge sqgt (.func f ss) (us l) := by
          intro l
          have hlt : termSize (.func f ss) + termSize (.func g ts) + termSize (us l) < k := by
            linarith [termSize_arg_lt h us l]
          exact ih _ hlt _ _ _ rfl hst (hallt l)
        refine spo_iff.mpr ⟨m, f, ss, rfl, Or.inr ⟨p, h, us, rfl, hall_su, ?_⟩⟩
        rcases hB1 with hgt1 | ⟨hge1, hlex1⟩ <;> rcases hB2 with hgt2 | ⟨hge2, hlex2⟩
        · exact Or.inl (hop.gt_trans hgt1 hgt2)
        · exact Or.inl (hop.gt_ge_trans hgt1 hge2)
        · exact Or.inl (hop.ge_gt_trans hge1 hgt2)
        · refine Or.inr ⟨hop.ge_trans hge1 hge2, ?_⟩
          rw [lexRel_iff_lexGt_eq] at hlex1 hlex2 ⊢
          refine hlex1.trans_lexGe_of_mem
            (fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2)
            (fun a ha b hb c hc h1 h2 ↦ ?_)
            (fun _ _ _ _ _ _ h1 h2 ↦ h1 ▸ h2)
            (fun _ _ _ _ _ _ h1 h2 ↦ h2 ▸ h1)
            hlex2.to_lexGe
          rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
          rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
          rcases List.mem_ofFn.mp hc with ⟨l, rfl⟩
          have hlt : termSize (ss i) + termSize (ts j) + termSize (us l) < k := by
            linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j, termSize_arg_lt h us l]
          exact ih _ hlt _ _ _ rfl h1 h2

/-- `spo` is irreflexive whenever `(sqge, sqgt)` is an order pair. -/
theorem spo_irrefl {sqge sqgt : L.Term α → L.Term α → Prop} (hop : IsOrderPair sqge sqgt)
    (s : L.Term α) : ¬ spo sqge sqgt s s := by
  induction s with
  | var x =>
    intro h
    rcases spo_iff.mp h with ⟨_, _, _, hEq, _⟩
    cases hEq
  | func f ss ih =>
    intro h
    rcases spo_iff.mp h with ⟨_, _, _, hEq, ⟨i, heq | hsi⟩ | ⟨_, _, _, hEq2, _, hgt | ⟨_, hlex⟩⟩⟩
    · cases hEq
      have hlt := termSize_arg_lt f ss i
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · cases hEq
      have hsub : spo sqge sqgt (.func f ss) (ss i) :=
        spo_of_properSubterm (.immediate f ss i)
      exact ih i (spo_trans hop hsi hsub)
    · cases hEq; cases hEq2
      exact hop.gt_irrefl _ hgt
    · cases hEq; cases hEq2
      rw [lexRel_iff_lexGt_eq] at hlex
      refine not_lexGt_self (fun a ha ↦ ?_) hlex
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      exact ih i

/-- `spo` is closed under substitutions whenever `sqge` and `sqgt` are closed under
substitutions. -/
theorem spo_closedUnderSubst {sqge sqgt : L.Term α → L.Term α → Prop}
    (hge : ClosedUnderSubst sqge) (hgt : ClosedUnderSubst sqgt) :
    ClosedUnderSubst (spo sqge sqgt) := by
  rw [closedUnderSubst_iff]
  intro s t σ hst
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      spo sqge sqgt s t → spo sqge sqgt (s.subst σ) (t.subst σ) from
    this (termSize s + termSize t) s t rfl hst
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz hst
    rcases spo_iff.mp hst with ⟨m, f, ss, rfl, ⟨i, rfl | hsi⟩ | ⟨n, g, ts, rfl, hall, hB⟩⟩
    · exact spo_iff.mpr ⟨m, f, fun j ↦ (ss j).subst σ, rfl, Or.inl ⟨i, Or.inl rfl⟩⟩
    · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
      exact spo_iff.mpr ⟨m, f, fun j ↦ (ss j).subst σ, rfl,
        Or.inl ⟨i, Or.inr (ih _ hlt _ _ rfl hsi)⟩⟩
    · refine spo_iff.mpr ⟨m, f, fun i ↦ (ss i).subst σ, rfl,
        Or.inr ⟨n, g, fun j ↦ (ts j).subst σ, rfl, fun j ↦ ?_, ?_⟩⟩
      · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
          linarith [termSize_arg_lt g ts j]
        exact ih _ hlt _ _ rfl (hall j)
      · rcases hB with hBgt | ⟨hBge, hlex⟩
        · exact Or.inl (hgt.apply σ hBgt)
        · refine Or.inr ⟨hge.apply σ hBge, ?_⟩
          rw [lexRel_iff_lexGt_eq] at hlex ⊢
          have hmap1 : List.ofFn (fun i ↦ (ss i).subst σ) = (List.ofFn ss).map (·.subst σ) := by
            rw [List.map_ofFn]; rfl
          have hmap2 : List.ofFn (fun j ↦ (ts j).subst σ) = (List.ofFn ts).map (·.subst σ) := by
            rw [List.map_ofFn]; rfl
          rw [hmap1, hmap2]
          refine hlex.map (·.subst σ) (fun _ _ _ _ heq ↦ congrArg (·.subst σ) heq)
            (fun a ha b hb hab ↦ ?_)
          rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
          rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
          have hlt : termSize (ss i) + termSize (ts j) < k := by
            linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j]
          exact ih _ hlt _ _ rfl hab

/-- `mspo` is closed under contexts for any reduction triple. -/
theorem mspo_closedUnderContext {ge sqge sqgt : L.Term α → L.Term α → Prop}
    (hT : IsReductionTriple ge sqge sqgt) : ClosedUnderContext (mspo ge sqge sqgt) := by
  rw [closedUnderContext_iff_arg]
  intro n f ts i u hiu
  refine ⟨closedUnderContext_iff_arg.mp hT.rewritePreorder.closedUnderContext f ts i hiu.1, ?_⟩
  refine spo_iff.mpr ⟨n, f, ts, rfl, Or.inr ⟨n, f, Function.update ts i u, rfl, fun j ↦ ?_,
    Or.inr ⟨hT.harmonious.apply f ts i hiu.1, ?_⟩⟩⟩
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact spo_iff.mpr ⟨n, f, ts, rfl, Or.inl ⟨j, Or.inr hiu.2⟩⟩
    · rw [Function.update_of_ne hji]
      exact spo_iff.mpr ⟨n, f, ts, rfl, Or.inl ⟨j, Or.inl rfl⟩⟩
  · rw [lexRel_iff_lexGt_eq]
    suffices ∀ (k : ℕ) (a b : Fin k → L.Term α) (p : Fin k),
        (∀ j : Fin k, j < p → a j = b j) → spo sqge sqgt (a p) (b p) →
        LexGt Eq (spo sqge sqgt) (List.ofFn a) (List.ofFn b) by
      refine this n ts (Function.update ts i u) i (fun j hji ↦ ?_) ?_
      · rw [Function.update_of_ne (ne_of_lt hji)]
      · rw [Function.update_self]
        exact hiu.2
    intro k
    induction k with
    | zero => intro _ _ p; exact Fin.elim0 p
    | succ k ihk =>
      intro a b p hpre hp
      rw [List.ofFn_succ, List.ofFn_succ]
      refine Fin.cases ?_ ?_ p hpre hp
      · intro _ h0
        exact .head h0
      · intro p' hpre' hp'
        refine .tail (hpre' 0 (Fin.succ_pos p')) ?_
        exact ihk (fun j ↦ a j.succ) (fun j ↦ b j.succ) p'
          (fun j hj ↦ hpre' j.succ (Fin.succ_lt_succ_iff.mpr hj)) hp'

/-- Well-foundedness of `spo` on any bounded-arity signature for any well-founded order pair
`(sqge, sqgt)`. -/
theorem spo_terminating (hL : HasBoundedArity L) {sqge sqgt : L.Term α → L.Term α → Prop}
    (hop : IsOrderPair sqge sqgt) (hwf : Terminating sqgt) :
    Terminating (spo sqge sqgt) := by
  obtain ⟨K, hK⟩ := hasBoundedArity_iff.mp hL
  have hop_spo : IsOrderPair Eq (spo sqge sqgt) :=
    { ge_refl := fun _ ↦ rfl
      ge_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      gt_irrefl := spo_irrefl hop
      gt_trans := fun _ _ _ h1 h2 ↦ spo_trans hop h1 h2
      ge_gt_trans := fun _ _ _ h1 h2 ↦ h1 ▸ h2
      gt_ge_trans := fun _ _ _ h1 h2 ↦ h2 ▸ h1 }
  let LexStep : List {x : L.Term α // SN (spo sqge sqgt) x} →
      List {x : L.Term α // SN (spo sqge sqgt) x} → Prop :=
    fun l' l ↦ l'.length ≤ K ∧
      LexGt Eq (spo sqge sqgt) (l.map Subtype.val) (l'.map Subtype.val)
  have hlexAcc : ∀ l : List {x : L.Term α // SN (spo sqge sqgt) x},
      l.length ≤ K → Acc LexStep l :=
    acc_lexGt_of_length_le hop_spo K
  have aux : ∀ x : L.Term α, SN sqgt x →
      ∀ l : List {u : L.Term α // SN (spo sqge sqgt) u}, Acc LexStep l →
      ∀ {m : ℕ} (f : L.Functions m) (ss : Fin m → L.Term α),
        sqge x (.func f ss) → l.map Subtype.val = List.ofFn ss →
        SN (spo sqge sqgt) (.func f ss) := by
    intro x hx
    induction hx with
    | intro x _ ihx =>
      intro l hl
      induction hl with
      | intro l _ ihl =>
        intro m f ss hxs hlEq
        have hsn_ss : ∀ i : Fin m, SN (spo sqge sqgt) (ss i) := by
          intro i
          have hmem : ss i ∈ l.map Subtype.val := by
            rw [hlEq]
            exact List.mem_ofFn.mpr ⟨i, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨u, hu⟩, _, rfl⟩
          exact hu
        refine SN.intro fun t hst ↦ ?_
        induction t with
        | var y =>
          refine SN.intro fun u hu ↦ ?_
          rcases spo_iff.mp hu with ⟨_, _, _, hEq, _⟩
          cases hEq
        | func g ts ih_t =>
          rcases spo_iff.mp hst with ⟨_, _, _, hEq, ⟨i, heq | hsi⟩ | ⟨_, _, _, hEq2, hall, hB⟩⟩
          · cases hEq
            rw [← heq]
            exact hsn_ss i
          · cases hEq
            exact (hsn_ss i).of_rel hsi
          · cases hEq; cases hEq2
            have hsn_ts : ∀ j, SN (spo sqge sqgt) (ts j) := fun j ↦ ih_t j (hall j)
            let l' : List {u : L.Term α // SN (spo sqge sqgt) u} :=
              List.ofFn fun j ↦ ⟨ts j, hsn_ts j⟩
            have hl'len : l'.length ≤ K := by
              rw [List.length_ofFn]
              exact hK g
            have hl'map : l'.map Subtype.val = List.ofFn ts := map_subtype_ofFn ts hsn_ts
            rcases hB with hBgt | ⟨hBge, hlex⟩
            · exact ihx (.func g ts) (hop.ge_gt_trans hxs hBgt) l' (hlexAcc l' hl'len)
                g ts (hop.ge_refl _) hl'map
            · have hstep : LexStep l' l := by
                refine ⟨hl'len, ?_⟩
                rw [hlEq, hl'map, ← lexRel_iff_lexGt_eq]
                exact hlex
              exact ihl l' hstep g ts (hop.ge_trans hxs hBge) hl'map
  refine Terminating.iff_forall_sn.mpr fun s ↦ ?_
  induction s with
  | var x =>
    refine SN.intro fun t ht ↦ ?_
    rcases spo_iff.mp ht with ⟨_, _, _, hEq, _⟩
    cases hEq
  | func f ss ih =>
    let l : List {u : L.Term α // SN (spo sqge sqgt) u} := List.ofFn fun i ↦ ⟨ss i, ih i⟩
    have hllen : l.length ≤ K := by
      rw [List.length_ofFn]
      exact hK f
    exact aux (.func f ss) (hwf.apply _) l (hlexAcc l hllen) f ss
      (hop.ge_refl _) (map_subtype_ofFn ss ih)

/-- **Theorem `thm:mspo` (Borralleras–Ferreira–Rubio 2000)**: Every monotonic semantic path order
(on a bounded-arity, hence any finite, signature) is a reduction order. -/
theorem isReductionOrder_mspo (hL : HasBoundedArity L)
    {ge sqge sqgt : L.Term α → L.Term α → Prop}
    (hT : IsReductionTriple ge sqge sqgt) :
    IsReductionOrder (mspo ge sqge sqgt) where
  irrefl s h := spo_irrefl hT.orderPair s h.2
  trans _ _ _ h1 h2 := ⟨hT.rewritePreorder.trans h1.1 h2.1, spo_trans hT.orderPair h1.2 h2.2⟩
  terminating := (spo_terminating hL hT.orderPair hT.terminating).of_le (fun _ _ h ↦ h.2)
  closedUnderSubst := closedUnderSubst_iff.mpr fun _ _ σ h ↦
    ⟨hT.rewritePreorder.closedUnderSubst.apply σ h.1,
      (spo_closedUnderSubst hT.sqge_closedUnderSubst hT.sqgt_closedUnderSubst).apply σ h.2⟩
  closedUnderContext := mspo_closedUnderContext hT

/-- Auxiliary lemma: `gwpo s t` implies `sqgtA s t ∨ sqgeA s t`. -/
theorem gwpo_to_sqgtA_or_sqgeA {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    {s t : L.Term α} (h : gwpo sqgeA sqgtA sqgeB sqgtB s t) : sqgtA s t ∨ sqgeA s t := by
  rcases gwpo_iff.mp h with h1 | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Pointwise equivalence between GWPO and the SPO induced by the lexicographic combination
`(sqgeAB, sqgtAB)` when `sqgeA` has the subterm property. -/
theorem gwpo_iff_spo_lexComb
    {geA sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA)
    (hsubA : HasSubtermProperty sqgeA) (s t : L.Term α) :
    gwpo sqgeA sqgtA sqgeB sqgtB s t ↔
      spo (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t := by
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (gwpo sqgeA sqgtA sqgeB sqgtB s t ↔
        spo (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz
    constructor
    · intro hgw
      rcases gwpo_iff.mp hgw with hgtA | ⟨hgeA, m, f, ss, rfl, hsub | ⟨n, g, ts, rfl, hall, hB⟩⟩
      · -- Case 1: `s ⊐_A t`
        cases s with
        | var x =>
          exact (not_rel_of_var_of_stable_terminating hA.sqgt_closedUnderSubst hA.terminating
            x t hgtA).elim
        | func f ss =>
          cases t with
          | var y =>
            have hvar : HasVar y (.func f ss) :=
              hasVar_of_stable_irrefl_rel_var hA.sqgt_closedUnderSubst hA.orderPair.gt_irrefl hgtA
            exact spo_of_properSubterm (properSubterm_var_of_hasVar_func f ss hvar)
          | func g ts =>
            refine spo_iff.mpr ⟨_, f, ss, rfl,
              Or.inr ⟨_, g, ts, rfl, fun j ↦ ?_, Or.inl (lexCombGt_iff.mpr (Or.inl hgtA))⟩⟩
            have hgt_tj : sqgtA (.func f ss) (ts j) :=
              hA.orderPair.gt_ge_trans hgtA (hsubA.rel (.immediate g ts j))
            have hgw_tj : gwpo sqgeA sqgtA sqgeB sqgtB (.func f ss) (ts j) :=
              gwpo_iff.mpr (Or.inl hgt_tj)
            have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).mp hgw_tj
      · -- Case 2a: subterm
        refine spo_iff.mpr ⟨m, f, ss, rfl, Or.inl ?_⟩
        rcases hsub with ⟨i, rfl | hsi⟩
        · exact ⟨i, Or.inl rfl⟩
        · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
          exact ⟨i, Or.inr ((ih _ hlt _ _ rfl).mp hsi)⟩
      · -- Case 2b: compound comparison
        refine spo_iff.mpr ⟨m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, ?_⟩⟩
        · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
            linarith [termSize_arg_lt g ts j]
          exact (ih _ hlt _ _ rfl).mp (hall j)
        · rcases hB with hgtB | ⟨hgeB, hlex⟩
          · exact Or.inl (lexCombGt_iff.mpr (Or.inr ⟨hgeA, hgtB⟩))
          · refine Or.inr ⟨lexCombGe_iff.mpr (Or.inr ⟨hgeA, hgeB⟩), ?_⟩
            exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
              (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
              _ _ rfl).mp hab) hlex
    · intro hsp
      rcases spo_iff.mp hsp with ⟨m, f, ss, rfl, ⟨i, rfl | hsi⟩ | ⟨n, g, ts, rfl, hall, hB⟩⟩
      · exact gwpo_iff.mpr
          (Or.inr ⟨hsubA.rel (.immediate f ss i), m, f, ss, rfl, Or.inl ⟨i, Or.inl rfl⟩⟩)
      · have hlt : termSize (ss i) + termSize t < k := by linarith [termSize_arg_lt f ss i]
        have hgw_si : gwpo sqgeA sqgtA sqgeB sqgtB (ss i) t := (ih _ hlt _ _ rfl).mpr hsi
        rcases gwpo_to_sqgtA_or_sqgeA hgw_si with hgtA | hgeA
        · exact gwpo_iff.mpr
            (Or.inl (hA.orderPair.ge_gt_trans (hsubA.rel (.immediate f ss i)) hgtA))
        · exact gwpo_iff.mpr (Or.inr ⟨hA.orderPair.ge_trans (hsubA.rel (.immediate f ss i)) hgeA,
            m, f, ss, rfl, Or.inl ⟨i, Or.inr hgw_si⟩⟩)
      · rcases hB with hBgt | ⟨hBge, hlex⟩
        · rcases lexCombGt_iff.mp hBgt with hgtA | ⟨hgeA, hgtB⟩
          · exact gwpo_iff.mpr (Or.inl hgtA)
          · refine gwpo_iff.mpr (Or.inr ⟨hgeA, m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_,
              Or.inl hgtB⟩⟩)
            have hlt : termSize (.func f ss) + termSize (ts j) < k := by
              linarith [termSize_arg_lt g ts j]
            exact (ih _ hlt _ _ rfl).mpr (hall j)
        · rcases lexCombGe_iff.mp hBge with hgtA | ⟨hgeA, hgeB⟩
          · exact gwpo_iff.mpr (Or.inl hgtA)
          · refine gwpo_iff.mpr (Or.inr ⟨hgeA, m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_,
              Or.inr ⟨hgeB, ?_⟩⟩⟩)
            · have hlt : termSize (.func f ss) + termSize (ts j) < k := by
                linarith [termSize_arg_lt g ts j]
              exact (ih _ hlt _ _ rfl).mpr (hall j)
            · exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
                (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
                _ _ rfl).mpr hab) hlex

/-- **Theorem `thm:mgwpo-mspo`**: For reduction triples `(≥_A, ⊒_A, ⊐_A)` and `(≥_B, ⊒_B, ⊐_B)`
with `⊒_A` having the subterm property, the induced MGWPO `>_\mgwpo` is identical to the MSPO
`>_\mspo` induced by `(≥_A ∩ ≥_B, ⊒_{AB}, ⊐_{AB})`. -/
theorem mgwpo_eq_mspo_lexComb
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA)
    (hsubA : HasSubtermProperty sqgeA) :
    mgwpo geA sqgeA sqgtA geB sqgeB sqgtB =
      mspo (fun s t ↦ geA s t ∧ geB s t)
        (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) := by
  funext s t
  apply propext
  simp only [mgwpo_iff, mspo_iff, gwpo_iff_spo_lexComb hA hsubA s t, and_assoc]

/-- **Theorem `thm:mgwpo`**: For reduction triples `(≥_A, ⊒_A, ⊐_A)` and `(≥_B, ⊒_B, ⊐_B)` with
`⊒_A` having the subterm property (on a bounded-arity, hence any finite, signature), the induced
MGWPO `>_\mgwpo` is a reduction order. -/
theorem isReductionOrder_mgwpo (hL : HasBoundedArity L)
    {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB)
    (hsubA : HasSubtermProperty sqgeA) :
    IsReductionOrder (mgwpo geA sqgeA sqgtA geB sqgeB sqgtB) := by
  rw [mgwpo_eq_mspo_lexComb hA hsubA]
  exact isReductionOrder_mspo hL (hA.lexComb hB)

/-- Weighted path order `>_\wpo` induced by an ordered algebra `M` and a precedence
`(precGe, precGt)` on function symbols, defined as the corresponding MGWPO (Section 2). -/
def wpo (M : Type*) [L.Structure M] [Preorder M]
    (precGe precGt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (s t : L.Term α) : Prop :=
  mgwpo (algebraGe M) (algebraGe M) (algebraGt M)
    (fun _ _ ↦ True) (precSqge precGe) (precSqgt precGt) s t

/-- Every WPO induced by a weakly monotone, well-founded, nonempty ordered algebra whose weak
order has the subterm property and a well-founded precedence is a reduction order. -/
theorem isReductionOrder_wpo (hL : HasBoundedArity L)
    (M : Type*) [L.Structure M] [Preorder M] [Nonempty M]
    (hmono : IsWeaklyMonotoneAlgebra L M) (hwfM : WellFounded ((· < ·) : M → M → Prop))
    (hsubM : HasSubtermProperty (algebraGe (L := L) (α := α) M))
    {precGe precGt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hprec : IsOrderPair precGe precGt) (hwfP : Terminating precGt) :
    IsReductionOrder (wpo (L := L) (α := α) M precGe precGt) :=
  isReductionOrder_mgwpo hL (isReductionTriple_algebra M hmono hwfM)
    (isReductionTriple_precedence hprec hwfP) hsubM

/-- **Proposition `prop:kbo-like-gwpo`**: KBO-like characterization of `>_\gwpo` when the strict
order `⊐_A` has the subterm property (strictly generalizing the paper's statement, which also
assumes `⊒_A` has the subterm property). -/
theorem gwpo_iff_kbo {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hsubGtA : HasSubtermProperty sqgtA)
    (s t : L.Term α) :
    gwpo sqgeA sqgtA sqgeB sqgtB s t ↔
      sqgtA s t ∨
        (sqgeA s t ∧
          ∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
            (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
            s = .func f ss ∧ t = .func g ts ∧
            (sqgtB s t ∨
              (sqgeB s t ∧
                LexRel (gwpo sqgeA sqgtA sqgeB sqgtB) (List.ofFn ss) (List.ofFn ts)))) := by
  constructor
  · intro hgw
    rcases gwpo_iff.mp hgw with
      hgtA | ⟨hgeA, m, f, ss, rfl, ⟨i, rfl | hsi⟩ | ⟨n, g, ts, rfl, _, hB⟩⟩
    · exact Or.inl hgtA
    · exact Or.inl (hsubGtA.rel (.immediate f ss i))
    · rcases gwpo_to_sqgtA_or_sqgeA hsi with hgt_si | hge_si
      · exact Or.inl (hopA.gt_trans (hsubGtA.rel (.immediate f ss i)) hgt_si)
      · exact Or.inl (hopA.gt_ge_trans (hsubGtA.rel (.immediate f ss i)) hge_si)
    · exact Or.inr ⟨hgeA, m, f, ss, n, g, ts, rfl, rfl, hB⟩
  · rintro (hgtA | ⟨hgeA, m, f, ss, n, g, ts, rfl, rfl, hB⟩)
    · exact gwpo_iff.mpr (Or.inl hgtA)
    · refine gwpo_iff.mpr (Or.inr ⟨hgeA, m, f, ss, rfl, Or.inr ⟨n, g, ts, rfl, fun j ↦ ?_, hB⟩⟩)
      exact gwpo_iff.mpr (Or.inl (hopA.ge_gt_trans hgeA (hsubGtA.rel (.immediate g ts j))))

/-- Self-contained KBO-style recursive formulation of GWPO (Proposition `prop:kbo-like-gwpo`). -/
def gwpoKbo (sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop) :
    L.Term α → L.Term α → Prop
  | .var x, t => sqgtA (.var x) t
  | .func f ss, .var y => sqgtA (.func f ss) (.var y)
  | .func f ss, .func g ts =>
      sqgtA (.func f ss) (.func g ts) ∨
        (sqgeA (.func f ss) (.func g ts) ∧
          (sqgtB (.func f ss) (.func g ts) ∨
            (sqgeB (.func f ss) (.func g ts) ∧
              lexSub (s := .func f ss) (t := .func g ts)
                (fun u v _ ↦ gwpoKbo sqgeA sqgtA sqgeB sqgtB u v)
                (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
                (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩))))
termination_by s t => termSize s + termSize t
decreasing_by assumption

/-- Unfolding characterization of `gwpoKbo`. -/
theorem gwpoKbo_iff {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop} {s t : L.Term α} :
    gwpoKbo sqgeA sqgtA sqgeB sqgtB s t ↔
      sqgtA s t ∨
        (sqgeA s t ∧
          ∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
            (n : ℕ) (g : L.Functions n) (ts : Fin n → L.Term α),
            s = .func f ss ∧ t = .func g ts ∧
            (sqgtB s t ∨
              (sqgeB s t ∧
                LexRel (gwpoKbo sqgeA sqgtA sqgeB sqgtB) (List.ofFn ss) (List.ofFn ts)))) := by
  cases s with
  | var x =>
    rw [gwpoKbo.eq_def]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, _, _, _, _, _, _, hEq, _, _⟩)
      · exact h
      · cases hEq
  | func f ss =>
    cases t with
    | var y =>
      rw [gwpoKbo.eq_def]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, _, _, _, _, _, _, _, hEq, _⟩)
        · exact h
        · cases hEq
    | func g ts =>
      rw [gwpoKbo.eq_def]
      have hlex := lexSub_iff_lexRel (s := .func f ss) (t := .func g ts)
        (gwpoKbo sqgeA sqgtA sqgeB sqgtB)
        (List.ofFn fun i ↦ ⟨ss i, termSize_arg_lt f ss i⟩)
        (List.ofFn fun j ↦ ⟨ts j, termSize_arg_lt g ts j⟩)
      rw [map_subtype_ofFn, map_subtype_ofFn] at hlex
      constructor
      · rintro (h | ⟨hA, hB | ⟨hB, hl⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hA, _, f, ss, _, g, ts, rfl, rfl, Or.inl hB⟩
        · exact Or.inr ⟨hA, _, f, ss, _, g, ts, rfl, rfl, Or.inr ⟨hB, hlex.mp hl⟩⟩
      · rintro (h | ⟨hA, _, f', ss', _, g', ts', hEq1, hEq2, hB | ⟨hB, hl⟩⟩)
        · exact Or.inl h
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inl hB⟩
        · cases hEq1; cases hEq2
          exact Or.inr ⟨hA, Or.inr ⟨hB, hlex.mpr hl⟩⟩

/-- When `sqgtA` has the subterm property, `gwpo` is equal to the self-contained KBO-style
recursive order `gwpoKbo` (`prop:kbo-like-gwpo`). -/
theorem gwpo_eq_gwpoKbo {sqgeA sqgtA sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hopA : IsOrderPair sqgeA sqgtA) (hsubGtA : HasSubtermProperty sqgtA) :
    gwpo sqgeA sqgtA sqgeB sqgtB = gwpoKbo sqgeA sqgtA sqgeB sqgtB := by
  funext s t
  apply propext
  suffices ∀ k : ℕ, ∀ s t : L.Term α, termSize s + termSize t = k →
      (gwpo sqgeA sqgtA sqgeB sqgtB s t ↔ gwpoKbo sqgeA sqgtA sqgeB sqgtB s t) from
    this (termSize s + termSize t) s t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hsz
    rw [gwpo_iff_kbo hopA hsubGtA, gwpoKbo_iff]
    constructor
    · rintro (h | ⟨hA, m, f, ss, n, g, ts, rfl, rfl, hB | ⟨hB, hlex⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hA, m, f, ss, n, g, ts, rfl, rfl, Or.inl hB⟩
      · refine Or.inr ⟨hA, m, f, ss, n, g, ts, rfl, rfl, Or.inr ⟨hB, ?_⟩⟩
        exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
          (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
          _ _ rfl).mp hab) hlex
    · rintro (h | ⟨hA, m, f, ss, n, g, ts, rfl, rfl, hB | ⟨hB, hlex⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hA, m, f, ss, n, g, ts, rfl, rfl, Or.inl hB⟩
      · refine Or.inr ⟨hA, m, f, ss, n, g, ts, rfl, rfl, Or.inr ⟨hB, ?_⟩⟩
        exact lexRel_ofFn_imp (fun i j hab ↦ (ih _
          (by linarith [termSize_arg_lt f ss i, termSize_arg_lt g ts j])
          _ _ rfl).mpr hab) hlex

end SectionTwo

end Papers.arxiv_2605_29393

end
