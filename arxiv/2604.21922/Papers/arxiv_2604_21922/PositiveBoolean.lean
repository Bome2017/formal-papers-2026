module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2604_21922.Defs
public import Papers.arxiv_2604_21922.OneWayIndex
public import Papers.arxiv_2604_21922.UpperBound

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Boolean CSPs: Non-Constant Equivalence Theorem and Streaming Lower Bound

This module formalizes Section 4.2 (`main.tex:668-760`) and **Theorem `thm:main-bool-nolit`**
(`main.tex:129-133, 466-473`) of `arXiv:2604.21922`.

## Main definitions

* `Papers.arxiv_2604_21922.posImplies`: the binary relation `ℰ` on assignments for positive
  `CSP(Γ)`.
* `Papers.arxiv_2604_21922.NonConstant`: predicate characterizing non-constant Boolean
  assignments `a ∈ {0, 1}^n \ {0^n, 1^n}`.
* `Papers.arxiv_2604_21922.boolCompl`: bitwise complement `a ↦ a + 1` in `Fin n → ZMod 2`.

## Main results

* `Papers.arxiv_2604_21922.posImplies_nonConstant_equivalence`: **Theorem
  `thm:equiv-boolean-no-lit`** (`main.tex:678-703`): on non-constant assignments, `ℰ` is an
  equivalence relation for every non-trivial, non constant-satisfiable Boolean language `Γ`.
* `Papers.arxiv_2604_21922.posImplies_nonConstant_class_subset`: **Remark (`main.tex:708-714`)**:
  every non-constant equivalence class is either `{a}` or `{a, boolCompl a}`.
* `Papers.arxiv_2604_21922.exists_constraint_suffix_boolean`: **Lemma
  `lem:constraint-suffix-boolean`** (`main.tex:719-738`): isolating suffix `P_{a, C}` satisfied
  by `a` and forcing every satisfying assignment to falsify `C`.
* `Papers.arxiv_2604_21922.main_pos_boolean_lower_bound_concrete`,
  `Papers.arxiv_2604_21922.main_pos_boolean_lower_bound_one_third`,
  `Papers.arxiv_2604_21922.main_pos_boolean_lower_bound_not_littleO`,
  `Papers.arxiv_2604_21922.main_pos_boolean_theorem`: **Theorem `thm:main-bool-nolit`**
  (`main.tex:466-473, 747-760`).
-/

public section

namespace Papers.arxiv_2604_21922

open Cslib Cslib.Probability Cslib.Streaming Finset

/-! ### Positive assignment implication `ℰ` and non-constant Boolean assignments -/

/-- The binary relation `ℰ` for positive `CSP(Γ)` (`main.tex:679`): `(a, b) ∈ ℰ` iff every
positive `CSP(Γ)` instance satisfied by `a` is also satisfied by `b`. -/
def posImplies {q k : ℕ} (Γ : Language q k) (n : ℕ) (a b : Fin n → ZMod q) : Prop :=
  ∀ I : Finset (PosConstraint Γ n), satisfiesPosInst a I → satisfiesPosInst b I

theorem posImplies_iff_forall_constraint {q k n : ℕ} {Γ : Language q k}
    {a b : Fin n → ZMod q} :
    posImplies Γ n a b ↔
      ∀ c : PosConstraint Γ n, satisfiesPosConstraint a c → satisfiesPosConstraint b c := by
  constructor
  · intro h c hac
    have hsing : satisfiesPosInst a ({c} : Finset (PosConstraint Γ n)) := by
      intro d hd; rwa [mem_singleton.1 hd]
    exact h {c} hsing c (mem_singleton_self c)
  · intro h I ha c hc
    exact h c (ha c hc)

/-- Set of coordinate pairs `P(a, b) = {(a_j, b_j) : j ∈ Fin n}` (`main.tex:688`). -/
def pairSet {q n : ℕ} (a b : Fin n → ZMod q) : Finset (ZMod q × ZMod q) :=
  univ.image fun j => (a j, b j)

/-- Characterization of `posImplies Γ n a b` via `P(a, b)` (`main.tex:688-690`). -/
theorem posImplies_iff_pairSet {q k n : ℕ} {Γ : Language q k} {a b : Fin n → ZMod q} :
    posImplies Γ n a b ↔
      ∀ R ∈ Γ, ∀ ψ : Fin k → ZMod q × ZMod q,
        (∀ t, ψ t ∈ pairSet a b) → (fun t => (ψ t).1) ∈ R → (fun t => (ψ t).2) ∈ R := by
  rw [posImplies_iff_forall_constraint]
  constructor
  · intro h R hR ψ hψ h1
    have hidx : ∀ t : Fin k, ∃ j : Fin n, (a j, b j) = ψ t := fun t => by
      obtain ⟨j, -, hj⟩ := mem_image.1 (hψ t)
      exact ⟨j, hj⟩
    let scope : Fin k → Fin n := fun t => (hidx t).choose
    have hscope (t : Fin k) : (a (scope t), b (scope t)) = ψ t := (hidx t).choose_spec
    have hfst : (fun t => a (scope t)) = fun t => (ψ t).1 := funext fun t =>
      congrArg Prod.fst (hscope t)
    have hsnd : (fun t => b (scope t)) = fun t => (ψ t).2 := funext fun t =>
      congrArg Prod.snd (hscope t)
    have hc := h ⟨⟨R, hR⟩, scope⟩ (by simpa only [satisfiesPosConstraint_iff, hfst] using h1)
    simpa only [satisfiesPosConstraint_iff, hsnd] using hc
  · intro h c hac
    exact h c.rel.1 c.rel.2 (fun t => (a (c.scope t), b (c.scope t)))
      (fun t => mem_image_of_mem _ (mem_univ (c.scope t))) hac

/-- A Boolean assignment `a : Fin n → ZMod 2` is **non-constant** (`main.tex:451`) if
`a ≠ 0^n` and `a ≠ 1^n`. -/
def NonConstant {n : ℕ} (a : Fin n → ZMod 2) : Prop :=
  a ≠ (fun _ => 0) ∧ a ≠ (fun _ => 1)

/-- Bitwise complement of a Boolean assignment `a : Fin n → ZMod 2`. -/
def boolCompl {n : ℕ} (a : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun j => a j + 1

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nonConstant_iff_exists_zero_and_one {n : ℕ} {a : Fin n → ZMod 2} :
    NonConstant a ↔ (∃ p : Fin n, a p = 0) ∧ (∃ q : Fin n, a q = 1) := by
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · by_contra hall
      push Not at hall
      apply h1
      funext j
      rcases zmod2_eq_zero_or_one (a j) with hj | hj
      · exact absurd hj (hall j)
      · exact hj
    · by_contra hall
      push Not at hall
      apply h0
      funext j
      rcases zmod2_eq_zero_or_one (a j) with hj | hj
      · exact hj
      · exact absurd hj (hall j)
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrFun h q; rw [hq] at this; exact one_ne_zero this
    · have := congrFun h p; rw [hp] at this; exact zero_ne_one this

private theorem const_one_mem_of_pairSet {k n : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) {a b : Fin n → ZMod 2}
    (hab : posImplies Γ n a b)
    (h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b)
    (h11 : ((1 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b) :
    ∀ R ∈ Γ, (fun _ : Fin k => (1 : ZMod 2)) ∈ R := by
  intro R hR
  obtain ⟨u, hu⟩ := hne R hR
  let ψ : Fin k → ZMod 2 × ZMod 2 := fun t => if u t = 0 then (0, 1) else (1, 1)
  have hψ : ∀ t, ψ t ∈ pairSet a b := fun t => by
    dsimp only [ψ]; split_ifs <;> assumption
  have hfst : (fun t => (ψ t).1) = u := by
    funext t
    dsimp only [ψ]
    rcases zmod2_eq_zero_or_one (u t) with ht | ht <;> simp [ht]
  have hsnd : (fun t => (ψ t).2) = fun _ => 1 := by
    funext t; dsimp only [ψ]; split_ifs <;> rfl
  have hres := (posImplies_iff_pairSet.1 hab) R hR ψ hψ (by rwa [hfst])
  rwa [hsnd] at hres

private theorem const_zero_mem_of_pairSet {k n : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) {a b : Fin n → ZMod 2}
    (hab : posImplies Γ n a b)
    (h00 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b)
    (h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b) :
    ∀ R ∈ Γ, (fun _ : Fin k => (0 : ZMod 2)) ∈ R := by
  intro R hR
  obtain ⟨u, hu⟩ := hne R hR
  let ψ : Fin k → ZMod 2 × ZMod 2 := fun t => if u t = 0 then (0, 0) else (1, 0)
  have hψ : ∀ t, ψ t ∈ pairSet a b := fun t => by
    dsimp only [ψ]; split_ifs <;> assumption
  have hfst : (fun t => (ψ t).1) = u := by
    funext t
    dsimp only [ψ]
    rcases zmod2_eq_zero_or_one (u t) with ht | ht <;> simp [ht]
  have hsnd : (fun t => (ψ t).2) = fun _ => 0 := by
    funext t; dsimp only [ψ]; split_ifs <;> rfl
  have hres := (posImplies_iff_pairSet.1 hab) R hR ψ hψ (by rwa [hfst])
  rwa [hsnd] at hres

/-- Core structural dichotomy for distinct non-constant Boolean assignments with `(a, b) ∈ ℰ`:
`b` must be the bitwise complement `boolCompl a` (proving both `thm:equiv-boolean-no-lit` and
the Remark at `main.tex:708-714`). -/
theorem eq_or_eq_boolCompl_of_posImplies {k n : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    {a b : Fin n → ZMod 2} (ha : NonConstant a) (hab : posImplies Γ n a b) :
    b = a ∨ b = boolCompl a := by
  by_cases hba : b = a
  · exact Or.inl hba
  right
  have hdiff : ∃ j : Fin n, a j ≠ b j := by
    by_contra hall
    push Not at hall
    exact hba (funext fun j => (hall j).symm)
  obtain ⟨j₀, hj₀⟩ := hdiff
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := nonConstant_iff_exists_zero_and_one.1 ha
  have hnot01_11 : ¬ (((0 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b ∧
      ((1 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b) := fun ⟨h01, h11⟩ =>
    hnc ⟨1, const_one_mem_of_pairSet hne hab h01 h11⟩
  have hnot00_10 : ¬ (((0 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b ∧
      ((1 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b) := fun ⟨h00, h10⟩ =>
    hnc ⟨0, const_zero_mem_of_pairSet hne hab h00 h10⟩
  have hno_diag : ((0 : ZMod 2), (0 : ZMod 2)) ∉ pairSet a b ∧
      ((1 : ZMod 2), (1 : ZMod 2)) ∉ pairSet a b := by
    rcases zmod2_eq_zero_or_one (a j₀) with ha0 | ha1 <;>
      rcases zmod2_eq_zero_or_one (b j₀) with hb0 | hb1
    · exact absurd (ha0.trans hb0.symm) hj₀
    · have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b :=
        mem_image.2 ⟨j₀, mem_univ _, Prod.ext ha0 hb1⟩
      have hno11 : ((1 : ZMod 2), (1 : ZMod 2)) ∉ pairSet a b := fun h11 => hnot01_11 ⟨h01, h11⟩
      have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b := by
        rcases zmod2_eq_zero_or_one (b q) with hbq0 | hbq1
        · exact mem_image.2 ⟨q, mem_univ _, Prod.ext hq hbq0⟩
        · exact absurd (mem_image.2 ⟨q, mem_univ _, Prod.ext hq hbq1⟩) hno11
      exact ⟨fun h00 => hnot00_10 ⟨h00, h10⟩, hno11⟩
    · have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ pairSet a b :=
        mem_image.2 ⟨j₀, mem_univ _, Prod.ext ha1 hb0⟩
      have hno00 : ((0 : ZMod 2), (0 : ZMod 2)) ∉ pairSet a b := fun h00 => hnot00_10 ⟨h00, h10⟩
      have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ pairSet a b := by
        rcases zmod2_eq_zero_or_one (b p) with hbp0 | hbp1
        · exact absurd (mem_image.2 ⟨p, mem_univ _, Prod.ext hp hbp0⟩) hno00
        · exact mem_image.2 ⟨p, mem_univ _, Prod.ext hp hbp1⟩
      exact ⟨hno00, fun h11 => hnot01_11 ⟨h01, h11⟩⟩
    · exact absurd (ha1.trans hb1.symm) hj₀
  funext j
  have hmem : (a j, b j) ∈ pairSet a b := mem_image_of_mem _ (mem_univ j)
  rcases zmod2_eq_zero_or_one (a j) with haj | haj <;>
    rcases zmod2_eq_zero_or_one (b j) with hbj | hbj
  · exact absurd (by rw [haj, hbj] at hmem; exact hmem) hno_diag.1
  · simp [boolCompl, haj, hbj]
  · simp only [boolCompl, haj, hbj]; decide
  · exact absurd (by rw [haj, hbj] at hmem; exact hmem) hno_diag.2

/-! ### Theorem `thm:equiv-boolean-no-lit` and Remark (`main.tex:678-714`) -/

/-- **Theorem `thm:equiv-boolean-no-lit` (`main.tex:678-703`)**: for every `n : ℕ` and non-trivial,
non constant-satisfiable Boolean constraint language `Γ` of `k`-ary relations, the restriction of
`posImplies Γ n` to non-constant assignments `{0, 1}^n \ {0^n, 1^n}` is an equivalence relation. -/
theorem posImplies_nonConstant_equivalence {k : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable) (n : ℕ) :
    Equivalence (fun a b : {x : Fin n → ZMod 2 // NonConstant x} => posImplies Γ n a.1 b.1) := by
  refine ⟨fun _ _ h => h, ?_, fun hab hbc I ha => hbc I (hab I ha)⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rcases eq_or_eq_boolCompl_of_posImplies hne hnc ha hab with rfl | rfl
  · exact hab
  · rw [posImplies_iff_pairSet] at hab ⊢
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := nonConstant_iff_exists_zero_and_one.1 ha
    have hpeq : pairSet (boolCompl a) a = pairSet a (boolCompl a) := by
      ext ⟨x, y⟩
      simp only [pairSet, mem_image, mem_univ, true_and, Prod.mk.injEq, boolCompl]
      constructor
      · rintro ⟨j, rfl, rfl⟩
        rcases zmod2_eq_zero_or_one (a j) with hj | hj
        · refine ⟨q, ?_, ?_⟩
          · rw [hq, hj]; decide
          · rw [hq, hj]; decide
        · refine ⟨p, ?_, ?_⟩
          · rw [hp, hj]; decide
          · rw [hp, hj]; decide
      · rintro ⟨j, rfl, rfl⟩
        rcases zmod2_eq_zero_or_one (a j) with hj | hj
        · refine ⟨q, ?_, ?_⟩
          · rw [hq, hj]; decide
          · rw [hq, hj]; decide
        · refine ⟨p, ?_, ?_⟩
          · rw [hp, hj]; decide
          · rw [hp, hj]; decide
    intro R hR ψ hψ h1
    rw [hpeq] at hψ
    exact hab R hR ψ hψ h1

/-- **Remark (`main.tex:708-714`)**: for every non-constant Boolean assignment `a`, its
`posImplies`-equivalence class inside the non-constant assignments is either `{a}` or
`{a, boolCompl a}`. -/
theorem posImplies_nonConstant_class_eq {k n : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    {a : Fin n → ZMod 2} (ha : NonConstant a) :
    ({b : Fin n → ZMod 2 | NonConstant b ∧ posImplies Γ n a b} = {a}) ∨
      ({b : Fin n → ZMod 2 | NonConstant b ∧ posImplies Γ n a b} = {a, boolCompl a}) := by
  have hcomp_nc : NonConstant (boolCompl a) := by
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := nonConstant_iff_exists_zero_and_one.1 ha
    refine nonConstant_iff_exists_zero_and_one.2 ⟨⟨q, ?_⟩, ⟨p, ?_⟩⟩
    · simp only [boolCompl, hq]; decide
    · simp only [boolCompl, hp, zero_add]
  by_cases hcomp : posImplies Γ n a (boolCompl a)
  · right
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hab⟩
      exact (eq_or_eq_boolCompl_of_posImplies hne hnc ha hab).elim Or.inl Or.inr
    · rintro (rfl | rfl)
      · exact ⟨ha, fun _ h => h⟩
      · exact ⟨hcomp_nc, hcomp⟩
  · left
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hab⟩
      rcases eq_or_eq_boolCompl_of_posImplies hne hnc ha hab with rfl | rfl
      · rfl
      · exact absurd hab hcomp
    · rintro rfl
      exact ⟨ha, fun _ h => h⟩

/-! ### Lemma `lem:constraint-suffix-boolean` (`main.tex:719-738`) -/

/-- **Lemma `lem:constraint-suffix-boolean` (`main.tex:719-738`)**: given a non-trivial, non
constant-satisfiable Boolean language `Γ`, a positive constraint `C`, and a non-constant
assignment `a` falsifying `C`, there exists a positive instance `P_{a, C}` satisfied by `a` such
that every assignment satisfying `P_{a, C}` falsifies `C`. -/
theorem exists_constraint_suffix_boolean {k n : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    (C : PosConstraint Γ n) {a : Fin n → ZMod 2} (ha : NonConstant a)
    (haC : ¬ satisfiesPosConstraint a C) :
    ∃ P : Finset (PosConstraint Γ n),
      satisfiesPosInst a P ∧ ∀ c : Fin n → ZMod 2, satisfiesPosInst c P →
        ¬ satisfiesPosConstraint c C := by
  classical
  -- Step 1: Construct `H_a` ruling out the constant assignments `0^n` and `1^n`.
  have hR0_ex : ∃ R ∈ Γ, (fun _ : Fin k => (0 : ZMod 2)) ∉ R := by
    by_contra hall; push Not at hall; exact hnc ⟨0, hall⟩
  have hR1_ex : ∃ R ∈ Γ, (fun _ : Fin k => (1 : ZMod 2)) ∉ R := by
    by_contra hall; push Not at hall; exact hnc ⟨1, hall⟩
  obtain ⟨R0, hR0, h0not⟩ := hR0_ex
  obtain ⟨R1, hR1, h1not⟩ := hR1_ex
  obtain ⟨u, hu⟩ := hne R0 hR0
  obtain ⟨v, hv⟩ := hne R1 hR1
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := nonConstant_iff_exists_zero_and_one.1 ha
  let c0 : PosConstraint Γ n := ⟨⟨R0, hR0⟩, fun t => if u t = 0 then p else q⟩
  let c1 : PosConstraint Γ n := ⟨⟨R1, hR1⟩, fun t => if v t = 0 then p else q⟩
  let H_a : Finset (PosConstraint Γ n) := {c0, c1}
  have ha_H : satisfiesPosInst a H_a := by
    intro d hd
    rcases mem_insert.1 hd with rfl | hd1
    · have hev : (fun t => a (c0.scope t)) = u := by
        funext t
        dsimp only [c0]
        rcases zmod2_eq_zero_or_one (u t) with ht | ht <;> simp [ht, hp, hq]
      simpa only [satisfiesPosConstraint_iff, hev] using hu
    · rw [mem_singleton.1 hd1]
      have hev : (fun t => a (c1.scope t)) = v := by
        funext t
        dsimp only [c1]
        rcases zmod2_eq_zero_or_one (v t) with ht | ht <;> simp [ht, hp, hq]
      simpa only [satisfiesPosConstraint_iff, hev] using hv
  have hH_nc : ∀ c : Fin n → ZMod 2, satisfiesPosInst c H_a → NonConstant c := by
    intro c hc
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · have hc0 := hc c0 (mem_insert_self _ _)
      rw [h0] at hc0
      exact h0not hc0
    · have hc1 := hc c1 (mem_insert_of_mem (mem_singleton_self _))
      rw [h1] at hc1
      exact h1not hc1
  -- Step 2: Union separating instances `J_b` over non-constant `b ∉ [a]_ℰ` satisfying `C`.
  let bad : Finset (Fin n → ZMod 2) :=
    univ.filter fun b => NonConstant b ∧ ¬ posImplies Γ n a b ∧ satisfiesPosConstraint b C
  have hex : ∀ b ∈ bad, ∃ J : Finset (PosConstraint Γ n),
      satisfiesPosInst a J ∧ ¬ satisfiesPosInst b J := by
    intro b hb
    have hnot : ¬ posImplies Γ n a b := (mem_filter.1 hb).2.2.1
    unfold posImplies at hnot
    push Not at hnot
    exact hnot
  let J : (Fin n → ZMod 2) → Finset (PosConstraint Γ n) := fun b =>
    if h : b ∈ bad then (hex b h).choose else ∅
  let P : Finset (PosConstraint Γ n) := H_a ∪ bad.biUnion J
  refine ⟨P, ?_, ?_⟩
  · intro d hd
    rcases mem_union.1 hd with hdH | hdU
    · exact ha_H d hdH
    · obtain ⟨b, hb, hdb⟩ := mem_biUnion.1 hdU
      simp only [J, dite_eq_left hb] at hdb
      exact (hex b hb).choose_spec.1 d hdb
  · intro c hcP hcC
    have hcH : satisfiesPosInst c H_a := fun d hd => hcP d (mem_union_left _ hd)
    have hc_nc : NonConstant c := hH_nc c hcH
    by_cases hac : posImplies Γ n a c
    · have hca : posImplies Γ n c a :=
        (posImplies_nonConstant_equivalence hne hnc n).symm (x := ⟨a, ha⟩) (y := ⟨c, hc_nc⟩) hac
      exact haC ((posImplies_iff_forall_constraint.1 hca) C hcC)
    · have hc_bad : c ∈ bad := mem_filter.2 ⟨mem_univ _, hc_nc, hac, hcC⟩
      have hJc_sub : J c ⊆ P := (subset_biUnion_of_mem J hc_bad).trans subset_union_right
      have hcJc : satisfiesPosInst c (J c) := fun d hd => hcP d (hJc_sub hd)
      simp only [J, dite_eq_left hc_bad] at hcJc
      exact (hex c hc_bad).choose_spec.2 hcJc

/-! ### Theorem `thm:main-bool-nolit` (b): Positive Boolean Streaming Lower Bound -/

/-- In any non-redundant positive Boolean instance `I`, at most two constraints have only constant
witnesses, so there exists a sub-instance `G ⊆ I` of cardinality at least `I.card - 2` whose
constraints each admit a non-constant witness (`main.tex:749`). -/
theorem exists_good_constraints_card_ge {k n : ℕ} {Γ : Language 2 k}
    {I : Finset (PosConstraint Γ n)} (hI : PosNonRedundant I) :
    ∃ G : Finset (PosConstraint Γ n),
      G ⊆ I ∧ I.card - 2 ≤ G.card ∧
        ∀ c ∈ G, ∃ a : Fin n → ZMod 2, IsPosWitness I c a ∧ NonConstant a := by
  classical
  let good := I.filter fun c => ∃ a : Fin n → ZMod 2, IsPosWitness I c a ∧ NonConstant a
  let bad := I.filter fun c => ¬ ∃ a : Fin n → ZMod 2, IsPosWitness I c a ∧ NonConstant a
  have hsum : good.card + bad.card = I.card := Finset.card_filter_add_card_filter_not _
  have hbad_le : bad.card ≤ 2 := by
    have hwit : ∀ c ∈ bad, ∃ a : Fin n → ZMod 2, IsPosWitness I c a := fun c hc =>
      (posNonRedundant_iff_forall_exists_witness.1 hI) c (mem_filter.1 hc).1
    let pick : {c : PosConstraint Γ n // c ∈ bad} → Bool := fun c =>
      decide ((hwit c.1 c.2).choose = fun _ => 0)
    have hinj : Function.Injective pick := by
      intro c₁ c₂ h
      have hw₁ := (hwit c₁.1 c₁.2).choose_spec
      have hw₂ := (hwit c₂.1 c₂.2).choose_spec
      have hnotnc₁ : ¬ NonConstant (hwit c₁.1 c₁.2).choose := fun hnc =>
        (mem_filter.1 c₁.2).2 ⟨_, hw₁, hnc⟩
      have hnotnc₂ : ¬ NonConstant (hwit c₂.1 c₂.2).choose := fun hnc =>
        (mem_filter.1 c₂.2).2 ⟨_, hw₂, hnc⟩
      have hconst₁ : (hwit c₁.1 c₁.2).choose = (fun _ => 0) ∨
          (hwit c₁.1 c₁.2).choose = (fun _ => 1) := by
        unfold NonConstant at hnotnc₁; tauto
      have hconst₂ : (hwit c₂.1 c₂.2).choose = (fun _ => 0) ∨
          (hwit c₂.1 c₂.2).choose = (fun _ => 1) := by
        unfold NonConstant at hnotnc₂; tauto
      have heq_w : (hwit c₁.1 c₁.2).choose = (hwit c₂.1 c₂.2).choose := by
        by_cases h0 : (hwit c₁.1 c₁.2).choose = (fun _ => 0)
        · have hp1 : pick c₁ = true := by simp [pick, h0]
          have hp2 : pick c₂ = true := h.symm.trans hp1
          have h0' : (hwit c₂.1 c₂.2).choose = (fun _ => 0) := by
            simpa [pick] using hp2
          exact h0.trans h0'.symm
        · have h1 : (hwit c₁.1 c₁.2).choose = (fun _ => 1) := hconst₁.resolve_left h0
          have hp1 : pick c₁ = false := by simp [pick, h0]
          have hp2 : pick c₂ = false := h.symm.trans hp1
          have h0' : (hwit c₂.1 c₂.2).choose ≠ (fun _ => 0) := by
            simpa [pick] using hp2
          have h2 : (hwit c₂.1 c₂.2).choose = (fun _ => 1) := hconst₂.resolve_left h0'
          exact h1.trans h2.symm
      by_contra hne
      have hne' : c₁.1 ≠ c₂.1 := fun hval => hne (Subtype.ext hval)
      have hsat : satisfiesPosConstraint (hwit c₂.1 c₂.2).choose c₁.1 :=
        hw₂.1 c₁.1 (mem_erase.2 ⟨hne', (mem_filter.1 c₁.2).1⟩)
      rw [← heq_w] at hsat
      exact hw₁.2 hsat
    calc bad.card = Fintype.card {c : PosConstraint Γ n // c ∈ bad} := (Fintype.card_coe bad).symm
      _ ≤ Fintype.card Bool := Fintype.card_le_of_injective pick hinj
      _ = 2 := Fintype.card_bool
  exact ⟨good, filter_subset _ _, by omega, fun c hc => (mem_filter.1 hc).2⟩

/-- **Theorem `thm:main-bool-nolit` (b), concrete error `ε ≤ 1 / 2` (`main.tex:747-760`)**:
any randomized single-pass streaming algorithm deciding satisfiability of positive `CSP(Γ)` on
streams of length at most `posNrd Γ n + Fintype.card (PosConstraint Γ n)` with error `≤ ε ≤ 1 / 2`
and space `b` on prefixes of length at most `posNrd Γ n` satisfies
`(1 - Real.binEntropy ε / Real.log 2) * (posNrd Γ n - 2) ≤ b`. -/
theorem main_pos_boolean_lower_bound_concrete {σ : Type*} {k n b : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (μ : Randomized σ (PosConstraint Γ n) Bool)
    (hsol : μ.Solves ε (posStreamSatRel Γ n) (posNrd Γ n + Fintype.card (PosConstraint Γ n)))
    (hspace : μ.SpaceLE (posNrd Γ n) b) :
    (1 - Real.binEntropy ε / Real.log 2) * ((posNrd Γ n - 2 : ℕ) : ℝ) ≤ (b : ℝ) := by
  classical
  set m := posNrd Γ n
  obtain ⟨I, hI_nr, hI_card⟩ := exists_posNonRedundant_card_eq_posNrd Γ n
  obtain ⟨G, hG_sub, hG_ge, hG_wit⟩ := exists_good_constraints_card_ge hI_nr
  set t := G.card
  have ht_ge : m - 2 ≤ t := by dsimp only [m]; rw [← hI_card]; exact hG_ge
  have ht_le : t ≤ m := by dsimp only [m]; rw [← hI_card]; exact card_le_card hG_sub
  let e : Fin t ≃ G := (G.equivFinOfCardEq rfl).symm
  have hwit : ∀ r : Fin t, ∃ a : Fin n → ZMod 2, IsPosWitness I (e r).1 a ∧ NonConstant a :=
    fun r => hG_wit (e r).1 (e r).2
  let a : Fin t → (Fin n → ZMod 2) := fun r => (hwit r).choose
  have hP_ex : ∀ r : Fin t, ∃ P : Finset (PosConstraint Γ n),
      satisfiesPosInst (a r) P ∧
        ∀ c : Fin n → ZMod 2, satisfiesPosInst c P → ¬ satisfiesPosConstraint c (e r).1 :=
    fun r => exists_constraint_suffix_boolean hne hnc (e r).1
      (hwit r).choose_spec.2 (hwit r).choose_spec.1.2
  let P : Fin t → Finset (PosConstraint Γ n) := fun r => (hP_ex r).choose
  let u : BitString t → List (PosConstraint Γ n) := fun x =>
    (List.finRange t).filterMap fun j => if x j then some (e j).1 else none
  let v : Fin t → List (PosConstraint Γ n) := fun r => (P r).toList
  have hu_len (x : BitString t) : (u x).length ≤ m := by
    calc (u x).length ≤ (List.finRange t).length := List.length_filterMap_le _ _
      _ = t := List.length_finRange
      _ ≤ m := ht_le
  have hv_len (r : Fin t) : (v r).length ≤ Fintype.card (PosConstraint Γ n) := by
    rw [Finset.length_toList]
    exact card_le_univ (P r)
  have hu_mem (x : BitString t) (c : PosConstraint Γ n) :
      c ∈ (u x).toFinset ↔ ∃ j : Fin t, x j = true ∧ (e j).1 = c := by
    simp only [u, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hxj : x j = true
      · simp only [hxj, ↓reduceIte, Option.some.injEq] at hj
        exact ⟨j, hxj, hj⟩
      · simp [hxj] at hj
    · rintro ⟨j, hxj, rfl⟩
      exact ⟨j, by simp [hxj]⟩
  have hred (x : BitString t) (r : Fin t) :
      (!decide (PosSatisfiable (u x ++ v r).toFinset)) = x r := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hunsat
      by_contra hxr
      have hxrf : x r = false := Bool.eq_false_iff.2 hxr
      apply hunsat
      refine ⟨a r, ?_⟩
      intro c hc
      rw [List.toFinset_append, mem_union] at hc
      rcases hc with hcu | hcv
      · obtain ⟨j, hxj, rfl⟩ := (hu_mem x c).1 hcu
        have hjr : j ≠ r := fun h => by rw [h, hxrf] at hxj; exact Bool.false_ne_true hxj
        have hne_c : (e j).1 ≠ (e r).1 := fun h => hjr (e.injective (Subtype.ext h))
        exact (hwit r).choose_spec.1.1 (e j).1
          (mem_erase.2 ⟨hne_c, hG_sub (e j).2⟩)
      · have hcP : c ∈ P r := by simpa [v] using hcv
        exact (hP_ex r).choose_spec.1 c hcP
    · intro hxr ⟨c, hc⟩
      have hcP : satisfiesPosInst c (P r) := fun d hd =>
        hc d (by rw [List.toFinset_append, mem_union]; exact Or.inr (by simpa [v] using hd))
      have hcr : satisfiesPosConstraint c (e r).1 :=
        hc (e r).1 (by
          rw [List.toFinset_append, mem_union]
          exact Or.inl ((hu_mem x (e r).1).2 ⟨r, hxr, rfl⟩))
      exact (hP_ex r).choose_spec.2 c hcP hcr
  have hidx_lb : (1 - Real.binEntropy ε / Real.log 2) * (t : ℝ) ≤ (b : ℝ) := by
    refine randomizedStreaming_index_lower_bound hε μ hspace u v hu_len Bool.not fun x r => ?_
    have hlen : (u x ++ v r).length ≤ m + Fintype.card (PosConstraint Γ n) := by
      rw [List.length_append]
      exact Nat.add_le_add (hu_len x) (hv_len r)
    refine le_trans ?_ (hsol (u x ++ v r) hlen)
    unfold Randomized.errorProb
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono fun A hA => ?_)
    rw [Set.mem_ofPred_eq] at hA ⊢
    intro hsat
    exact hA (by rw [hsat, hred x r])
  have hcoeff_nonneg : 0 ≤ 1 - Real.binEntropy ε / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle : Real.binEntropy ε ≤ Real.log 2 := Real.binEntropy_le_log_two
    have hdiv : Real.binEntropy ε / Real.log 2 ≤ 1 := (div_le_one hlog2_pos).2 hle
    linarith
  have hcast : ((m - 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
  exact (mul_le_mul_of_nonneg_left hcast hcoeff_nonneg).trans hidx_lb

/-- **Theorem `thm:main-bool-nolit` (b), error `1 / 3` (`main.tex:747-760`)**:
`posNrd Γ n - 2 ≤ 15 * b`. -/
theorem main_pos_boolean_lower_bound_one_third {σ : Type*} {k n b : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    (μ : Randomized σ (PosConstraint Γ n) Bool)
    (hsol : μ.Solves (1 / 3) (posStreamSatRel Γ n) (posNrd Γ n + Fintype.card (PosConstraint Γ n)))
    (hspace : μ.SpaceLE (posNrd Γ n) b) :
    posNrd Γ n - 2 ≤ 15 * b := by
  have h1 := main_pos_boolean_lower_bound_concrete hne hnc (by norm_num) μ hsol hspace
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : ((posNrd Γ n - 2 : ℕ) : ℝ) / 15 ≤ (b : ℝ) := by
    calc ((posNrd Γ n - 2 : ℕ) : ℝ) / 15
        = (1 / 15 : ℝ) * ((posNrd Γ n - 2 : ℕ) : ℝ) := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * ((posNrd Γ n - 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ (b : ℝ) := h1
  have h4 : ((posNrd Γ n - 2 : ℕ) : ℝ) ≤ (15 * b : ℕ) := by push_cast; linarith
  exact_mod_cast h4

/-- **Theorem `thm:main-bool-nolit` (b), asymptotic `o(NRD_n(Γ))` impossibility
(`main.tex:129-133, 471, 747-760`)**: for every non-trivial, non constant-satisfiable Boolean
constraint language `Γ`, no family of randomized streaming algorithms decides satisfiability of
positive `CSP(Γ)` with error at most `1 / 3` in `o(posNrd Γ n)` space. -/
theorem main_pos_boolean_lower_bound_not_littleO {k : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable)
    (σ : ℕ → Type*) (b : ℕ → ℕ)
    (halg : ∀ n, ∃ μ : Randomized (σ n) (PosConstraint Γ n) Bool,
      μ.Solves (1 / 3) (posStreamSatRel Γ n) (posNrd Γ n + Fintype.card (PosConstraint Γ n)) ∧
        μ.SpaceLE (posNrd Γ n) (b n)) :
    ¬ ((fun n : ℕ => (b n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (posNrd Γ n : ℝ))) := by
  intro ho
  have hΓ : Γ.NonTrivial := Language.nonTrivial_of_nonConstantSatisfiable hne hnc
  have hk : 0 < k := Language.arity_pos_of_nonTrivial hΓ
  have hev := (Asymptotics.isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 30 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let n := max N (4 * k)
  obtain ⟨μ, hsol, hspace⟩ := halg n
  have hub := hN n (le_max_left N (4 * k))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hub
  have hnrd_ge4 : 4 ≤ posNrd Γ n := by
    have hdiv : n / k ≤ posNrd Γ n := div_le_posNrd_of_nonTrivial hΓ n
    have h4 : 4 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (le_max_right N (4 * k))
    omega
  have hlb := main_pos_boolean_lower_bound_concrete hne hnc (by norm_num) μ hsol hspace
  have hstrict := one_fifteenth_lt_one_sub_binEntropy_one_third
  have hhalf : (posNrd Γ n : ℝ) / 2 ≤ ((posNrd Γ n - 2 : ℕ) : ℝ) := by
    have hsub : ((posNrd Γ n - 2 : ℕ) : ℝ) = (posNrd Γ n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ posNrd Γ n)]; norm_num
    have h4r : (4 : ℝ) ≤ (posNrd Γ n : ℝ) := by exact_mod_cast hnrd_ge4
    linarith
  have hnrd_pos : (0 : ℝ) < (posNrd Γ n : ℝ) := by exact_mod_cast (show 0 < posNrd Γ n by omega)
  have h1 : (1 / 30 : ℝ) * (posNrd Γ n : ℝ) <
      (1 - Real.binEntropy (1 / 3) / Real.log 2) * ((posNrd Γ n - 2 : ℕ) : ℝ) := by
    calc (1 / 30 : ℝ) * (posNrd Γ n : ℝ)
        = (1 / 15 : ℝ) * ((posNrd Γ n : ℝ) / 2) := by ring
      _ < (1 - Real.binEntropy (1 / 3) / Real.log 2) * ((posNrd Γ n : ℝ) / 2) :=
          mul_lt_mul_of_pos_right hstrict (by linarith)
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * ((posNrd Γ n - 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hhalf (by linarith)
  linarith

/-- **Theorem `thm:main-bool-nolit` (Main positive Boolean CSP result, `main.tex:466-473`)**:
for every non-trivial, non constant-satisfiable Boolean constraint language `Γ`:
(a) deterministic streaming satisfiability in `O_{2,k}(posNrd Γ n * log n)` space;
(b) no randomized streaming algorithm in `o(posNrd Γ n)` space. -/
theorem main_pos_boolean_theorem {k : ℕ} {Γ : Language 2 k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (posNrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (PosConstraint Γ n), posStreamSatRel Γ n s ((posGreedySatAlg Γ n).run s)) ∧
        (∀ L : ℕ, (posGreedySatAlg Γ n).SpaceLE L b)) ∧
    (∀ (σ : ℕ → Type*) (b : ℕ → ℕ),
      (∀ n, ∃ μ : Randomized (σ n) (PosConstraint Γ n) Bool,
        μ.Solves (1 / 3) (posStreamSatRel Γ n) (posNrd Γ n + Fintype.card (PosConstraint Γ n)) ∧
          μ.SpaceLE (posNrd Γ n) (b n)) →
      ¬ ((fun n : ℕ => (b n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (posNrd Γ n : ℝ)))) :=
  ⟨main_pos_upper_bound Γ, fun σ b halg =>
    main_pos_boolean_lower_bound_not_littleO hne hnc σ b halg⟩

end Papers.arxiv_2604_21922
