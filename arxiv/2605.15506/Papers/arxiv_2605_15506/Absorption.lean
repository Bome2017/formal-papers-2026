module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimin Zhang, Yechuan Xia, Chunxiao Li,
   Jianwen Li, Moshe Y. Vardi, Vijay Ganesh, "Understanding CDCL Solvers via Scalability Studies
   and Proofdoors", arXiv:2605.15506, https://arxiv.org/abs/2605.15506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.Simplification
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.Resolution
public import Papers.arxiv_2605_15506.Interpolation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Clause Absorption, Subsumption, Refutation of Appendix C Claims, and Prime-Implicate Repair

This module formalizes Section 3.4 and Appendix C (`\label{app:absorption-transition}`,
`main.tex:899-1022`) from Shimin Zhang, Yechuan Xia, Chunxiao Li, Jianwen Li, Moshe Y. Vardi,
and Vijay Ganesh, *"Understanding CDCL Solvers via Scalability Studies and Proofdoors"*
(`arXiv:2605.15506`).

## Main definitions

* `Papers.arxiv_2605_15506.UPDerivesLit`, `Papers.arxiv_2605_15506.UPDerivesBot`:
  order-independent unit-propagation derivability of literals and contradiction $\bot$,
  proved equivalent to `Cslib.Logic.PL.CNF.unitPropagate` / `CNF.unitTrail` on duplicate-free
  formulas.
* `Papers.arxiv_2605_15506.AbsorbsClause`, `Papers.arxiv_2605_15506.AbsorbsCNF`:
  clause and CNF absorption via unit propagation (`def:clause-absorption`, `main.tex:474-478`,
  `main.tex:917-928`).
* `Papers.arxiv_2605_15506.primeImplicatesCNF`: canonical finite CNF of all clauses over
  `φ.vars` derivable by propositional resolution (`Cslib.Logic.PL.CNF.Derives`).

## Main results

* `Papers.arxiv_2605_15506.absorbsClause_of_subset`:
  **Lemma `lem:subsumption`** (`main.tex:956-1004`), subsumption preserves absorption.
* `Papers.arxiv_2605_15506.standing_hypotheses_nonvacuity`:
  non-degenerate joint inhabitation of all standing hypotheses on `Fin 4`.
* `Papers.arxiv_2605_15506.counterexample_dp_completeness`,
  `Papers.arxiv_2605_15506.not_dp_completeness`:
  formal refutation of **Lemma `lem:dp-completeness`** (`main.tex:942-946`), holding across
  every elimination order and under BVE subsumption/tautology post-processing
  (`main.tex:1015-1022`).
* `Papers.arxiv_2605_15506.counterexample_absorption_main`,
  `Papers.arxiv_2605_15506.not_absorption_main`:
  formal refutation of **Theorem `thm:absorption-main`** (`main.tex:932-936`), with
  $F = A \cup B \cup I_s$ extending $A \wedge B$ and absorbing $I_s$ yet failing to absorb the
  interpolant $I = \{(x)\}$.
* `Papers.arxiv_2605_15506.primeImplicates_complete`,
  `Papers.arxiv_2605_15506.absorbsCNF_of_absorbs_primeImplicates`,
  `Papers.arxiv_2605_15506.absorbsCNF_primeImplicates_iff`:
  sharp mathematical repair replacing DP elimination of $L_A$ by resolution/prime-implicate
  closure over $V_s$.
-/

public section

namespace Papers.arxiv_2605_15506

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Unit-propagation derivability and equivalence with `CNF.unitPropagate` -/

/-- Order-independent unit-propagation derivability of a literal `l` from a CNF formula `F`
($F \vdash_{\mathrm{UP}} l$): `l` is forced whenever some clause `C ∈ F` contains `l` and every
other literal `k ∈ C` (`k ≠ l`) already has its negation derived. -/
inductive UPDerivesLit (F : CNF V) : Literal V → Prop
  | step {C : Clause V} {l : Literal V} (hC : C ∈ F) (hl : l ∈ C)
      (hfals : ∀ k ∈ C, k ≠ l → UPDerivesLit F k.negate) : UPDerivesLit F l

/-- Unit-propagation derivability of contradiction $\bot$ from `F` ($F \vdash_{\mathrm{UP}} \bot$):
some clause `C ∈ F` has every literal falsified by unit propagation. -/
def UPDerivesBot (F : CNF V) : Prop :=
  ∃ C ∈ F, ∀ k ∈ C, UPDerivesLit F k.negate

/-- A unit clause `[l] ∈ F` immediately derives `l` by unit propagation. -/
theorem upDerivesLit_of_singleton {F : CNF V} {l : Literal V} (h : [l] ∈ F) :
    UPDerivesLit F l :=
  UPDerivesLit.step h List.mem_cons_self fun _ hk hne ↦
    absurd (List.mem_singleton.mp hk) hne

/-- The empty clause `[] ∈ F` immediately derives contradiction $\bot$ by unit propagation. -/
theorem upDerivesBot_of_nil_mem {F : CNF V} (h : [] ∈ F) : UPDerivesBot F :=
  ⟨[], h, fun _ hk ↦ absurd hk List.not_mem_nil⟩

/-- Monotonicity of unit-propagation literal derivation with respect to adding clauses. -/
theorem UPDerivesLit.mono {F₁ F₂ : CNF V} {l : Literal V} (hsub : ∀ C ∈ F₁, C ∈ F₂)
    (h : UPDerivesLit F₁ l) : UPDerivesLit F₂ l := by
  induction h with
  | step hC hl _ ih => exact UPDerivesLit.step (hsub _ hC) hl ih

/-- Monotonicity of unit-propagation contradiction derivation with respect to adding clauses. -/
theorem UPDerivesBot.mono {F₁ F₂ : CNF V} (hsub : ∀ C ∈ F₁, C ∈ F₂) (h : UPDerivesBot F₁) :
    UPDerivesBot F₂ := by
  obtain ⟨C, hC, hfals⟩ := h
  exact ⟨C, hsub C hC, fun k hk ↦ (hfals k hk).mono hsub⟩

/-- Deriving both `l` and `l.negate` by unit propagation yields contradiction $\bot$. -/
theorem upDerivesBot_of_complementary {F : CNF V} {l : Literal V}
    (h1 : UPDerivesLit F l) (h2 : UPDerivesLit F l.negate) : UPDerivesBot F := by
  cases h2 with
  | step hC hl hfals =>
    refine ⟨_, hC, fun k hk ↦ ?_⟩
    by_cases hkeq : k = l.negate
    · subst hkeq
      simpa using h1
    · exact hfals k hk hkeq

/-- Soundness of unit-propagation literal derivation: every model of `F` satisfies every derived
literal. -/
theorem eval_of_upDerivesLit {F : CNF V} {l : Literal V} (h : UPDerivesLit F l)
    {σ : V → Bool} (hσ : F.eval σ = true) : Literal.eval σ l = true := by
  induction h with
  | @step C l hC _ _ ih =>
    have hCsat : Clause.eval σ C = true := (CNF.eval_eq_true_iff σ F).mp hσ C hC
    obtain ⟨k, hk, hσk⟩ := (Clause.eval_eq_true_iff σ C).mp hCsat
    by_cases hkl : k = l
    · subst hkl
      exact (Literal.eval_eq_true_iff σ k).mpr hσk
    · have hneg := ih k hk hkl
      rw [Literal.eval_negate, Bool.not_eq_true'] at hneg
      have hpos : Literal.eval σ k = true := (Literal.eval_eq_true_iff σ k).mpr hσk
      exact absurd (hneg.symm.trans hpos) Bool.false_ne_true

/-- Soundness of unit-propagation contradiction: if $F \vdash_{\mathrm{UP}} \bot$ then `F` is
unsatisfiable. -/
theorem not_satisfiable_of_upDerivesBot {F : CNF V} (h : UPDerivesBot F) : ¬ F.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨C, hC, hfals⟩ := h
  obtain ⟨k, hk, hσk⟩ := (Clause.eval_eq_true_iff σ C).mp ((CNF.eval_eq_true_iff σ F).mp hσ C hC)
  have hneg := eval_of_upDerivesLit (hfals k hk) hσ
  rw [Literal.eval_negate, Bool.not_eq_true'] at hneg
  have hpos : Literal.eval σ k = true := (Literal.eval_eq_true_iff σ k).mpr hσk
  exact Bool.false_ne_true (hneg.symm.trans hpos)

/-- If every clause of `F` contains at least two distinct literals, unit propagation derives no
literals. -/
theorem not_upDerivesLit_of_two_le_card [DecidableEq V] {F : CNF V}
    (hcard : ∀ C ∈ F, 2 ≤ C.toFinset.card) (l : Literal V) : ¬ UPDerivesLit F l := by
  intro h
  induction h with
  | @step C l hC _ _ ih =>
    have hlt : 1 < C.toFinset.card := lt_of_lt_of_le (by decide : 1 < 2) (hcard C hC)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    by_cases hal : a = l
    · exact ih b (List.mem_toFinset.mp hb) fun hbl ↦ hab (hal.trans hbl.symm)
    · exact ih a (List.mem_toFinset.mp ha) hal

/-- If every clause of `F` contains at least two distinct literals, unit propagation cannot derive
contradiction $\bot$. -/
theorem not_upDerivesBot_of_two_le_card [DecidableEq V] {F : CNF V}
    (hcard : ∀ C ∈ F, 2 ≤ C.toFinset.card) : ¬ UPDerivesBot F := by
  rintro ⟨C, hC, hfals⟩
  have hne : C.toFinset.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (hcard C hC))
  obtain ⟨k, hk⟩ := hne
  exact not_upDerivesLit_of_two_le_card hcard k.negate (hfals k (List.mem_toFinset.mp hk))

section OperationalUPBridge

variable [DecidableEq V]

private theorem upDerivesLit_of_restrict {F : CNF V} {u l : Literal V}
    (hu : UPDerivesLit F u) (hl : UPDerivesLit (F.restrict u.1 u.2) l) :
    UPDerivesLit F l := by
  induction hl with
  | @step C' l hC' hl' _ ih =>
    obtain ⟨C, hC, _, rfl⟩ := CNF.mem_restrict.mp hC'
    have hlC : l ∈ C := (List.mem_filter.mp hl').1
    refine UPDerivesLit.step hC hlC fun k hk hkl ↦ ?_
    by_cases hku : k = (u.1, !u.2)
    · subst hku
      have hneg : Std.Sat.Literal.negate (u.1, !u.2) = u := by
        rcases u with ⟨v, b⟩
        cases b <;> rfl
      rw [hneg]
      exact hu
    · exact ih k (List.mem_filter.mpr ⟨hk, by simpa using hku⟩) hkl

private theorem upDerivesBot_of_restrict {F : CNF V} {u : Literal V}
    (hu : UPDerivesLit F u) (hbot : UPDerivesBot (F.restrict u.1 u.2)) :
    UPDerivesBot F := by
  obtain ⟨C', hC', hfals⟩ := hbot
  obtain ⟨C, hC, _, rfl⟩ := CNF.mem_restrict.mp hC'
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  by_cases hku : k = (u.1, !u.2)
  · subst hku
    have hneg : Std.Sat.Literal.negate (u.1, !u.2) = u := by
      rcases u with ⟨v, b⟩
      cases b <;> rfl
    rw [hneg]
    exact hu
  · exact upDerivesLit_of_restrict hu (hfals k (List.mem_filter.mpr ⟨hk, by simpa using hku⟩))

private theorem unitPropagateWithTrailAux_eq_of_le {n m : ℕ} {ψ : CNF V}
    (hn : ψ.length ≤ n) (hm : ψ.length ≤ m) :
    CNF.unitPropagateWithTrailAux n ψ = CNF.unitPropagateWithTrailAux m ψ := by
  induction n generalizing m ψ with
  | zero =>
    have hnil : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    subst hnil
    cases m <;> rfl
  | succ n' ihn =>
    cases hfind : ψ.findUnit? with
    | none =>
      cases m with
      | zero => simp [CNF.unitPropagateWithTrailAux, hfind]
      | succ m' => simp [CNF.unitPropagateWithTrailAux, hfind]
    | some w =>
      have hpos : 0 < ψ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hfind)
      have hmne : m ≠ 0 := by omega
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmne
      have hlt : (ψ.restrict w.1 w.2).length < ψ.length :=
        CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hfind) List.mem_cons_self
      simp only [CNF.unitPropagateWithTrailAux, hfind]
      rw [ihn (by omega) (by omega : (ψ.restrict w.1 w.2).length ≤ m')]

private theorem unitTrail_eq_cons_of_findUnit? {φ : CNF V} {u : Literal V}
    (hsome : φ.findUnit? = some u) :
    φ.unitTrail = u :: (φ.restrict u.1 u.2).unitTrail := by
  have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hsome)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : (φ.restrict u.1 u.2).length < φ.length :=
    CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hsome) List.mem_cons_self
  simp only [CNF.unitTrail, CNF.unitPropagateWithTrail]
  rw [hk]
  simp only [CNF.unitPropagateWithTrailAux, hsome]
  rw [unitPropagateWithTrailAux_eq_of_le (by omega) le_rfl]

private theorem unitPropagate_eq_of_findUnit? {φ : CNF V} {u : Literal V}
    (hsome : φ.findUnit? = some u) :
    φ.unitPropagate = (φ.restrict u.1 u.2).unitPropagate := by
  have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some hsome)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : (φ.restrict u.1 u.2).length < φ.length :=
    CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some hsome) List.mem_cons_self
  simp only [CNF.unitPropagate, CNF.unitPropagateWithTrail]
  rw [hk]
  simp only [CNF.unitPropagateWithTrailAux, hsome]
  rw [unitPropagateWithTrailAux_eq_of_le (by omega) le_rfl]

/-- Every literal on `Cslib.Logic.PL.CNF.unitTrail` is derived by `UPDerivesLit`. -/
theorem upDerivesLit_of_mem_unitTrail {F : CNF V} {l : Literal V} (hl : l ∈ F.unitTrail) :
    UPDerivesLit F l := by
  induction F using CNF.unitPropagate_ind with
  | base φ hnone =>
    have hnil : φ.unitTrail = [] := by
      rw [CNF.unitTrail, CNF.unitPropagateWithTrail]
      cases hlen : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]
    simp [hnil] at hl
  | step φ u hsome ih =>
    have hu : UPDerivesLit φ u := upDerivesLit_of_singleton (CNF.mem_of_findUnit?_eq_some hsome)
    rw [unitTrail_eq_cons_of_findUnit? hsome, List.mem_cons] at hl
    rcases hl with rfl | hl'
    · exact hu
    · exact upDerivesLit_of_restrict hu (ih hl')

/-- A conflict `[] ∈ F.unitPropagate` from `CslibFrontier` certifies `UPDerivesBot F`. -/
theorem upDerivesBot_of_nil_mem_unitPropagate {F : CNF V} (h : [] ∈ F.unitPropagate) :
    UPDerivesBot F := by
  induction F using CNF.unitPropagate_ind with
  | base φ hnone =>
    have hprop : φ.unitPropagate = φ := by
      rw [CNF.unitPropagate, CNF.unitPropagateWithTrail]
      cases hlen : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]
    rw [hprop] at h
    exact upDerivesBot_of_nil_mem h
  | step φ u hsome ih =>
    have hu : UPDerivesLit φ u := upDerivesLit_of_singleton (CNF.mem_of_findUnit?_eq_some hsome)
    rw [unitPropagate_eq_of_findUnit? hsome] at h
    exact upDerivesBot_of_restrict hu (ih h)

private theorem mem_restrictList_of_not_sat {F : CNF V} {assign : List (Literal V)} {C : Clause V}
    (hC : C ∈ F) (hunsat : ∀ l ∈ C, l ∉ assign) :
    (C.filter fun k ↦ decide (k.negate ∉ assign)) ∈ F.restrictList assign := by
  induction assign generalizing F C with
  | nil =>
    simp [CNF.restrictList, hC]
  | cons u us ih =>
    rw [CNF.restrictList_cons]
    have huC : u ∉ C := fun hmem ↦ hunsat u hmem List.mem_cons_self
    let C₁ : Clause V := C.filter (· ≠ (u.1, !u.2))
    have hC₁ : C₁ ∈ F.restrict u.1 u.2 := CNF.mem_restrict.mpr ⟨C, hC, huC, rfl⟩
    have hunsat₁ : ∀ l ∈ C₁, l ∉ us := fun l hl hmem ↦
      hunsat l (List.mem_filter.mp hl).1 (List.mem_cons_of_mem u hmem)
    have hmem := ih hC₁ hunsat₁
    have hEq : (C₁.filter fun k ↦ decide (k.negate ∉ us)) =
        C.filter fun k ↦ decide (k.negate ∉ u :: us) := by
      simp only [C₁, List.filter_filter]
      refine List.filter_congr fun k _ ↦ ?_
      have hne : (k ≠ (u.1, !u.2)) ↔ k.negate ≠ u := by
        rcases k with ⟨vk, bk⟩
        rcases u with ⟨vu, bu⟩
        cases bk <;> cases bu <;> simp [Std.Sat.Literal.negate]
      by_cases h1 : k.negate = u <;> by_cases h2 : k.negate ∈ us <;> simp_all
    rwa [hEq] at hmem

private theorem not_mem_and_negate_mem_unitTrail {F : CNF V} {k : Literal V}
    (h1 : k ∈ F.unitTrail) (h2 : k.negate ∈ F.unitTrail) : False := by
  have hnd := CNF.unitTrail_nodup_vars F
  have hne : k ≠ k.negate := by
    rcases k with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate]
  have haux : ∀ (ts : List (Literal V)), (ts.map Prod.fst).Nodup →
      k ∈ ts → k.negate ∈ ts → False := by
    intro ts hts h1' h2'
    induction ts with
    | nil => simp at h1'
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hts
      rcases List.mem_cons.mp h1' with rfl | h1xs
      · rcases List.mem_cons.mp h2' with hEq | h2xs
        · exact hne hEq.symm
        · exact hts.1 (List.mem_map.mpr ⟨k.negate, h2xs, by
            rcases k with ⟨v, b⟩; rfl⟩)
      · rcases List.mem_cons.mp h2' with hEq | h2xs
        · exact hts.1 (List.mem_map.mpr ⟨k, h1xs, by
            rw [← hEq]; rcases k with ⟨v, b⟩; rfl⟩)
        · exact ih hts.2 h1xs h2xs
  exact haux F.unitTrail hnd h1 h2

/-- Completeness bridge to `CslibFrontier.Logics.Propositional.CNF.unitPropagate`: on any CNF
formula with duplicate-free clauses, every literal derived by `UPDerivesLit` appears on
`F.unitTrail` unless `F.unitPropagate` already derives the empty clause `[]`. -/
theorem mem_unitTrail_or_nil_mem_unitPropagate_of_upDerivesLit {F : CNF V}
    (hnodup : ∀ C ∈ F, C.Nodup) {l : Literal V} (h : UPDerivesLit F l) :
    l ∈ F.unitTrail ∨ [] ∈ F.unitPropagate := by
  by_cases hbot : [] ∈ F.unitPropagate
  · exact Or.inr hbot
  · left
    induction h with
    | @step C l hC hl _ ih =>
      by_cases hltrail : l ∈ F.unitTrail
      · exact hltrail
      · exfalso
        have hunsat : ∀ k ∈ C, k ∉ F.unitTrail := by
          intro k hk hktrail
          by_cases hkl : k = l
          · exact hltrail (hkl ▸ hktrail)
          · exact not_mem_and_negate_mem_unitTrail hktrail (ih k hk hkl)
        let filt : Clause V := C.filter fun k ↦ decide (k.negate ∉ F.unitTrail)
        have hrem : filt ∈ F.unitPropagate := by
          rw [CNF.unitPropagate_eq_restrictList]
          exact mem_restrictList_of_not_sat hC hunsat
        by_cases hneg : l.negate ∈ F.unitTrail
        · have hnil : filt = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk
            by_cases hkl : k = l
            · subst hkl; simp [hneg]
            · simp [ih k hk hkl]
          exact hbot (hnil ▸ hrem)
        · have hsub : ∀ k, k ∈ filt ↔ k = l := by
            intro k
            simp only [filt, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨hkC, hknt⟩
              by_contra hkl
              exact hknt (ih k hkC hkl)
            · rintro rfl
              exact ⟨hl, hneg⟩
          have hnd' : filt.Nodup := (hnodup C hC).filter _
          have hsing : filt = [l] := by
            cases hfilt : filt with
            | nil =>
              have hlmem : l ∈ filt := (hsub l).mpr rfl
              rw [hfilt] at hlmem
              exact absurd hlmem List.not_mem_nil
            | cons a as =>
              have ha : a = l := (hsub a).mp (hfilt ▸ List.mem_cons_self)
              subst ha
              cases as with
              | nil => rfl
              | cons b bs =>
                have hb : b = a :=
                  (hsub b).mp (hfilt ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                subst hb
                rw [hfilt, List.nodup_cons] at hnd'
                exact absurd List.mem_cons_self hnd'.1
          have hne1 := CNF.length_ne_one_of_mem_unitPropagate hrem
          rw [hsing] at hne1
          exact hne1 rfl

/-- Completeness bridge for contradiction: on any CNF formula with duplicate-free clauses,
`UPDerivesBot F` holds iff `[] ∈ F.unitPropagate`. -/
theorem nil_mem_unitPropagate_iff_upDerivesBot {F : CNF V} (hnodup : ∀ C ∈ F, C.Nodup) :
    [] ∈ F.unitPropagate ↔ UPDerivesBot F := by
  refine ⟨upDerivesBot_of_nil_mem_unitPropagate, fun h ↦ ?_⟩
  by_contra hbot
  obtain ⟨C, hC, hfals⟩ := h
  have htr : ∀ k ∈ C, k.negate ∈ F.unitTrail := fun k hk ↦
    (mem_unitTrail_or_nil_mem_unitPropagate_of_upDerivesLit hnodup (hfals k hk)).resolve_right hbot
  have hunsat : ∀ k ∈ C, k ∉ F.unitTrail := fun k hk hktrail ↦
    not_mem_and_negate_mem_unitTrail hktrail (htr k hk)
  have hrem : (C.filter fun k ↦ decide (k.negate ∉ F.unitTrail)) ∈ F.unitPropagate := by
    rw [CNF.unitPropagate_eq_restrictList]
    exact mem_restrictList_of_not_sat hC hunsat
  have hnil : (C.filter fun k ↦ decide (k.negate ∉ F.unitTrail)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    simp [htr k hk]
  exact hbot (hnil ▸ hrem)

end OperationalUPBridge

/-! ### Clause absorption and Lemma `lem:subsumption` (`main.tex:474-486`, `917-1004`) -/

section Absorption

variable [DecidableEq V]

/-- The set of unit clauses $\neg(C \setminus \{\ell\})$ negating every literal of `C` other
than `l`. -/
def negOtherUnits (C : Clause V) (l : Literal V) : CNF V :=
  (C.filter (· ≠ l)).map fun k ↦ [k.negate]

/-- Membership characterization for `negOtherUnits C l`. -/
theorem mem_negOtherUnits_iff {C : Clause V} {l : Literal V} {D : Clause V} :
    D ∈ negOtherUnits C l ↔ ∃ k ∈ C, k ≠ l ∧ D = [k.negate] := by
  simp only [negOtherUnits, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hne⟩, rfl⟩
    exact ⟨k, hk, hne, rfl⟩
  · rintro ⟨k, hk, hne, rfl⟩
    exact ⟨k, ⟨hk, hne⟩, rfl⟩

/-- **Definition `def:clause-absorption`** (`main.tex:474-478`, `917-928`, with the empty-clause
condition at `main.tex:987-989` matching Atserias--Fichte--Thurley 2011): `F` absorbs a clause
`C` ($F \vdash_{\mathrm{abs}} C$) iff `C = []` implies $F \vdash_{\mathrm{UP}} \bot$ and for
every literal `l ∈ C`, $F \wedge \neg(C \setminus \{l\}) \vdash_{\mathrm{UP}} l$ or $\bot$. -/
def AbsorbsClause (F : CNF V) (C : Clause V) : Prop :=
  (C = [] → UPDerivesBot F) ∧
    ∀ l ∈ C, UPDerivesLit (F ++ negOtherUnits C l) l ∨ UPDerivesBot (F ++ negOtherUnits C l)

/-- `F` absorbs a CNF formula `G` iff `F` absorbs every clause `C ∈ G` (`main.tex:927`). -/
def AbsorbsCNF (F G : CNF V) : Prop :=
  ∀ C ∈ G, AbsorbsClause F C

/-- Semantic characterization of `AbsorbsCNF`. -/
theorem absorbsCNF_iff {F G : CNF V} :
    AbsorbsCNF F G ↔ ∀ C ∈ G, AbsorbsClause F C :=
  Iff.rfl

/-- Clause absorption depends only on the underlying literal set `C.toFinset`. -/
theorem absorbsClause_congr {F : CNF V} {C₁ C₂ : Clause V} (h : C₁.toFinset = C₂.toFinset) :
    AbsorbsClause F C₁ ↔ AbsorbsClause F C₂ := by
  have hmem : ∀ l, l ∈ C₁ ↔ l ∈ C₂ := fun l ↦ by
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  have hneg : ∀ l D, D ∈ F ++ negOtherUnits C₁ l ↔ D ∈ F ++ negOtherUnits C₂ l := by
    intro l D
    simp only [List.mem_append, mem_negOtherUnits_iff, hmem]
  constructor
  · rintro ⟨hnil, hall⟩
    refine ⟨fun h2 ↦ hnil (List.eq_nil_iff_forall_not_mem.mpr fun l hl ↦
      List.not_mem_nil (h2 ▸ (hmem l).mp hl)), fun l hl ↦ ?_⟩
    rcases hall l ((hmem l).mpr hl) with hlit | hbot
    · exact Or.inl (hlit.mono fun D hD ↦ (hneg l D).mp hD)
    · exact Or.inr (hbot.mono fun D hD ↦ (hneg l D).mp hD)
  · rintro ⟨hnil, hall⟩
    refine ⟨fun h1 ↦ hnil (List.eq_nil_iff_forall_not_mem.mpr fun l hl ↦
      List.not_mem_nil (h1 ▸ (hmem l).mpr hl)), fun l hl ↦ ?_⟩
    rcases hall l ((hmem l).mp hl) with hlit | hbot
    · exact Or.inl (hlit.mono fun D hD ↦ (hneg l D).mpr hD)
    · exact Or.inr (hbot.mono fun D hD ↦ (hneg l D).mpr hD)

/-- Monotonicity of clause absorption under adding clauses to `F`. -/
theorem AbsorbsClause.mono {F₁ F₂ : CNF V} {C : Clause V} (hsub : ∀ D ∈ F₁, D ∈ F₂)
    (h : AbsorbsClause F₁ C) : AbsorbsClause F₂ C := by
  refine ⟨fun hnil ↦ (h.1 hnil).mono hsub, fun l hl ↦ ?_⟩
  have hsub' : ∀ D ∈ F₁ ++ negOtherUnits C l, D ∈ F₂ ++ negOtherUnits C l := by
    intro D hD
    rcases List.mem_append.mp hD with h1 | h2
    · exact List.mem_append_left _ (hsub D h1)
    · exact List.mem_append_right _ h2
  rcases h.2 l hl with hlit | hbot
  · exact Or.inl (hlit.mono hsub')
  · exact Or.inr (hbot.mono hsub')

/-- Every clause already present in `F` is absorbed by `F` (`main.tex:467`). -/
theorem absorbsClause_of_mem {F : CNF V} {C : Clause V} (hC : C ∈ F) : AbsorbsClause F C := by
  refine ⟨fun hnil ↦ upDerivesBot_of_nil_mem (hnil ▸ hC), fun l hl ↦ Or.inl ?_⟩
  refine UPDerivesLit.step (List.mem_append_left _ hC) hl fun k hk hkl ↦ ?_
  exact upDerivesLit_of_singleton (List.mem_append_right _
    (mem_negOtherUnits_iff.mpr ⟨k, hk, hkl, rfl⟩))

/-- Every CNF formula absorbs itself. -/
theorem absorbsCNF_self (F : CNF V) : AbsorbsCNF F F :=
  fun _ hC ↦ absorbsClause_of_mem hC

/-- If unit propagation already derives contradiction $\bot$ from `F`, then `F` absorbs every
clause (`main.tex:491`). -/
theorem absorbsClause_of_upDerivesBot {F : CNF V} (hbot : UPDerivesBot F) (C : Clause V) :
    AbsorbsClause F C :=
  ⟨fun _ ↦ hbot, fun _ _ ↦ Or.inr (hbot.mono fun _ hD ↦ List.mem_append_left _ hD)⟩

/-- Every tautological clause is absorbed by every formula `F`. -/
theorem absorbsClause_of_isTautology (F : CNF V) {C : Clause V} (htaut : IsTautology C) :
    AbsorbsClause F C := by
  obtain ⟨m, hm, hmneg⟩ := isTautology_iff.mp htaut
  have hmne : m ≠ m.negate := by
    rcases m with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate]
  refine ⟨fun hnil ↦ absurd (hnil ▸ hm) List.not_mem_nil, fun l hl ↦ ?_⟩
  by_cases hlm : l = m
  · subst hlm
    refine Or.inl (upDerivesLit_of_singleton (List.mem_append_right _ ?_))
    refine mem_negOtherUnits_iff.mpr ⟨l.negate, hmneg, hmne.symm, ?_⟩
    simp
  · by_cases hlmneg : l = m.negate
    · subst hlmneg
      refine Or.inl (upDerivesLit_of_singleton (List.mem_append_right _ ?_))
      exact mem_negOtherUnits_iff.mpr ⟨m, hm, hmne, rfl⟩
    · refine Or.inr ?_
      have h1 : UPDerivesLit (F ++ negOtherUnits C l) m.negate :=
        upDerivesLit_of_singleton (List.mem_append_right _
          (mem_negOtherUnits_iff.mpr ⟨m, hm, fun h ↦ hlm h.symm, rfl⟩))
      have h2 : UPDerivesLit (F ++ negOtherUnits C l) m := by
        have hmem := mem_negOtherUnits_iff.mpr ⟨m.negate, hmneg, fun h ↦ hlmneg h.symm, rfl⟩
        simpa using upDerivesLit_of_singleton (F := F ++ negOtherUnits C l)
          (List.mem_append_right _ hmem)
      exact upDerivesBot_of_complementary h2 h1

/-- Every absorbed clause is semantically entailed by `F` (`main.tex:467`). -/
theorem entails_of_absorbsClause {F : CNF V} {C : Clause V} (h : AbsorbsClause F C) :
    CNFEntailsClause F C := by
  rw [cnfEntailsClause_iff]
  intro σ hσ
  by_contra hfalse
  cases C with
  | nil => exact not_satisfiable_of_upDerivesBot (h.1 rfl) ⟨σ, hσ⟩
  | cons l cs =>
    have hEvalFalse : ∀ k ∈ l :: cs, Literal.eval σ k = false := by
      intro k hk
      cases hval : Literal.eval σ k with
      | false => rfl
      | true =>
        exact absurd ((Clause.eval_eq_true_iff σ (l :: cs)).mpr
          ⟨k, hk, (Literal.eval_eq_true_iff σ k).mp hval⟩) hfalse
    have hExt : (F ++ negOtherUnits (l :: cs) l).eval σ = true := by
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨hσ, (CNF.eval_eq_true_iff σ _).mpr fun D hD ↦ ?_⟩
      obtain ⟨k, hk, _, rfl⟩ := mem_negOtherUnits_iff.mp hD
      rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate, hEvalFalse k hk]
      rfl
    rcases h.2 l List.mem_cons_self with hlit | hbot
    · have hltrue := eval_of_upDerivesLit hlit hExt
      have hlfalse := hEvalFalse l List.mem_cons_self
      exact Bool.false_ne_true (hlfalse.symm.trans hltrue)
    · exact not_satisfiable_of_upDerivesBot hbot ⟨σ, hExt⟩

/-- **Lemma `lem:subsumption`** (`main.tex:956-1004`): clause subsumption preserves absorption.
If $F \vdash_{\mathrm{abs}} P$ and $P \subseteq C$ (as literal sets), then
$F \vdash_{\mathrm{abs}} C$. -/
theorem absorbsClause_of_subset {F : CNF V} {P C : Clause V}
    (hP : AbsorbsClause F P) (hPC : P.toFinset ⊆ C.toFinset) : AbsorbsClause F C := by
  have hsub : ∀ k ∈ P, k ∈ C := fun k hk ↦
    List.mem_toFinset.mp (hPC (List.mem_toFinset.mpr hk))
  refine ⟨fun hCnil ↦ hP.1 (List.eq_nil_iff_forall_not_mem.mpr fun k hk ↦
    List.not_mem_nil (hCnil ▸ hsub k hk)), fun l hl ↦ ?_⟩
  -- Case 1: l ∈ P
  by_cases hlP : l ∈ P
  · have hmono : ∀ D ∈ F ++ negOtherUnits P l, D ∈ F ++ negOtherUnits C l := by
      intro D hD
      rcases List.mem_append.mp hD with hF | hU
      · exact List.mem_append_left _ hF
      · obtain ⟨k, hkP, hkl, rfl⟩ := mem_negOtherUnits_iff.mp hU
        exact List.mem_append_right _ (mem_negOtherUnits_iff.mpr ⟨k, hsub k hkP, hkl, rfl⟩)
    rcases hP.2 l hlP with hlit | hbot
    · exact Or.inl (hlit.mono hmono)
    · exact Or.inr (hbot.mono hmono)
  -- Case 2: l ∉ P
  · cases hPeq : P with
    | nil =>
      exact Or.inr ((hP.1 hPeq).mono fun _ hD ↦ List.mem_append_left _ hD)
    | cons l' ps =>
      have hl'P : l' ∈ P := hPeq ▸ List.mem_cons_self
      have hl'ne : l' ≠ l := fun hEq ↦ hlP (hEq ▸ hl'P)
      have hmono : ∀ D ∈ F ++ negOtherUnits P l', D ∈ F ++ negOtherUnits C l := by
        intro D hD
        rcases List.mem_append.mp hD with hF | hU
        · exact List.mem_append_left _ hF
        · obtain ⟨k, hkP, _, rfl⟩ := mem_negOtherUnits_iff.mp hU
          have hkl : k ≠ l := fun hEq ↦ hlP (hEq ▸ hkP)
          exact List.mem_append_right _ (mem_negOtherUnits_iff.mpr ⟨k, hsub k hkP, hkl, rfl⟩)
      rcases hP.2 l' hl'P with hlit | hbot
      · refine Or.inr ?_
        have hl'der : UPDerivesLit (F ++ negOtherUnits C l) l' := hlit.mono hmono
        have hnegder : UPDerivesLit (F ++ negOtherUnits C l) l'.negate :=
          upDerivesLit_of_singleton (List.mem_append_right _
            (mem_negOtherUnits_iff.mpr ⟨l', hsub l' hl'P, hl'ne, rfl⟩))
        exact upDerivesBot_of_complementary hl'der hnegder
      · exact Or.inr (hbot.mono hmono)

/-- If `F` absorbs `G` and every clause of `H` is subsumed by some clause of `G`, then `F`
absorbs `H`. -/
theorem absorbsCNF_of_subsumes {F G H : CNF V} (hFG : AbsorbsCNF F G)
    (hsub : ∀ C ∈ H, ∃ P ∈ G, P.toFinset ⊆ C.toFinset) : AbsorbsCNF F H := by
  intro C hC
  obtain ⟨P, hPG, hPC⟩ := hsub C hC
  exact absorbsClause_of_subset (hFG P hPG) hPC

/-- Entailment does not imply absorption (`main.tex:467`): for $F = \{(x \vee y), (x \vee \neg y)\}$
and $C = (x)$, $F \models C$ yet $F$ does not absorb $C$. -/
theorem exists_entails_and_not_absorbsClause :
    ∃ (F : CNF (Fin 2)) (C : Clause (Fin 2)),
      CNFEntailsClause F C ∧ ¬ AbsorbsClause F C := by
  let F : CNF (Fin 2) := [[(0, true), (1, true)], [(0, true), (1, false)]]
  let C : Clause (Fin 2) := [(0, true)]
  refine ⟨F, C, ?_, ?_⟩
  · rw [cnfEntailsClause_iff]
    intro σ hF
    simp only [F, C, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hF ⊢
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp_all
  · intro habs
    have hcard : ∀ D ∈ F ++ negOtherUnits C (0, true), 2 ≤ D.toFinset.card := by
      intro D hD
      simp only [F, C, negOtherUnits, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> decide
    rcases habs.2 (0, true) List.mem_cons_self with hlit | hbot
    · exact not_upDerivesLit_of_two_le_card hcard (0, true) hlit
    · exact not_upDerivesBot_of_two_le_card hcard hbot

/-- Absorption does not imply clause membership (`main.tex:467`): for $F = \{(\neg x \vee y), (x)\}$
and $C = (y)$, $F$ absorbs $C$ while $C \notin F$. -/
theorem exists_absorbsClause_and_not_mem :
    ∃ (F : CNF (Fin 2)) (C : Clause (Fin 2)),
      AbsorbsClause F C ∧ C ∉ F := by
  let F : CNF (Fin 2) := [[(0, false), (1, true)], [(0, true)]]
  let C : Clause (Fin 2) := [(1, true)]
  refine ⟨F, C, ?_, by decide⟩
  refine ⟨fun h ↦ by simp [C] at h, fun l hl ↦ ?_⟩
  have hEq : l = (1, true) := List.mem_singleton.mp hl
  subst hEq
  left
  have hx : UPDerivesLit (F ++ negOtherUnits C (1, true)) (0, true) :=
    upDerivesLit_of_singleton (List.mem_append_left _ (by simp [F]))
  refine UPDerivesLit.step (C := [(0, false), (1, true)])
    (List.mem_append_left _ (by simp [F])) (by simp) fun k hk hne ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact hx
  · exact absurd rfl hne

end Absorption

/-! ### Formal refutation of Lemma `lem:dp-completeness`, Theorem `thm:absorption-main`, and
Appendix C Remark (`main.tex:932-946`, `1015-1022`) -/

section Refutations

/-- Counterexample formula $A = \{(x \vee y \vee z), (x \vee y \vee \neg z), (x \vee \neg y)\}$
over `Fin 4` (`0 = x`, `1 = y`, `2 = z`, `3 = w`). -/
def ceA : CNF (Fin 4) :=
  [[(0, true), (1, true), (2, true)],
   [(0, true), (1, true), (2, false)],
   [(0, true), (1, false)]]

/-- Counterexample formula $B = \{(\neg x \vee y \vee w), (\neg x \vee y \vee \neg w),
(\neg x \vee \neg y)\}$ over `Fin 4`. -/
def ceB : CNF (Fin 4) :=
  [[(0, false), (1, true), (3, true)],
   [(0, false), (1, true), (3, false)],
   [(0, false), (1, false)]]

/-- The shared unit clause $C = (x)$ entailed by `ceA` over `sharedVars ceA ceB = {0, 1}`. -/
def ceClause : Clause (Fin 4) :=
  [(0, true)]

/-- The CNF interpolant $I = \{(x)\}$ of `(ceA, ceB)`. -/
def ceI : CNF (Fin 4) :=
  [ceClause]

/-- The partial-proof CNF $F = A \cup B \cup I_s$, extending $A \wedge B$ and explicitly
containing the DP strongest interpolant $I_s = \{(x \vee \neg y), (x \vee y)\}$. -/
def ceF : CNF (Fin 4) :=
  ceA ++ ceB ++ dpStrongestInterpolant ceA ceB

private theorem ceA_B_unsat : ¬ (ceA ++ ceB).Satisfiable := by
  rintro ⟨σ, hσ⟩
  simp only [ceA, ceB, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;> simp_all

private theorem ceA_localVars_eq : localVars ceA ceB = {2} := by
  decide

private theorem ceB_localVars_eq : localVars ceB ceA = {3} := by
  decide

private theorem ce_sharedVars_eq : sharedVars ceA ceB = {0, 1} := by
  decide

private theorem ce_dpStrongestInterpolant_eq :
    dpStrongestInterpolant ceA ceB = [[(0, true), (1, false)], [(0, true), (1, true)]] := by
  decide

private theorem dpElimVars_ceA_of_toFinset {vs : List (Fin 4)}
    (hvs : vs.toFinset = localVars ceA ceB) :
    dpElimVars ceA vs = [[(0, true), (1, false)], [(0, true), (1, true)]] := by
  have h2 : ∀ v ∈ vs, v = 2 := by
    intro v hv
    have hmem : v ∈ ({2} : Finset (Fin 4)) := by
      rw [← ceA_localVars_eq, ← hvs]
      exact List.mem_toFinset.mpr hv
    exact Finset.mem_singleton.mp hmem
  have hne : vs ≠ [] := by
    intro hnil
    have hmem : (2 : Fin 4) ∈ localVars ceA ceB := by rw [ceA_localVars_eq]; simp
    rw [← hvs, hnil] at hmem
    simp at hmem
  let I0 : CNF (Fin 4) := [[(0, true), (1, false)], [(0, true), (1, true)]]
  have hstep1 : dpElimVar ceA 2 = I0 := by decide
  have hfix : dpElimVar I0 2 = I0 := by decide
  cases vs with
  | nil => exact absurd rfl hne
  | cons v rest =>
    have hv : v = 2 := h2 v List.mem_cons_self
    subst hv
    have hrest : ∀ u ∈ rest, u = 2 := fun u hu ↦ h2 u (List.mem_cons_of_mem _ hu)
    change List.foldl dpElimVar (dpElimVar ceA 2) rest = I0
    rw [hstep1]
    clear hvs h2 hne
    induction rest with
    | nil => rfl
    | cons u us ih =>
      have hu : u = 2 := hrest u List.mem_cons_self
      subst hu
      rw [List.foldl_cons, hfix]
      exact ih fun w hw ↦ hrest w (List.mem_cons_of_mem _ hw)

private theorem ceA_entails_ceClause : CNFEntailsClause ceA ceClause := by
  rw [cnfEntailsClause_iff]
  intro σ hσ
  simp only [ceA, ceClause, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ ⊢
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all

private theorem ceI_isCNFInterpolant : IsCNFInterpolant ceA ceB ceI := by
  rw [isCNFInterpolant_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [cnfEntails_iff]
    intro σ hσ
    simpa [ceI] using cnfEntailsClause_iff.mp ceA_entails_ceClause σ hσ
  · rintro ⟨σ, hσ⟩
    simp only [ceI, ceClause, ceB, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
      Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
      Bool.and_eq_true] at hσ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h3 : σ 3 <;> simp_all
  · intro v hv
    have hv0 : v = 0 := by
      simpa [ceI, ceClause, CNF.vars] using hv
    subst hv0
    exact ⟨by decide, by decide⟩

private theorem ceF_not_absorbs_ceClause : ¬ AbsorbsClause ceF ceClause := by
  intro habs
  have hcard : ∀ D ∈ ceF ++ negOtherUnits ceClause (0, true), 2 ≤ D.toFinset.card := by
    intro D hD
    have hF : ceF ++ negOtherUnits ceClause (0, true) =
        [[(0, true), (1, true), (2, true)],
         [(0, true), (1, true), (2, false)],
         [(0, true), (1, false)],
         [(0, false), (1, true), (3, true)],
         [(0, false), (1, true), (3, false)],
         [(0, false), (1, false)],
         [(0, true), (1, false)],
         [(0, true), (1, true)]] := by decide
    rw [hF] at hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases habs.2 (0, true) List.mem_cons_self with hlit | hbot
  · exact not_upDerivesLit_of_two_le_card hcard (0, true) hlit
  · exact not_upDerivesBot_of_two_le_card hcard hbot

/-- **Standing-hypothesis non-vacuity witness**: the counterexample `(ceA, ceB, ceF)` inhabits
all standing hypotheses of Appendix C (`main.tex:902-936`) on genuine non-degenerate CNF formulas
with individually satisfiable `ceA` and `ceB`, nonempty shared and local variable sets,
duplicate-free non-empty non-tautological clauses, and `ceF` extending `ceA ++ ceB`. -/
theorem standing_hypotheses_nonvacuity :
    ¬ (ceA ++ ceB).Satisfiable ∧
    ceA.Satisfiable ∧
    ceB.Satisfiable ∧
    (sharedVars ceA ceB).Nonempty ∧
    (localVars ceA ceB).Nonempty ∧
    (localVars ceB ceA).Nonempty ∧
    (∀ C ∈ ceA, C ≠ [] ∧ C.Nodup ∧ ¬ IsTautology C) ∧
    (∀ C ∈ ceB, C ≠ [] ∧ C.Nodup ∧ ¬ IsTautology C) ∧
    (∀ C ∈ ceA ++ ceB, C ∈ ceF) ∧
    AbsorbsCNF ceF (dpStrongestInterpolant ceA ceB) := by
  refine ⟨ceA_B_unsat, ⟨fun _ ↦ true, by decide⟩, ⟨fun _ ↦ false, by decide⟩,
    ⟨0, by rw [ce_sharedVars_eq]; simp⟩, ⟨2, by rw [ceA_localVars_eq]; simp⟩,
    ⟨3, by rw [ceB_localVars_eq]; simp⟩, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [ceA, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hneg (by decide)
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hneg (by decide)
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact absurd hneg (by decide)
  · intro C hC
    simp only [ceB, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hneg (by decide)
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact absurd hneg (by decide)
    · refine ⟨by decide, by decide, fun ht ↦ ?_⟩
      obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact absurd hneg (by decide)
  · intro C hC
    exact List.mem_append_left _ hC
  · intro C hC
    exact absorbsClause_of_mem (List.mem_append_right _ hC)

/-- **Constructive counterexample refuting Lemma `lem:dp-completeness` (`main.tex:942-946`) and
Remark (`main.tex:1015-1022`)**: for every elimination order `vs` of $L_A = \{2\}$, the DP-style
strongest interpolant $I_s = \mathrm{DP}_{vs}(\mathrm{ceA})$ (both raw and after BVE tautology
and subsumption post-processing `countingNormalize`) fails to contain any clause subsuming the
non-tautological shared-variable implicate $C = (x)$ of `ceA`. -/
theorem counterexample_dp_completeness :
    ¬ (ceA ++ ceB).Satisfiable ∧
    ceA.Satisfiable ∧
    ceB.Satisfiable ∧
    (∀ l ∈ ceClause, l.1 ∈ sharedVars ceA ceB) ∧
    ¬ IsTautology ceClause ∧
    CNFEntailsClause ceA ceClause ∧
    ∀ vs : List (Fin 4), vs.toFinset = localVars ceA ceB →
      IsCNFInterpolant ceA ceB (dpElimVars ceA vs) ∧
      (¬ ∃ P ∈ dpElimVars ceA vs, P.toFinset ⊆ ceClause.toFinset) ∧
      (¬ ∃ P ∈ CNF.Sparsification.countingNormalize (dpElimVars ceA vs),
        P.toFinset ⊆ ceClause.toFinset) := by
  refine ⟨ceA_B_unsat, ⟨fun _ ↦ true, by decide⟩, ⟨fun _ ↦ false, by decide⟩,
    by decide, fun ht ↦ ?_, ceA_entails_ceClause, ?_⟩
  · obtain ⟨l, hl, hneg⟩ := isTautology_iff.mp ht
    simp only [ceClause, List.mem_singleton] at hl hneg
    subst hl
    exact absurd hneg (by decide)
  · intro vs hvs
    refine ⟨isCNFInterpolant_dpElimVars ceA_B_unsat hvs, ?_, ?_⟩
    · rw [dpElimVars_ceA_of_toFinset hvs]
      rintro ⟨P, hP, hsub⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> exact absurd hsub (by decide)
    · rw [dpElimVars_ceA_of_toFinset hvs]
      have hnorm : ∀ P ∈ CNF.Sparsification.countingNormalize
          ([[(0, true), (1, false)], [(0, true), (1, true)]] : CNF (Fin 4)),
          ¬ P.toFinset ⊆ ceClause.toFinset := by
        intro P hP
        have hsublist :
            P ∈ ([[(0, true), (1, false)], [(0, true), (1, true)]] : CNF (Fin 4)) := by
          let I0 : CNF (Fin 4) := [[(0, true), (1, false)], [(0, true), (1, true)]]
          have h1 := CNF.Sparsification.reduce_sublist (V := Fin 4)
            (CNF.Sparsification.dedupClauses ((CNF.Sparsification.removeTautologies I0).map
              CNF.Sparsification.dedup))
          have h2 := CNF.Sparsification.dedupClauses_sublist (V := Fin 4)
            ((CNF.Sparsification.removeTautologies I0).map CNF.Sparsification.dedup)
          have h3 := CNF.Sparsification.removeTautologies_sublist (V := Fin 4) I0
          have hP' := (h1.trans h2).subset hP
          obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hP'
          have hD' := h3.subset hD
          simp only [I0, List.mem_cons, List.not_mem_nil, or_false] at hD'
          rcases hD' with rfl | rfl <;> decide
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsublist
        rcases hsublist with rfl | rfl <;> decide
      rintro ⟨P, hP, hsub⟩
      exact hnorm P hP hsub

/-- **Direct disproof of Lemma `lem:dp-completeness` (`main.tex:942-946`)**: the universal
statement of prime-implicate completeness for DP variable elimination over $L_A$ is false. -/
theorem not_dp_completeness :
    ¬ ∀ (A B : CNF (Fin 4)), ¬ (A ++ B).Satisfiable →
      ∀ (C : Clause (Fin 4)), (∀ l ∈ C, l.1 ∈ sharedVars A B) → CNFEntailsClause A C →
        ∃ P ∈ dpStrongestInterpolant A B, P.toFinset ⊆ C.toFinset := by
  intro hall
  obtain ⟨hunsat, _, _, hvars, _, hent, hdp⟩ := counterexample_dp_completeness
  exact (hdp (localVarList ceA ceB) (toFinset_localVarList ceA ceB)).2.1
    (hall ceA ceB hunsat ceClause hvars hent)

/-- **Constructive counterexample refuting Theorem `thm:absorption-main` (`main.tex:932-936`)**:
`ceF = ceA ++ ceB ++ I_s` absorbs the DP-style strongest interpolant $I_s$ (for every elimination
order of $L_A$, both raw and BVE-normalized), `ceI = {(x)}` is a CNF interpolant of `(ceA, ceB)`
semantically equivalent to $I_s$, yet `ceF` does not absorb `ceI` (and `CslibFrontier`'s
operational `CNF.unitPropagate` derives neither `[]` nor `(0, true)` on `ceF`). -/
theorem counterexample_absorption_main :
    ¬ (ceA ++ ceB).Satisfiable ∧
    ceA.Satisfiable ∧
    ceB.Satisfiable ∧
    (∀ C ∈ ceA ++ ceB, C ∈ ceF) ∧
    IsCNFInterpolant ceA ceB ceI ∧
    (∀ σ, ceI.eval σ = (dpStrongestInterpolant ceA ceB).eval σ) ∧
    (∀ vs : List (Fin 4), vs.toFinset = localVars ceA ceB →
      AbsorbsCNF ceF (dpElimVars ceA vs)) ∧
    ¬ AbsorbsCNF ceF ceI ∧
    [] ∉ ceF.unitPropagate ∧
    (0, true) ∉ ceF.unitTrail := by
  refine ⟨ceA_B_unsat, ⟨fun _ ↦ true, by decide⟩, ⟨fun _ ↦ false, by decide⟩,
    fun _ hC ↦ List.mem_append_left _ hC, ceI_isCNFInterpolant, ?_, ?_, ?_, by decide, by decide⟩
  · intro σ
    rw [ce_dpStrongestInterpolant_eq]
    simp only [ceI, ceClause, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> rfl
  · intro vs hvs C hC
    rw [dpElimVars_ceA_of_toFinset hvs] at hC
    have hmem : C ∈ dpStrongestInterpolant ceA ceB := by
      rwa [ce_dpStrongestInterpolant_eq]
    exact absorbsClause_of_mem (List.mem_append_right _ hmem)
  · intro habs
    exact ceF_not_absorbs_ceClause (habs ceClause List.mem_cons_self)

/-- **Direct disproof of Theorem `thm:absorption-main` (`main.tex:932-936`)**: absorbing the
DP-style strongest interpolant $I_s$ does not imply absorbing every CNF interpolant `I` of
`(A, B)`. -/
theorem not_absorption_main :
    ¬ ∀ (A B F : CNF (Fin 4)), ¬ (A ++ B).Satisfiable →
      AbsorbsCNF F (dpStrongestInterpolant A B) →
      ∀ (I : CNF (Fin 4)), IsCNFInterpolant A B I → AbsorbsCNF F I := by
  intro hall
  obtain ⟨hunsat, _, _, _, hI, _, habsIs, hnotI, _, _⟩ := counterexample_absorption_main
  exact hnotI (hall ceA ceB ceF hunsat
    (habsIs (localVarList ceA ceB) (toFinset_localVarList ceA ceB)) ceI hI)

end Refutations

/-! ### Sharp mathematical repair: prime-implicate / resolution closure over $V_s$ -/

section PrimeImplicateRepair

variable [DecidableEq V]

/-- **Resolution completeness for implicates**: if `φ ⊨ C` for a non-tautological clause `C`,
then propositional resolution (`Cslib.Logic.PL.CNF.Derives`) derives a clause `P` subsuming `C`.
-/
theorem exists_derives_subset_of_entails {φ : CNF V} {C : Clause V}
    (hntaut : ¬ IsTautology C) (hent : CNFEntailsClause φ C) :
    ∃ P : Clause V, φ.Derives P ∧ P.toFinset ⊆ C.toFinset := by
  induction C generalizing φ with
  | nil =>
    have hunsat : ¬ φ.Satisfiable := by
      rintro ⟨σ, hσ⟩
      exact Bool.false_ne_true (cnfEntailsClause_iff.mp hent σ hσ)
    exact ⟨[], CNF.derives_nil_of_not_satisfiable hunsat, Finset.Subset.rfl⟩
  | cons l cs ih =>
    have hntaut' : ¬ IsTautology cs := fun ht ↦ by
      obtain ⟨k, hk, hkn⟩ := isTautology_iff.mp ht
      exact hntaut (isTautology_iff.mpr ⟨k, List.mem_cons_of_mem l hk, List.mem_cons_of_mem l hkn⟩)
    by_cases hl : l ∈ cs
    · have hent' : CNFEntailsClause φ cs := by
        rw [cnfEntailsClause_iff]
        intro σ hσ
        have h := cnfEntailsClause_iff.mp hent σ hσ
        rw [Clause.eval_cons, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact (Clause.eval_eq_true_iff σ cs).mpr ⟨l, hl, (Literal.eval_eq_true_iff σ l).mp h1⟩
        · exact h2
      obtain ⟨P, hder, hsub⟩ := ih hntaut' hent'
      exact ⟨P, hder, hsub.trans (by
        intro k hk
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem l (List.mem_toFinset.mp hk)))⟩
    · have hnegNotMem : l.negate ∉ cs := fun hmem ↦
        hntaut (isTautology_iff.mpr ⟨l, List.mem_cons_self, List.mem_cons_of_mem l hmem⟩)
      have hentRes : CNFEntailsClause (φ.restrict l.1 (!l.2)) cs := by
        rw [cnfEntailsClause_iff]
        intro σ hσ
        have hφ : φ.eval (Function.update σ l.1 (!l.2)) = true := by
          simpa [CNF.eval_restrict] using hσ
        have hC := cnfEntailsClause_iff.mp hent _ hφ
        rw [Clause.eval_cons, Bool.or_eq_true] at hC
        rcases hC with hltrue | hcs
        · have heq : Function.update σ l.1 (!l.2) l.1 = l.2 :=
            (Literal.eval_eq_true_iff _ l).mp hltrue
          rw [Function.update_self] at heq
          cases hb : l.2 <;> simp [hb] at heq
        · obtain ⟨k, hk, hσk⟩ := (Clause.eval_eq_true_iff _ cs).mp hcs
          have hkne : k.1 ≠ l.1 := by
            intro hEq
            rcases k with ⟨vk, bk⟩
            rcases l with ⟨vl, bl⟩
            dsimp at hEq
            subst hEq
            cases bk <;> cases bl
            · exact hl hk
            · exact hnegNotMem hk
            · exact hnegNotMem hk
            · exact hl hk
          rw [Function.update_of_ne hkne] at hσk
          exact (Clause.eval_eq_true_iff σ cs).mpr ⟨k, hk, hσk⟩
      obtain ⟨P', hder', hsub'⟩ := ih hntaut' hentRes
      obtain ⟨P, hder, hPsub, -⟩ := CNF.Derives.exists_of_restrict hder'
      refine ⟨P, hder, fun k hk ↦ ?_⟩
      rcases hPsub k (List.mem_toFinset.mp hk) with hkP' | hkEq
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem l
          (List.mem_toFinset.mp (hsub' (List.mem_toFinset.mpr hkP'))))
      · have hkl : k = l := by
          rcases l with ⟨vl, bl⟩
          simpa using hkEq
        subst hkl
        exact List.mem_toFinset.mpr List.mem_cons_self

/-- All literals over the occurring variables of `φ`. -/
def literalPool (φ : CNF V) : Finset (Literal V) :=
  φ.vars.toFinset ×ˢ ({false, true} : Finset Bool)

/-- Every clause derivable by resolution from `φ` has literal set contained in `literalPool φ`. -/
theorem derives_toFinset_subset_literalPool {φ : CNF V} {P : Clause V} (h : φ.Derives P) :
    P.toFinset ⊆ literalPool φ := by
  intro l hl
  obtain ⟨ls, hproof, hP⟩ := CNF.Derives.exists_isProof h
  have hv : l.1 ∈ φ.vars := hproof.fst_mem_vars hP (List.mem_toFinset.mp hl)
  refine Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv, ?_⟩
  cases l.2 <;> simp

/-- Canonical finite CNF consisting of all clauses over `φ.vars` derivable from `φ` by
propositional resolution (containing all prime implicates of `φ`). -/
noncomputable def primeImplicatesCNF (φ : CNF V) : CNF V := by
  classical
  exact ((literalPool φ).powerset.filter fun S ↦
    ∃ P : Clause V, φ.Derives P ∧ P.toFinset = S).toList.map Finset.toList

/-- Every clause of `primeImplicatesCNF φ` is semantically entailed by `φ` (in fact has the same
literal set as a resolution-derivable clause). -/
theorem mem_primeImplicatesCNF_iff {φ : CNF V} {C : Clause V} :
    C ∈ primeImplicatesCNF φ ↔
      ∃ S : Finset (Literal V), S ⊆ literalPool φ ∧
        (∃ P : Clause V, φ.Derives P ∧ P.toFinset = S) ∧ S.toList = C := by
  classical
  simp only [primeImplicatesCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hpool, hder⟩, rfl⟩
    exact ⟨S, hpool, hder, rfl⟩
  · rintro ⟨S, hpool, hder, rfl⟩
    exact ⟨S, ⟨hpool, hder⟩, rfl⟩

/-- `primeImplicatesCNF φ` introduces no variables outside `φ.vars`. -/
theorem vars_primeImplicatesCNF_subset (φ : CNF V) :
    ∀ v ∈ (primeImplicatesCNF φ).vars, v ∈ φ.vars := by
  intro v hv
  obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨S, hpool, _, rfl⟩ := mem_primeImplicatesCNF_iff.mp hC
  have hmem := hpool (Finset.mem_toList.mp hb)
  exact List.mem_toFinset.mp (Finset.mem_product.mp hmem).1

/-- `primeImplicatesCNF φ` is semantically equivalent to `φ`. -/
theorem eval_primeImplicatesCNF (φ : CNF V) (σ : V → Bool) :
    (primeImplicatesCNF φ).eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h
    rw [CNF.eval_eq_true_iff]
    intro C hC
    have hpool := derives_toFinset_subset_literalPool (CNF.Derives.mem hC)
    have hmem : C.toFinset.toList ∈ primeImplicatesCNF φ :=
      mem_primeImplicatesCNF_iff.mpr ⟨C.toFinset, hpool, ⟨C, CNF.Derives.mem hC, rfl⟩, rfl⟩
    have hsat := h _ hmem
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).mp hsat
    exact (Clause.eval_eq_true_iff σ C).mpr
      ⟨l, List.mem_toFinset.mp (Finset.mem_toList.mp hl), hσl⟩
  · intro hφ C hC
    obtain ⟨S, _, ⟨P, hder, hPeq⟩, rfl⟩ := mem_primeImplicatesCNF_iff.mp hC
    have hPsat := hder.eval_eq_true hφ
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ P).mp hPsat
    exact (Clause.eval_eq_true_iff σ _).mpr
      ⟨l, Finset.mem_toList.mpr (hPeq ▸ List.mem_toFinset.mpr hl), hσl⟩

/-- `primeImplicatesCNF (dpStrongestInterpolant A B)` is a CNF interpolant of `(A, B)`. -/
theorem isCNFInterpolant_primeImplicatesCNF {A B : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    IsCNFInterpolant A B (primeImplicatesCNF (dpStrongestInterpolant A B)) := by
  have hIs := isCNFInterpolant_dpStrongestInterpolant hunsat
  rw [isCNFInterpolant_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [cnfEntails_iff]
    intro σ hA
    rw [eval_primeImplicatesCNF]
    exact cnfEntails_iff.mp hIs.entails σ hA
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, eval_primeImplicatesCNF] at hσ
    exact hIs.unsat_right ⟨σ, by rw [CNF.eval_append]; exact hσ⟩
  · intro v hv
    exact hIs.vars_subset v (vars_primeImplicatesCNF_subset _ v hv)

/-- **Repaired Lemma `lem:dp-completeness` (prime-implicate completeness of resolution closure over
$V_s$)**: for every non-tautological clause `C` over $V_s$ with $A \models C$, there exists a
clause `P ∈ primeImplicatesCNF (dpStrongestInterpolant A B)` with `P.toFinset ⊆ C.toFinset`. -/
theorem primeImplicates_complete {A B : CNF V} {C : Clause V}
    (hvars : ∀ l ∈ C, l.1 ∈ sharedVars A B) (hntaut : ¬ IsTautology C)
    (hent : CNFEntailsClause A C) :
    ∃ P ∈ primeImplicatesCNF (dpStrongestInterpolant A B), P.toFinset ⊆ C.toFinset := by
  have hIsEnt : CNFEntailsClause (dpStrongestInterpolant A B) C := by
    rw [cnfEntailsClause_iff]
    intro σ hIs
    obtain ⟨τ, hagree, hA⟩ :=
      strongestInterpolantSem_iff.mp ((eval_dpStrongestInterpolant_iff A B σ).mp hIs)
    have hCτ := cnfEntailsClause_iff.mp hent τ hA
    have hcongr : C.eval σ = C.eval τ := by
      refine Clause.eval_congr fun v hv ↦ ?_
      obtain ⟨b, hb⟩ := mem_clauseVars_iff.mp hv
      have hvB : v ∈ B.vars := (mem_sharedVars_iff.mp (hvars (v, b) hb)).2
      exact (hagree v fun h ↦ h.2 hvB).symm
    rwa [hcongr]
  obtain ⟨P, hder, hsub⟩ := exists_derives_subset_of_entails hntaut hIsEnt
  have hpool := derives_toFinset_subset_literalPool hder
  refine ⟨P.toFinset.toList,
    mem_primeImplicatesCNF_iff.mpr ⟨P.toFinset, hpool, ⟨P, hder, rfl⟩, rfl⟩, ?_⟩
  intro l hl
  exact hsub (Finset.mem_toList.mp (List.mem_toFinset.mp hl))

/-- **Repaired Theorem `thm:absorption-main`**: if `F` absorbs the prime-implicate / resolution
closure `primeImplicatesCNF (dpStrongestInterpolant A B)`, then `F` absorbs every CNF interpolant
`I` of `(A, B)`. -/
theorem absorbsCNF_of_absorbs_primeImplicates {A B F : CNF V}
    (hF : AbsorbsCNF F (primeImplicatesCNF (dpStrongestInterpolant A B)))
    {I : CNF V} (hI : IsCNFInterpolant A B I) : AbsorbsCNF F I := by
  intro C hC
  by_cases htaut : IsTautology C
  · exact absorbsClause_of_isTautology F htaut
  · have hvars : ∀ l ∈ C, l.1 ∈ sharedVars A B := fun l hl ↦
      mem_sharedVars_iff.mpr (hI.vars_subset l.1 (CNF.mem_vars.mpr ⟨C, hC, l.2, hl⟩))
    have hent : CNFEntailsClause A C := cnfEntailsClause_iff.mpr fun σ hA ↦
      (CNF.eval_eq_true_iff σ I).mp (cnfEntails_iff.mp hI.entails σ hA) C hC
    obtain ⟨P, hP, hsub⟩ := primeImplicates_complete hvars htaut hent
    exact absorbsClause_of_subset (hF P hP) hsub

/-- **Exact characterization (iff) for prime-implicate absorption**: when `A ∧ B` is
unsatisfiable, `F` absorbs `primeImplicatesCNF (dpStrongestInterpolant A B)` if and only if `F`
absorbs every CNF interpolant `I` of `(A, B)`. -/
theorem absorbsCNF_primeImplicates_iff {A B F : CNF V} (hunsat : ¬ (A ++ B).Satisfiable) :
    AbsorbsCNF F (primeImplicatesCNF (dpStrongestInterpolant A B)) ↔
      ∀ I : CNF V, IsCNFInterpolant A B I → AbsorbsCNF F I :=
  ⟨fun hF _ hI ↦ absorbsCNF_of_absorbs_primeImplicates hF hI,
   fun hall ↦ hall _ (isCNFInterpolant_primeImplicatesCNF hunsat)⟩

end PrimeImplicateRepair

end Papers.arxiv_2605_15506
