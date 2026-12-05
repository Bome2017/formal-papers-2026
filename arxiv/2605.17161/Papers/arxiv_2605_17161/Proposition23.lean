module

/- Source paper attribution (adapted work):
Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Apostolos Tzimoulis,
"Modular constructive Lyndon interpolation for nondistributive logics",
arXiv:2605.17161v1 (https://arxiv.org/abs/2605.17161).
Copyright © 2026 Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano,
Apostolos Tzimoulis.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided as-is without warranty (CC BY 4.0 §5).
Adapted into Lean 4 formalization and documentation via AI-assisted authoring;
no endorsement by the authors is implied. -/

public import PaperLib.Logic.ProofTheory.DisplayCalculus.AnalyticInductive
public import Papers.arxiv_2605_17161.AxiomaticExtensions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Proposition 2.3: Correspondence Between Analytic Inductive Inequalities and Structural Rules

Formalization of Proposition 2.3 (`\label{prop:type5}`, `main.tex`)
of De Domenico–Greco–Palmigiano–Tzimoulis:

1. **Forward direction** (`proposition_2_3_analyticInductive_to_rules_iff`,
   `proposition_2_3_analyticInductive_to_rules`): every analytic inductive LE-inequality transforms
   into a finite list of analytic structural rules with primitive conclusions.
2. **Sharp repaired converse** (`IsAckermannSolvableRule`, `proposition_2_3_converse_prim`,
   `proposition_2_3_converse_fullyResiduated`, `proposition_2_3_converse_star`): every
   Ackermann-solvable analytic structural rule is equivalent to an analytic inductive inequality.
3. **Counterexample to the literal unrestricted converse** (`cexProp23Sig`, `ruleGroundPrem`,
   `counterexample_proposition_2_3_converse_ground_premise`): a ground-premise rule `(c ⊢ d)` fails
   Birkhoff's H-preservation.
4. **Non-vacuity witness** (`witness_proposition_2_3`): instantiates both directions on `modalSig`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_17161

open DisplayCalculus Order.CanonicalExtension

/-! ### Part 1: Forward Direction of Proposition 2.3 -/

/-- Forward direction of Proposition 2.3 (`prop:type5`, `iff` form). -/
theorem proposition_2_3_analyticInductive_to_rules_iff {sig : LESig.{u}} {α : Type w}
    (ineq : AnalyticInductiveIneq sig α) (C : CompleteLEAlgebra.{u, v} sig) :
    ValidFormula C.toLEAlgebra ineq.lhs ineq.rhs ↔
      ∀ r ∈ analyticInductiveToRules ineq, ValidRule C r :=
  analyticInductive_to_rules_iff ineq C

/-- Forward direction of Proposition 2.3 (`prop:type5`, existential form). -/
theorem proposition_2_3_analyticInductive_to_rules {sig : LESig.{u}} {α : Type w}
    {φ ψ : Formula sig α} (h : IsAnalyticInductive φ ψ) :
    ∃ rules : List (AnalyticStructuralRule sig), (∀ r ∈ rules, r.AllPrimConcl) ∧
      ∀ (C : CompleteLEAlgebra.{u, v} sig),
        ValidFormula C.toLEAlgebra φ ψ ↔ ∀ r ∈ rules, ValidRule C r :=
  analyticInductive_to_rules h

/-! ### Part 2: Ackermann-Solvable Analytic Structural Rules -/

/-- An analytic structural rule `r` is *Ackermann-solvable* if there exist `headSide` and `headId`
selecting a displayed head `.mvar (headSide i) (headId i)` in each premise `i` such that no
selected head `(headSide i, headId i)` occurs in the opposite side of any premise `j`. -/
def IsAckermannSolvableRule {sig : LESig.{u}} (r : AnalyticStructuralRule sig) : Prop :=
  ∃ (headSide : Fin r.numPrem → SortTag) (headId : Fin r.numPrem → ℕ),
    (∀ i : Fin r.numPrem, match headSide i with
      | .fSort => (r.premises i).1 = .mvar .fSort (headId i)
      | .gSort => (r.premises i).2 = .mvar .gSort (headId i)) ∧
    (∀ i j : Fin r.numPrem, match headSide j with
      | .fSort => (r.premises j).2.occCount (headSide i) (headId i) = 0
      | .gSort => (r.premises j).1.occCount (headSide i) (headId i) = 0)

/-- Characterization of `IsAckermannSolvableRule`. -/
@[simp] theorem isAckermannSolvableRule_iff {sig : LESig.{u}} (r : AnalyticStructuralRule sig) :
    IsAckermannSolvableRule r ↔
      ∃ (headSide : Fin r.numPrem → SortTag) (headId : Fin r.numPrem → ℕ),
        (∀ i : Fin r.numPrem, match headSide i with
          | .fSort => (r.premises i).1 = .mvar .fSort (headId i)
          | .gSort => (r.premises i).2 = .mvar .gSort (headId i)) ∧
        (∀ i j : Fin r.numPrem, match headSide j with
          | .fSort => (r.premises j).2.occCount (headSide i) (headId i) = 0
          | .gSort => (r.premises j).1.occCount (headSide i) (headId i) = 0) := by
  rfl

/-- Every $0$-premise analytic structural rule is Ackermann-solvable. -/
theorem isAckermannSolvableRule_of_numPrem_zero {sig : LESig.{u}}
    {r : AnalyticStructuralRule sig} (h0 : r.numPrem = 0) : IsAckermannSolvableRule r :=
  ⟨fun i => Fin.elim0 (h0 ▸ i), fun i => Fin.elim0 (h0 ▸ i),
    fun i => Fin.elim0 (h0 ▸ i), fun i => Fin.elim0 (h0 ▸ i)⟩

/-- Every left-special or right-special analytic structural rule is Ackermann-solvable. -/
theorem isAckermannSolvableRule_of_isSpecialRule {sig : LESig.{u}}
    {r : AnalyticStructuralRule sig} (h : IsSpecialRule r) : IsAckermannSolvableRule r := by
  rw [isSpecialRule_iff, isLeftSpecialRule_iff, isRightSpecialRule_iff] at h
  rcases h with ⟨id, _, hprem, _, hocc⟩ | ⟨id, _, hprem, _, hocc⟩
  · exact ⟨fun _ => .fSort, fun _ => id, fun i => hprem i, fun _ j => hocc j⟩
  · exact ⟨fun _ => .gSort, fun _ => id, fun i => hprem i, fun _ j => hocc j⟩

/-- Lifting an Ackermann-solvable rule to `sig.star` preserves Ackermann-solvability. -/
theorem isAckermannSolvableRule_ruleToStar {sig : LESig.{u}}
    {r : AnalyticStructuralRule sig} (h : IsAckermannSolvableRule r) :
    IsAckermannSolvableRule (ruleToStar r) := by
  rcases h with ⟨headSide, headId, hhead, hbody⟩
  refine ⟨headSide, headId, fun (i : Fin r.numPrem) => ?_, fun (i j : Fin r.numPrem) => ?_⟩
  · have hi := hhead i; rw [ruleToStar_premises r i, msequentToStar_mk]
    cases hs : headSide i <;> rw [hs] at hi <;> simp only [hi, mstructToStar_mvar]
  · have hij := hbody i j; rw [ruleToStar_premises r j, msequentToStar_mk]
    cases hs : headSide j <;> rw [hs] at hij <;> simp only [mstructToStar_occCount] <;> exact hij

/-! ### Part 3: Sharp Repaired Converse via Simultaneous Ackermann Substitution -/

section ConverseDirection

private theorem toFormula_op_prim' {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (StructOp.prim o).arity) → MStruct sig (s.act ((StructOp.prim o).ot i)))
    (h : (MStruct.op (.prim o) args).AllPrim) (ρ : (t : SortTag) → ℕ → Formula sig α) :
    (MStruct.op (.prim o) args).toFormula h ρ =
      .app o (fun i => (args i).toFormula (((MStruct.allPrim_op (.prim o) args).mp h).2 i) ρ) :=
  MStruct.toFormula_op_prim o args h ρ

private theorem interpStructOp_prim' {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    {s : SortTag} (o : sig.Op s) (v : Fin (StructOp.prim o).arity → C.Carrier) :
    C.interpStructOp (.prim o) v = C.interp o v := C.interpStructOp_prim o v

private theorem evalMStruct_mvar' {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) (s : SortTag) (id : ℕ) :
    evalMStruct C ρ (.mvar s id) = ρ s id := evalMStruct_mvar C ρ s id

private def bigBound {sig : LESig.{u}} {α : Type w} :
    SortTag → List (Formula sig α) → Formula sig α
  | .fSort, [] => .top | .fSort, φ :: rest => .and φ (bigBound .fSort rest)
  | .gSort, [] => .bot | .gSort, φ :: rest => .or φ (bigBound .gSort rest)

private theorem orientedLe_evalFormula_bigBound_iff {sig : LESig.{u}} {α : Type w}
    (A : LEAlgebra.{u, v} sig) (val : α → A.Carrier)
    (s : SortTag) (x : A.Carrier) (fs : List (Formula sig α)) :
    orientedLe s x (evalFormula A val (bigBound s fs)) ↔
      ∀ φ ∈ fs, orientedLe s x (evalFormula A val φ) := by
  cases s <;> induction fs with
  | nil => simp [bigBound]
  | cons φ rest ih =>
    simp only [orientedLe_fSort, orientedLe_gSort] at ih ⊢; rw [bigBound]
    first | rw [evalFormula_and, le_inf_iff] | rw [evalFormula_or, sup_le_iff]
    rw [List.forall_mem_cons]; exact and_congr_right fun _ => ih

private theorem isNonCritPIA_bigBound {sig : LESig.{u}} {α : Type w}
    (critSort : α → SortTag) (s : SortTag) (fs : List (Formula sig α))
    (hfs : ∀ φ ∈ fs, Formula.IsNonCritPIA critSort s φ) :
    Formula.IsNonCritPIA critSort s (bigBound s fs) := by
  cases s <;> induction fs with
  | nil => first | exact .top | exact .bot
  | cons φ rest ih =>
    first | exact .and (hfs φ (by simp)) (ih fun ψ hψ => hfs ψ (by simp [hψ]))
          | exact .or (hfs φ (by simp)) (ih fun ψ hψ => hfs ψ (by simp [hψ]))

private theorem isNonCritPIA_app_flip {sig : LESig.{u}} {α : Type w}
    (critSort : α → SortTag) {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α)
    (h : ∀ i, Formula.IsNonCritPIA critSort (s.act (sig.ot o i)).flip (args i)) :
    Formula.IsNonCritPIA critSort s.flip (.app o args) := by
  cases s
  · exact Formula.IsNonCritPIA.app (s := .gSort) o args fun i => by
      have hi := h i; rw [SortTag.act_flip, ← SortTag.flip_act] at hi; exact hi
  · exact Formula.IsNonCritPIA.app (s := .fSort) o args fun i => by
      have hi := h i; rw [SortTag.act_flip, ← SortTag.flip_act] at hi; exact hi

private theorem mstruct_toFormula_atomSub_isNonCritPIA {sig : LESig.{u}} {s : SortTag}
    (M : MStruct sig s) (hM : M.AllPrim) :
    Formula.IsNonCritPIA Prod.fst s.flip (M.toFormula hM fun t id => .atom (t, id)) := by
  induction M with
  | mvar s id => rw [MStruct.toFormula_mvar]; exact .atom (SortTag.flip_flip s).symm
  | op so args ih => cases so with
    | prim o =>
      rw [toFormula_op_prim']
      exact isNonCritPIA_app_flip Prod.fst o _ fun i =>
        ih i (((MStruct.allPrim_op (.prim o) args).mp hM).2 i)
    | res o k hn =>
      exact False.elim (StructOp.isPrim_res o k hn ((MStruct.allPrim_op _ args).mp hM).1)

private theorem mstruct_toFormula_isAnalyticSkeleton {sig : LESig.{u}} {α : Type w}
    (critSort : α → SortTag) (rank : α → ℕ) (σ : (t : SortTag) → ℕ → Formula sig α)
    (hσ : ∀ t n, Formula.IsAnalyticPIA critSort rank t (σ t n))
    {s : SortTag} (M : MStruct sig s) (hM : M.AllPrim) :
    Formula.IsAnalyticSkeleton critSort rank s (M.toFormula hM σ) := by
  induction M with
  | mvar s id => rw [MStruct.toFormula_mvar]; exact .pia (hσ s id)
  | op so args ih => cases so with
    | prim o =>
      rw [toFormula_op_prim']
      exact .app o _ fun i => ih i (((MStruct.allPrim_op (.prim o) args).mp hM).2 i)
    | res o k hn =>
      exact False.elim (StructOp.isPrim_res o k hn ((MStruct.allPrim_op _ args).mp hM).1)

private theorem evalFormula_mstruct_toFormula {sig : LESig.{u}} {α : Type w}
    (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.toLEAlgebra.Carrier)
    (σ : (t : SortTag) → ℕ → Formula sig α) {s : SortTag} (M : MStruct sig s) (hM : M.AllPrim) :
    evalFormula C.toLEAlgebra val (M.toFormula hM σ) =
      evalMStruct C (fun t id => evalFormula C.toLEAlgebra val (σ t id)) M := by
  induction M with
  | mvar s id => rw [MStruct.toFormula_mvar, evalMStruct_mvar']
  | op so args ih => cases so with
    | prim o =>
      rw [toFormula_op_prim']
      exact (evalFormula_app C.toLEAlgebra val o _).trans ((congrArg (C.interp o) (funext fun i =>
        ih i (((MStruct.allPrim_op (.prim o) args).mp hM).2 i))).trans
        ((interpStructOp_prim' C o _).symm.trans (evalMStruct_op C _ (.prim o) args).symm))
    | res o k hn =>
      exact False.elim (StructOp.isPrim_res o k hn ((MStruct.allPrim_op _ args).mp hM).1)

private theorem evalMStruct_congr_vars {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : (t : SortTag) → ℕ → C.Carrier) {s : SortTag} (M : MStruct sig s)
    (h : ∀ t id, 0 < M.occCount t id → ρ₁ t id = ρ₂ t id) :
    evalMStruct C ρ₁ M = evalMStruct C ρ₂ M := by
  induction M with
  | mvar s id => rw [evalMStruct_mvar, evalMStruct_mvar]; exact h s id (by simp)
  | op so args ih =>
    rw [evalMStruct_op, evalMStruct_op]
    refine congrArg (C.interpStructOp so) (funext fun i => ih i fun t id hp => h t id ?_)
    rw [MStruct.occCount_op]
    exact lt_of_lt_of_le hp (Finset.single_le_sum (f := fun k => (args k).occCount t id)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem evalMStruct_mono_allPrim {sig : LESig.{u}} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : (t : SortTag) → ℕ → C.Carrier) (hρ : ∀ t id, orientedLe t (ρ₁ t id) (ρ₂ t id))
    {s : SortTag} (M : MStruct sig s) (hM : M.AllPrim) :
    orientedLe s (evalMStruct C ρ₁ M) (evalMStruct C ρ₂ M) := by
  induction M with
  | mvar s id => rw [evalMStruct_mvar, evalMStruct_mvar]; exact hρ s id
  | op so args ih => cases so with
    | prim o =>
      rename_i s'
      rw [evalMStruct_op, evalMStruct_op, interpStructOp_prim', interpStructOp_prim']
      have hcoord : ∀ i : Fin (sig.arity o), orientedLe (s'.act (sig.ot o i))
          (evalMStruct C ρ₁ (args i)) (evalMStruct C ρ₂ (args i)) := fun i =>
        ih i (((MStruct.allPrim_op (.prim o) args).mp hM).2 i)
      have hot := isOrderType_iff.mp (C.interp_isOrderType o)
      cases s' <;> simp only [orientedLe_fSort, orientedLe_gSort] <;>
        refine hot _ _ fun i => ?_ <;> (have hi := hcoord i; cases hε : sig.ot o i <;> simp_all)
    | res o k hn =>
      exact False.elim (StructOp.isPrim_res o k hn ((MStruct.allPrim_op _ args).mp hM).1)

section AckermannEngine

variable {sig : LESig.{u}} (r : AnalyticStructuralRule sig)
  (headSide : Fin r.numPrem → SortTag) (headId : Fin r.numPrem → ℕ)
  (hprem : ∀ i : Fin r.numPrem, (r.premises i).AllPrim)

private def ackMatchingPrems (t : SortTag) (n : ℕ) : List (Fin r.numPrem) :=
  (List.finRange r.numPrem).filter fun i => decide (headSide i = t ∧ headId i = n)

private theorem mem_ackMatchingPrems_iff (t : SortTag) (n : ℕ) (i : Fin r.numPrem) :
    i ∈ ackMatchingPrems r headSide headId t n ↔ headSide i = t ∧ headId i = n := by
  simp [ackMatchingPrems]

private def ackPremBody (i : Fin r.numPrem) : Formula sig (SortTag × ℕ) :=
  match headSide i with
  | .fSort => (r.premises i).2.toFormula
      ((MSequent.allPrim_mk _ _).mp (hprem i)).2 (fun t id => .atom (t, id))
  | .gSort => (r.premises i).1.toFormula
      ((MSequent.allPrim_mk _ _).mp (hprem i)).1 (fun t id => .atom (t, id))

private theorem ackPremBody_eval (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) (j : Fin r.numPrem) :
    evalFormula C.toLEAlgebra (fun p => ρ p.1 p.2) (ackPremBody r headSide hprem j) =
      match headSide j with
      | .fSort => evalMStruct C ρ (r.premises j).2
      | .gSort => evalMStruct C ρ (r.premises j).1 := by
  cases hs : headSide j <;> simp only [ackPremBody, hs] <;>
    simpa only [evalFormula_atom] using
      evalFormula_mstruct_toFormula C (fun p => ρ p.1 p.2) (fun t id => .atom (t, id)) _ _

private def ackSub (t : SortTag) (n : ℕ) : Formula sig (SortTag × ℕ) :=
  if (ackMatchingPrems r headSide headId t n).isEmpty then .atom (t, n)
  else bigBound t ((ackMatchingPrems r headSide headId t n).map (ackPremBody r headSide hprem))

private theorem ackSub_isAnalyticPIA (t : SortTag) (n : ℕ) :
    Formula.IsAnalyticPIA Prod.fst (fun _ => 0) t (ackSub r headSide headId hprem t n) := by
  dsimp only [ackSub]; split_ifs
  · exact .critAtom rfl
  · refine .nonCrit (isNonCritPIA_bigBound Prod.fst t _ fun χ hχ => ?_)
    rcases List.mem_map.mp hχ with ⟨i, hi, rfl⟩
    obtain ⟨hs, _⟩ := (mem_ackMatchingPrems_iff r headSide headId t n i).mp hi
    cases t <;> dsimp only [ackPremBody] <;> rw [hs]
    · exact mstruct_toFormula_atomSub_isNonCritPIA _ ((MSequent.allPrim_mk _ _).mp (hprem i)).2
    · exact mstruct_toFormula_atomSub_isNonCritPIA _ ((MSequent.allPrim_mk _ _).mp (hprem i)).1

private abbrev ackRho (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) (t : SortTag) (n : ℕ) :
    C.toLEAlgebra.Carrier :=
  evalFormula C.toLEAlgebra (fun p => ρ p.1 p.2) (ackSub r headSide headId hprem t n)

private theorem ackRho_le_premBody (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) (j : Fin r.numPrem) :
    orientedLe (headSide j) (ackRho r headSide headId hprem C ρ (headSide j) (headId j))
      (evalFormula C.toLEAlgebra (fun p : SortTag × ℕ => ρ p.1 p.2)
        (ackPremBody r headSide hprem j)) := by
  have hmem : j ∈ ackMatchingPrems r headSide headId (headSide j) (headId j) :=
    (mem_ackMatchingPrems_iff r headSide headId _ _ j).mpr ⟨rfl, rfl⟩
  dsimp only [ackRho, ackSub]; split_ifs with hempty
  · exact absurd hmem (by rw [List.isEmpty_iff.mp hempty]; simp)
  · exact (orientedLe_evalFormula_bigBound_iff C.toLEAlgebra _ (headSide j) _ _).mp
      (by cases headSide j <;> simp) _ (List.mem_map.mpr ⟨j, hmem, rfl⟩)

private theorem ackSub_sat_premises (C : CompleteLEAlgebra.{u, v} sig)
    (hhead : ∀ i : Fin r.numPrem, match headSide i with
      | .fSort => (r.premises i).1 = .mvar .fSort (headId i)
      | .gSort => (r.premises i).2 = .mvar .gSort (headId i))
    (hbody : ∀ i j : Fin r.numPrem, match headSide j with
      | .fSort => (r.premises j).2.occCount (headSide i) (headId i) = 0
      | .gSort => (r.premises j).1.occCount (headSide i) (headId i) = 0)
    (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) (j : Fin r.numPrem) :
    evalMStruct C (ackRho r headSide headId hprem C ρ) (r.premises j).1 ≤
      evalMStruct C (ackRho r headSide headId hprem C ρ) (r.premises j).2 := by
  let ρ' := ackRho r headSide headId hprem C ρ
  have hcongr : ∀ (t : SortTag) (n : ℕ), (match headSide j with
      | .fSort => 0 < (r.premises j).2.occCount t n
      | .gSort => 0 < (r.premises j).1.occCount t n) → ρ' t n = ρ t n := fun t n hp => by
    have hempty : (ackMatchingPrems r headSide headId t n).isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]; intro i hi
      obtain ⟨rfl, rfl⟩ := (mem_ackMatchingPrems_iff r headSide headId t n i).mp hi
      have hij := hbody i j; cases hs : headSide j <;> rw [hs] at hp hij <;> omega
    dsimp only [ρ', ackRho, ackSub]; split_ifs
    exact evalFormula_atom C.toLEAlgebra (fun p => ρ p.1 p.2) (t, n)
  have hbound := ackRho_le_premBody r headSide headId hprem C ρ j
  have hbe := ackPremBody_eval r headSide hprem C ρ j
  cases hs : headSide j <;> rw [hs] at hbound hbe <;> have hj := hhead j <;> rw [hs] at hj
  · rw [hj, evalMStruct_mvar', evalMStruct_congr_vars C ρ' ρ (r.premises j).2
      fun t n hp => hcongr t n (by simpa [hs] using hp)]
    exact ((orientedLe_fSort _ _).mp hbound).trans (le_of_eq hbe)
  · rw [hj, evalMStruct_mvar', evalMStruct_congr_vars C ρ' ρ (r.premises j).1
      fun t n hp => hcongr t n (by simpa [hs] using hp)]
    exact (le_of_eq hbe.symm).trans ((orientedLe_gSort _ _).mp hbound)

private theorem ackSub_validRule_iff (C : CompleteLEAlgebra.{u, v} sig)
    (hhead : ∀ i : Fin r.numPrem, match headSide i with
      | .fSort => (r.premises i).1 = .mvar .fSort (headId i)
      | .gSort => (r.premises i).2 = .mvar .gSort (headId i))
    (hbody : ∀ i j : Fin r.numPrem, match headSide j with
      | .fSort => (r.premises j).2.occCount (headSide i) (headId i) = 0
      | .gSort => (r.premises j).1.occCount (headSide i) (headId i) = 0)
    (hc1 : r.concl.1.AllPrim) (hc2 : r.concl.2.AllPrim) :
    ValidRule C r ↔ ValidFormula C.toLEAlgebra
      (r.concl.1.toFormula hc1 (ackSub r headSide headId hprem))
      (r.concl.2.toFormula hc2 (ackSub r headSide headId hprem)) := by
  let sub := ackSub r headSide headId hprem
  rw [validRule_iff, validFormula_iff]; constructor
  · intro hr val
    let ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier := fun t n => val (t, n)
    have hrho_eq : (fun t id => evalFormula C.toLEAlgebra val (sub t id)) =
        ackRho r headSide headId hprem C ρ := funext fun t => funext fun n =>
      congrArg (fun v => evalFormula C.toLEAlgebra v (sub t n)) (funext fun ⟨_, _⟩ => rfl)
    rw [evalFormula_mstruct_toFormula C val sub r.concl.1 hc1,
        evalFormula_mstruct_toFormula C val sub r.concl.2 hc2, hrho_eq]
    exact hr (ackRho r headSide headId hprem C ρ)
      (ackSub_sat_premises r headSide headId hprem C hhead hbody ρ)
  · intro hax (ρ : (t : SortTag) → ℕ → C.toLEAlgebra.Carrier) hp
    let ρ' := ackRho r headSide headId hprem C ρ
    have hprem_or : ∀ i, orientedLe (headSide i) (ρ (headSide i) (headId i))
        (evalFormula C.toLEAlgebra (fun p : SortTag × ℕ => ρ p.1 p.2)
          (ackPremBody r headSide hprem i)) := fun i => by
      have hbe := ackPremBody_eval r headSide hprem C ρ i; have hpi := hp i
      cases hs : headSide i <;> rw [hs] at hbe <;> have hi := hhead i <;> rw [hs] at hi
      · rw [hi, evalMStruct_mvar'] at hpi
        exact (orientedLe_fSort _ _).mpr (hpi.trans (le_of_eq hbe.symm))
      · rw [hi, evalMStruct_mvar'] at hpi
        exact (orientedLe_gSort _ _).mpr ((le_of_eq hbe).trans hpi)
    have hmono : ∀ (t : SortTag) (n : ℕ), orientedLe t (ρ t n) (ρ' t n) := fun t n => by
      dsimp only [ρ', ackRho, ackSub]; split_ifs
      · rw [evalFormula_atom]; cases t <;> simp
      · rw [orientedLe_evalFormula_bigBound_iff]; intro χ hχ
        rcases List.mem_map.mp hχ with ⟨i, hi, rfl⟩
        obtain ⟨rfl, rfl⟩ := (mem_ackMatchingPrems_iff r headSide headId t n i).mp hi
        exact hprem_or i
    have hle1 := (orientedLe_fSort _ _).mp (evalMStruct_mono_allPrim C ρ ρ' hmono r.concl.1 hc1)
    have hle2 := (orientedLe_gSort _ _).mp (evalMStruct_mono_allPrim C ρ ρ' hmono r.concl.2 hc2)
    have hmid := hax fun p => ρ p.1 p.2
    rw [evalFormula_mstruct_toFormula C (fun p => ρ p.1 p.2) sub r.concl.1 hc1,
        evalFormula_mstruct_toFormula C (fun p => ρ p.1 p.2) sub r.concl.2 hc2] at hmid
    exact hle1.trans (hmid.trans hle2)

end AckermannEngine

/-- Sharp repaired converse of Proposition 2.3 (primitive-connective form). -/
theorem proposition_2_3_converse_prim {sig : LESig.{u}} {r : AnalyticStructuralRule sig}
    (hack : IsAckermannSolvableRule r) (hconcl : r.AllPrimConcl)
    (hprem : ∀ i : Fin r.numPrem, (r.premises i).AllPrim) :
    ∃ φ ψ : Formula sig (SortTag × ℕ), IsAnalyticInductive φ ψ ∧
      ∀ (C : CompleteLEAlgebra.{u, v} sig), ValidRule C r ↔ ValidFormula C.toLEAlgebra φ ψ := by
  rcases hack with ⟨headSide, headId, hhead, hbody⟩
  obtain ⟨hc1, hc2⟩ :=
    (MSequent.allPrim_mk _ _).mp ((AnalyticStructuralRule.allPrimConcl_iff r).mp hconcl)
  let sub := ackSub r headSide headId hprem
  have hsk : ∀ {s} (M : MStruct sig s) (hM : M.AllPrim),
      Formula.IsAnalyticSkeleton Prod.fst (fun _ => 0) s (M.toFormula hM sub) :=
    mstruct_toFormula_isAnalyticSkeleton _ _ sub (ackSub_isAnalyticPIA r headSide headId hprem)
  refine ⟨r.concl.1.toFormula hc1 sub, r.concl.2.toFormula hc2 sub,
    (isAnalyticInductive_iff ..).mpr ⟨Prod.fst, fun _ => 0, hsk _ hc1, hsk _ hc2⟩,
    fun C => ackSub_validRule_iff r headSide headId hprem C hhead hbody hc1 hc2⟩

/-- Sharp repaired converse of Proposition 2.3 (fully residuated signature form). -/
theorem proposition_2_3_converse_fullyResiduated {sig : LESig.{u}}
    (hfull : sig.IsFullyResiduated) {r : AnalyticStructuralRule sig}
    (hack : IsAckermannSolvableRule r) :
    ∃ φ ψ : Formula sig (SortTag × ℕ), IsAnalyticInductive φ ψ ∧
      ∀ (C : CompleteLEAlgebra.{u, v} sig), ValidRule C r ↔ ValidFormula C.toLEAlgebra φ ψ :=
  proposition_2_3_converse_prim hack (allPrimConcl_of_isFullyResiduated hfull r) fun i =>
    (MSequent.allPrim_mk _ _).mpr ⟨mstruct_allPrim_of_isFullyResiduated hfull (r.premises i).1,
      mstruct_allPrim_of_isFullyResiduated hfull (r.premises i).2⟩

/-- Sharp repaired converse of Proposition 2.3 (residuated expansion $\mathcal{L}_{\mathrm{LE}}^*$
form). -/
theorem proposition_2_3_converse_star {sig : LESig.{u}}
    {r : AnalyticStructuralRule sig} (hack : IsAckermannSolvableRule r) :
    ∃ φ ψ : Formula sig.star (SortTag × ℕ), IsAnalyticInductive φ ψ ∧
      ∀ (C : CompleteLEAlgebra.{u, v} sig.star),
        ValidRule C (ruleToStar r) ↔ ValidFormula C.toLEAlgebra φ ψ :=
  proposition_2_3_converse_prim (isAckermannSolvableRule_ruleToStar hack)
    (ruleToStar_allPrimConcl r) fun (i : Fin r.numPrem) => by
      rw [ruleToStar_premises r i, msequentToStar_mk, MSequent.allPrim_mk]
      exact ⟨mstructToStar_allPrim _, mstructToStar_allPrim _⟩

end ConverseDirection

/-! ### Part 4: Counterexample to the Literal Unrestricted Converse -/

section CounterexampleGroundPremise

/-- Fully residuated LE-signature with two $0$-ary constants (`c` of `.fSort`, `d` of `.gSort`). -/
@[expose] def cexProp23Sig : LESig.{0} where
  Op | .fSort => PUnit | .gSort => PUnit
  arity _ := 0
  ot _ i := Fin.elim0 i; primRes _ i := Fin.elim0 i
  primRes_arity _ i := Fin.elim0 i; primRes_ot _ i := Fin.elim0 i
  primRes_symm _ i := Fin.elim0 i

private abbrev cexFOp : cexProp23Sig.Op .fSort := PUnit.unit
private abbrev cexGOp : cexProp23Sig.Op .gSort := PUnit.unit

private def cexZeroArgs {s : SortTag} (o : cexProp23Sig.Op s)
    (i : Fin (StructOp.prim o).arity) : MStruct cexProp23Sig (s.act ((StructOp.prim o).ot i)) :=
  Fin.elim0 (i.cast (StructOp.arity_prim o))

/-- Analytic structural rule `(c ⊢ d) / (Π₀ ⊢ Σ₀)` with a ground premise over `cexProp23Sig`. -/
def ruleGroundPrem : AnalyticStructuralRule cexProp23Sig where
  numPrem := 1
  premises _ := (.op (s := .fSort) (.prim cexFOp) (cexZeroArgs cexFOp),
    .op (s := .gSort) (.prim cexGOp) (cexZeroArgs cexGOp))
  concl := (.mvar .fSort 0, .mvar .gSort 0)
  concl_linear s id := by
    simp only [MSequent.occCount_mk, MStruct.occCount_mvar]
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte, true_and] <;> split_ifs <;> omega
  prem_subset_concl i s id h := by
    have hsum : ∀ {t : SortTag} (o : cexProp23Sig.Op t),
        (∑ k : Fin (StructOp.prim o).arity, (cexZeroArgs o k).occCount s id) = 0 :=
      fun o => Finset.sum_eq_zero fun k _ => Fin.elim0 (k.cast (StructOp.arity_prim o))
    simp only [MSequent.occCount_mk, MStruct.occCount_op] at h
    rw [hsum cexFOp, hsum cexGOp] at h; exact False.elim (Nat.lt_irrefl 0 h)

@[simp] private theorem ruleGroundPrem_premises (i : Fin ruleGroundPrem.numPrem) :
    ruleGroundPrem.premises i = (.op (s := .fSort) (.prim cexFOp) (cexZeroArgs cexFOp),
      .op (s := .gSort) (.prim cexGOp) (cexZeroArgs cexGOp)) := rfl
@[simp] private theorem ruleGroundPrem_concl :
    ruleGroundPrem.concl = (.mvar .fSort 0, .mvar .gSort 0) := rfl

private noncomputable def cexAlg12 : CompleteLEAlgebra.{0, 0} cexProp23Sig where
  Carrier := Bool × Bool; completeLattice := inferInstanceAs (CompleteLattice (Bool × Bool))
  interp {s} _ _ := match s with | .fSort => (true, false) | .gSort => (false, false)
  completeF _ k := Fin.elim0 k; completeG _ k := Fin.elim0 k; primRes_adj _ k := Fin.elim0 k

private noncomputable def cexAlg2 : CompleteLEAlgebra.{0, 0} cexProp23Sig where
  Carrier := Bool; completeLattice := inferInstanceAs (CompleteLattice Bool)
  interp _ _ := false
  completeF _ k := Fin.elim0 k; completeG _ k := Fin.elim0 k; primRes_adj _ k := Fin.elim0 k

private def cexHom12to2 : LEAlgebraHom cexAlg12.toLEAlgebra cexAlg2.toLEAlgebra where
  toFun := Prod.snd; map_sup' _ _ := rfl; map_inf' _ _ := rfl
  map_bot' := rfl; map_top' := rfl; map_interp' {s} _ _ := by cases s <;> rfl

/-- Counterexample refuting the literal unrestricted converse of Proposition 2.3 under
Definition 2.2: `ruleGroundPrem` over `cexProp23Sig` is equivalent to no LE-formula inequality. -/
theorem counterexample_proposition_2_3_converse_ground_premise :
    ∃ (sig : LESig.{0}) (r : AnalyticStructuralRule sig),
      sig.IsFullyResiduated ∧ r.AllPrimConcl ∧ (∀ i, (r.premises i).AllPrim) ∧
      ∀ {α : Type w} (φ ψ : Formula sig α),
        ¬ (∀ C : CompleteLEAlgebra.{0, 0} sig, ValidRule C r ↔ ValidFormula C.toLEAlgebra φ ψ) := by
  have hfull : cexProp23Sig.IsFullyResiduated := by
    rw [LESig.isFullyResiduated_def]; intro _ _ k; exact Fin.elim0 k
  refine ⟨cexProp23Sig, ruleGroundPrem, hfull,
    allPrimConcl_of_isFullyResiduated hfull ruleGroundPrem, fun i => (MSequent.allPrim_mk _ _).mpr
      ⟨mstruct_allPrim_of_isFullyResiduated hfull _, mstruct_allPrim_of_isFullyResiduated hfull _⟩,
    fun {α} φ ψ hiff => ?_⟩
  have hv12 : ValidRule cexAlg12 ruleGroundPrem := by
    rw [validRule_iff]; intro ρ hp; have hp0 := hp ⟨0, Nat.zero_lt_one⟩
    simp only [ruleGroundPrem_premises, evalMStruct_op, interpStructOp_prim'] at hp0
    change ((true, false) : Bool × Bool) ≤ (false, false) at hp0
    exact False.elim (Bool.false_ne_true (le_antisymm hp0.1 (Bool.false_le true)).symm)
  have hv2 : ValidRule cexAlg2 ruleGroundPrem := (hiff cexAlg2).mpr
    (cexHom12to2.validFormula_of_surjective (fun b => ⟨(false, b), rfl⟩) ((hiff cexAlg12).mp hv12))
  let ρ2 : (t : SortTag) → ℕ → cexAlg2.Carrier | .fSort, _ => true | .gSort, _ => false
  have hc2 := (validRule_iff.mp hv2) ρ2 fun _ => by
    simp only [ruleGroundPrem_premises, evalMStruct_op, interpStructOp_prim']; exact le_rfl
  simp only [ruleGroundPrem_concl, evalMStruct_mvar] at hc2
  exact Bool.false_ne_true (le_antisymm hc2 (Bool.false_le true)).symm

end CounterexampleGroundPremise

/-! ### Part 5: Non-Vacuity Witness on `modalSig` -/

section NonVacuityWitness

/-- Left-hand side `◇ □ p` of the modal reduction inequality over `modalSig`. -/
@[expose] def modalReductionLHS : Formula modalSig Unit :=
  .app (s := .fSort) (ModalFOp.dia : modalSig.Op .fSort) fun _ =>
    .app (s := .gSort) (ModalGOp.box : modalSig.Op .gSort) fun _ => .atom ()

/-- Right-hand side `□ ◇ p` of the modal reduction inequality over `modalSig`. -/
@[expose] def modalReductionRHS : Formula modalSig Unit :=
  .app (s := .gSort) (ModalGOp.box : modalSig.Op .gSort) fun _ =>
    .app (s := .fSort) (ModalFOp.dia : modalSig.Op .fSort) fun _ => .atom ()

private theorem isAnalyticInductive_modalReduction :
    IsAnalyticInductive modalReductionLHS modalReductionRHS := by
  rw [isAnalyticInductive_iff]; refine ⟨fun _ => .gSort, fun _ => 0, ?_, ?_⟩
  · exact Formula.IsAnalyticSkeleton.app (sig := modalSig) (α := Unit) (s := .fSort)
      ModalFOp.dia _ fun _ => .pia (.nonCrit (Formula.IsNonCritPIA.app (sig := modalSig)
        (α := Unit) (s := .fSort) ModalGOp.box _ fun _ => .atom rfl))
  · exact Formula.IsAnalyticSkeleton.app (sig := modalSig) (α := Unit) (s := .gSort)
      ModalGOp.box _ fun _ => .pia (Formula.IsAnalyticPIA.app (sig := modalSig) (α := Unit)
        (s := .gSort) ModalFOp.dia _ ⟨0, Nat.zero_lt_one⟩ (.critAtom rfl)
        (fun j hj => absurd (Fin.ext (Nat.lt_one_iff.mp j.isLt)) hj)
        (fun j hj => absurd (Fin.ext (Nat.lt_one_iff.mp j.isLt)) hj))

private noncomputable def boolTrivialModalAlg : CompleteLEAlgebra.{0, 0} modalSig where
  Carrier := Bool; completeLattice := inferInstanceAs (CompleteLattice Bool)
  interp _ v := v ⟨0, Nat.zero_lt_one⟩
  completeF x k v S := by
    cases x; fin_cases k; change sSup S = ⨆ b ∈ S, b; simp [sSup_eq_iSup]
  completeG x k v S := by
    cases x; fin_cases k; change sInf S = ⨅ b ∈ S, b; simp [sInf_eq_iInf]
  primRes_adj := fun {_} _ _ {_} h => by cases h

private theorem eval_modalUnaryComp (A : LEAlgebra.{0, v} modalSig) (val : Unit → A.Carrier)
    {s₁ s₂ : SortTag} (o₁ : modalSig.Op s₁) (o₂ : modalSig.Op s₂) :
    evalFormula A val (.app o₁ fun _ => .app o₂ fun _ => .atom ()) =
      A.interp o₁ (fun _ => A.interp o₂ (fun _ => val ())) := by
  rw [evalFormula_app]; congr 1; funext _; rw [evalFormula_app]; congr 1; funext _
  exact evalFormula_atom A val ()

/-- Non-vacuity witness for Proposition 2.3 instantiating both directions on `modalSig`. -/
theorem witness_proposition_2_3 :
    IsAnalyticInductive modalReductionLHS modalReductionRHS ∧
    IsAckermannSolvableRule modalReductionRule ∧
    (∃ rules : List (AnalyticStructuralRule modalSig), (∀ r ∈ rules, r.AllPrimConcl) ∧
      ∀ (C : CompleteLEAlgebra.{0, v} modalSig),
        ValidFormula C.toLEAlgebra modalReductionLHS modalReductionRHS ↔
          ∀ r ∈ rules, ValidRule C r) ∧
    (∃ φ ψ : Formula modalSig.star (SortTag × ℕ), IsAnalyticInductive φ ψ ∧
      ∀ (C : CompleteLEAlgebra.{0, v} modalSig.star),
        ValidRule C (ruleToStar modalReductionRule) ↔ ValidFormula C.toLEAlgebra φ ψ) ∧
    (∀ (C : CompleteLEAlgebra.{0, v} modalSig),
      ValidRule C modalReductionRule ↔
        ValidFormula C.toLEAlgebra modalReductionLHS modalReductionRHS) ∧
    (∃ C : CompleteLEAlgebra.{0, 0} modalSig,
      ValidRule C modalReductionRule ∧
      ValidFormula C.toLEAlgebra modalReductionLHS modalReductionRHS) := by
  have hack := isAckermannSolvableRule_of_isSpecialRule
    isInterpolationSafe_modalReductionRule.isSpecial
  have hvalB : ValidFormula boolTrivialModalAlg.toLEAlgebra
      modalReductionLHS modalReductionRHS := by
    rw [validFormula_iff]; intro val
    have h1 := eval_modalUnaryComp (s₁ := .fSort) (s₂ := .gSort) _ val ModalFOp.dia ModalGOp.box
    have h2 := eval_modalUnaryComp (s₁ := .gSort) (s₂ := .fSort) _ val ModalGOp.box ModalFOp.dia
    exact le_of_eq_of_le h1 (le_of_le_of_eq le_rfl h2.symm)
  exact ⟨isAnalyticInductive_modalReduction, hack,
    proposition_2_3_analyticInductive_to_rules isAnalyticInductive_modalReduction,
    proposition_2_3_converse_star hack, modalReductionRule_equiv_axiom,
    ⟨boolTrivialModalAlg, (modalReductionRule_equiv_axiom boolTrivialModalAlg).mpr hvalB, hvalB⟩⟩

end NonVacuityWitness
end Papers.arxiv_2605_17161
end
