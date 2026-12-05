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

public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2605_17161.AxiomaticExtensions

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Non-Vacuity Witnesses

This module supplies:

1. A concrete counterexample showing that the literal statements of Proposition 4.2 and
   Theorem 4.3 of De Domenico–Greco–Palmigiano–Tzimoulis fail in the base language
   $\mathcal{L}_{\mathrm{LE}}$ without either restricting rule conclusions to primitive
   connectives (`AllPrimConcl`) or passing to the residuated expansion $\mathcal{L}_{\mathrm{LE}}^*$
   (`sig.star`). Over `cexProp42Sig` (one binary monotone $\mathcal{F}$-connective $\otimes$ and
   one unary antitone $\mathcal{G}$-connective $\neg$), the 3-premise interpolation-safe rule
   `ruleR3ary` fails to preserve `HasMaeharaInterpolant`, and its conclusion instance is provable
   in $\mathbf{D.LE} + \{\mathrm{ruleR3ary}\}$ yet admits no Maehara interpolant in
   $\mathcal{L}_{\mathrm{LE}}$.
2. A counterexample showing that Lemma 2.5 (`lem:four_possible_decompositions`) still fails when
   every primitive connective carries at most one primitive residual and the primitive-residuation
   graph is completely acyclic (`counterexample_lemma_2_5_single_coord_primRes`), confirming the
   sharpness of `NoMultiCoordPrimRes`.
3. Unconditional non-degenerate joint-hypothesis witnesses for the repaired statements across
   the formalization (`NoMultiCoordPrimRes` on `modalSig` and binary `cexProp42Sig`, non-trivial
   display-equivalent sequents for Lemmas 2.5 and 3.4, a non-trivial formula sequent for
   Corollary 3.9, and a fully residuated tense signature with a transitive analytic structural
   rule for Theorem 4.3).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Main declarations

- `cexProp42Sig`, `cexB2Alg`, `cexB2Alg_resOp_mul_zero`, `ruleR3ary`,
  `isInterpolationSafe_ruleR3ary`, `validRule_cexB2Alg_ruleR3ary`, `ruleR3ary_equiv_axiom`.
- `counterexample_proposition_4_2_without_allPrimConcl`,
  `counterexample_theorem_4_3_without_allPrimConcl`,
  `counterexample_lemma_2_5_single_coord_primRes`.
- `witness_noMultiCoordPrimRes_modalSig`, `witness_noMultiCoordPrimRes_binary`,
  `witness_displayEquiv_lemma_2_5`, `witness_corollary_3_9_nontrivial`, `tenseSig`,
  `tenseSig_isFullyResiduated`, `tenseTransRule`, `witness_theorem_4_3_prim`.

## Source correspondence

- `main.tex` (Section 2.3, Lemma 2.5,
  `lem:four_possible_decompositions`, line 643): `counterexample_lemma_2_5_single_coord_primRes`.
- `main.tex` (Section 4, Proposition 4.2, `lem:localmaeeasyr`,
  line 2079): `counterexample_proposition_4_2_without_allPrimConcl`.
- `main.tex` (Section 4, Theorem 4.3, line 2103):
  `counterexample_theorem_4_3_without_allPrimConcl`.
- `main.tex` (Sections 2.3, 3.1, 3.2, 4):
  `witness_noMultiCoordPrimRes_modalSig`, `witness_noMultiCoordPrimRes_binary`,
  `witness_displayEquiv_lemma_2_5`, `witness_corollary_3_9_nontrivial`, `witness_theorem_4_3_prim`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Part A: Counterexample without `AllPrimConcl` -/

section Prop42Counterexample

/-- Primitive $\mathcal{F}$-connective for `cexProp42Sig`: binary fusion $\otimes$. -/
inductive CexFOp : Type 0 | mul deriving DecidableEq
/-- Primitive $\mathcal{G}$-connective for `cexProp42Sig`: unary negation $\neg$. -/
inductive CexGOp : Type 0 | neg deriving DecidableEq

/-- LE-signature with a binary monotone $\mathcal{F}$-connective $\otimes$ and a unary antitone
$\mathcal{G}$-connective $\neg$, with no primitive residuals. -/
@[expose] def cexProp42Sig : LESig.{0} where
  Op | .fSort => CexFOp | .gSort => CexGOp
  arity := fun {s} _ => match s with | .fSort => 2 | .gSort => 1
  ot := fun {s} _ _ => match s with | .fSort => .pos | .gSort => .dual
  primRes := fun {_} _ _ => none

private abbrev cexMulOp : cexProp42Sig.Op .fSort := .mul
private abbrev cexNegOp : cexProp42Sig.Op .gSort := .neg
private abbrev cexDivSO : StructOp cexProp42Sig .gSort :=
  .res (s := .fSort) cexMulOp (0 : Fin 2) rfl
private abbrev cexNegSO : StructOp cexProp42Sig .gSort := .prim cexNegOp

private def b2NegFn (x : Bool × Bool) : Bool × Bool :=
  if !x.1 && !x.2 then (true, true) else if !x.1 then (true, false) else (false, false)

/-- Four-element complete `cexProp42Sig`-algebra on `Bool × Bool` (the Boolean algebra $B_2$)
separating the literal statement of the interpolation-safe preservation lemma from
`AllPrimConcl`. -/
@[expose] noncomputable def cexB2Alg : CompleteLEAlgebra.{0, 0} cexProp42Sig where
  Carrier := Bool × Bool
  completeLattice := inferInstanceAs (CompleteLattice (Bool × Bool))
  interp := fun {s} _ v => match s with
    | .fSort => if (v ⟨0, Nat.zero_lt_two⟩).1 then v ⟨1, Nat.one_lt_two⟩ else (false, false)
    | .gSort =>
      let x := v ⟨0, Nat.zero_lt_one⟩
      if !x.1 && !x.2 then (true, true) else if !x.1 then (true, false) else (false, false)
  completeF := fun o k v S => by
    let v' : Fin 2 → Bool × Bool := v
    have hsSup_fst : ∀ T : Set (Bool × Bool), (sSup T).1 = true ↔ ∃ x ∈ T, x.1 = true := fun T => by
      constructor
      · intro h
        by_contra hne; push Not at hne
        have hle : sSup T ≤ (false, true) := sSup_le fun x hx =>
          ⟨by cases hx1 : x.1 with | false => exact le_rfl | true => exact absurd hx1 (hne x hx),
           le_top⟩
        have h1 := hle.1; rw [h] at h1; exact absurd h1 (by decide)
      · rintro ⟨x, hx, hx1⟩
        have h1 := (le_sSup hx).1; rw [hx1] at h1
        cases h2 : (sSup T).1
        · rw [h2] at h1; exact absurd h1 (by decide)
        · rfl
    have hzero : (if (sSup S).1 then v' 1 else (false, false)) =
        ⨆ x ∈ S, (if x.1 then v' 1 else (false, false)) := by
      by_cases h : ∃ x ∈ S, x.1 = true
      · have hs : (sSup S).1 = true := (hsSup_fst S).mpr h
        rw [hs, ite_eq_left_iff.mpr fun hc => absurd rfl hc]
        rcases h with ⟨x₀, hx₀, hx₀1⟩
        refine le_antisymm ?_ (iSup₂_le fun x _ => by
          split_ifs
          · exact le_rfl
          · exact bot_le)
        refine le_trans ?_
          (le_iSup₂ (f := fun x (_ : x ∈ S) => if x.1 then v' 1 else (false, false)) x₀ hx₀)
        simp [hx₀1]
      · have hs : (sSup S).1 = false := by
          cases h1 : (sSup S).1
          · rfl
          · exact absurd ((hsSup_fst S).mp h1) h
        rw [hs]; symm
        refine le_antisymm (iSup₂_le fun x hx => ?_) bot_le
        have hx1 : x.1 = false := by
          cases hx1' : x.1
          · rfl
          · exact absurd ⟨x, hx, hx1'⟩ h
        simp [hx1]
    have hone : (if (v' 0).1 then sSup S else (false, false)) =
        ⨆ x ∈ S, (if (v' 0).1 then x else (false, false)) := by
      cases hv : (v' 0).1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (le_antisymm (iSup₂_le fun _ _ => bot_le) bot_le).symm
      · simp only [↓reduceIte]; exact sSup_eq_iSup
    rcases k with ⟨_ | _ | k, hk⟩
    · simpa [cexProp42Sig, Function.update, v'] using hzero
    · simpa [cexProp42Sig, Function.update, v'] using hone
    · exfalso; change k + 2 < 2 at hk; omega
  completeG := fun o k v S => by
    have hsSup_fst : ∀ T : Set (Bool × Bool), (sSup T).1 = true ↔ ∃ x ∈ T, x.1 = true := fun T => by
      constructor
      · intro h
        by_contra hne; push Not at hne
        have hle : sSup T ≤ (false, true) := sSup_le fun x hx =>
          ⟨by cases hx1 : x.1 with | false => exact le_rfl | true => exact absurd hx1 (hne x hx),
           le_top⟩
        have h1 := hle.1; rw [h] at h1; exact absurd h1 (by decide)
      · rintro ⟨x, hx, hx1⟩
        have h1 := (le_sSup hx).1; rw [hx1] at h1
        cases h2 : (sSup T).1
        · rw [h2] at h1; exact absurd h1 (by decide)
        · rfl
    have hsSup_snd : ∀ T : Set (Bool × Bool), (sSup T).2 = true ↔ ∃ x ∈ T, x.2 = true := fun T => by
      constructor
      · intro h
        by_contra hne; push Not at hne
        have hle : sSup T ≤ (true, false) := sSup_le fun x hx =>
          ⟨le_top,
           by cases hx2 : x.2 with | false => exact le_rfl | true => exact absurd hx2 (hne x hx)⟩
        have h2 := hle.2; rw [h] at h2; exact absurd h2 (by decide)
      · rintro ⟨x, hx, hx2⟩
        have h2 := (le_sSup hx).2; rw [hx2] at h2
        cases h1 : (sSup T).2
        · rw [h1] at h2; exact absurd h2 (by decide)
        · rfl
    let neg : Bool × Bool → Bool × Bool := fun x =>
      if !x.1 && !x.2 then (true, true) else if !x.1 then (true, false) else (false, false)
    have hG : neg (sSup S) = ⨅ x ∈ S, neg x := by
      cases h1 : (sSup S).1 <;> cases h2 : (sSup S).2
      · have hs : sSup S = (false, false) := Prod.ext h1 h2
        have hall : ∀ x ∈ S, x = (false, false) := fun x hx => by
          have hle : x ≤ sSup S := le_sSup hx
          refine Prod.ext ?_ ?_
          · cases h : x.1
            · rfl
            · have := hle.1; rw [h, h1] at this; exact absurd this (by decide)
          · cases h : x.2
            · rfl
            · have := hle.2; rw [h, h2] at this; exact absurd this (by decide)
        rw [hs]; symm
        exact le_antisymm le_top (le_iInf₂ fun x hx => by rw [hall x hx])
      · have hs : sSup S = (false, true) := Prod.ext h1 h2
        have hno1 : ∀ x ∈ S, x.1 = false := fun x hx => by
          cases hx1 : x.1
          · rfl
          · have := (hsSup_fst S).mpr ⟨x, hx, hx1⟩; rw [h1] at this; exact absurd this (by decide)
        obtain ⟨x₀, hx₀, hx₀2⟩ := (hsSup_snd S).mp h2
        have hx₀eq : x₀ = (false, true) := Prod.ext (hno1 x₀ hx₀) hx₀2
        rw [hs]
        refine le_antisymm (le_iInf₂ fun x hx => ?_)
          (le_trans (iInf₂_le x₀ hx₀) (by rw [hx₀eq]))
        rcases x with ⟨a, b⟩; have ha : a = false := hno1 (a, b) hx; subst ha; cases b <;> decide
      · have hs : sSup S = (true, false) := Prod.ext h1 h2
        obtain ⟨x₀, hx₀, hx₀1⟩ := (hsSup_fst S).mp h1
        rw [hs]
        refine le_antisymm bot_le (le_trans (iInf₂_le x₀ hx₀) ?_)
        rcases x₀ with ⟨a, b⟩; dsimp only at hx₀1; subst hx₀1; cases b <;> exact le_rfl
      · have hs : sSup S = (true, true) := Prod.ext h1 h2
        obtain ⟨x₀, hx₀, hx₀1⟩ := (hsSup_fst S).mp h1
        rw [hs]
        refine le_antisymm bot_le (le_trans (iInf₂_le x₀ hx₀) ?_)
        rcases x₀ with ⟨a, b⟩; dsimp only at hx₀1; subst hx₀1; cases b <;> exact le_rfl
    rcases k with ⟨_ | k, hk⟩
    · simpa [cexProp42Sig, Function.update, neg] using hG
    · exfalso; change k + 1 < 1 at hk; omega
  primRes_adj := fun {_} _ _ {_} h => by cases h

/-- Closed-form computation of the derived residual `/` of $\otimes$ in coordinate `0` on
`cexB2Alg`: `z / y = (true, true)` if `y ≤ z` and `(false, true)` otherwise. -/
theorem cexB2Alg_resOp_mul_zero (v : Fin 2 → cexB2Alg.Carrier) (z : cexB2Alg.Carrier) :
    cexB2Alg.resOp (s := .fSort) CexFOp.mul (0 : Fin 2) v z =
      if ((v 1 : Bool × Bool).1 ≤ z.1 ∧ (v 1 : Bool × Bool).2 ≤ z.2)
      then ((true, true) : Bool × Bool) else (false, true) := by
  let o : cexProp42Sig.Op .fSort := .mul
  let k0 : Fin (cexProp42Sig.arity o) := ⟨0, by decide⟩
  have hadj : ∀ x : Bool × Bool,
      (if x.1 then (v 1 : Bool × Bool) else (false, false)) ≤ (z : Bool × Bool) ↔
        (x : cexB2Alg.Carrier) ≤ cexB2Alg.resOp o k0 v z := fun x => by
    have h := cexB2Alg.orientedLe_interp_iff_resOp o k0 (Function.update v k0 x) z
    have hcongr := cexB2Alg.resOp_congr o k0
      (v₁ := Function.update v k0 x) (v₂ := v) (fun i hi => Function.update_of_ne hi x v) z
    rw [orientedLe_fSort, hcongr] at h
    have hot : SortTag.fSort.act (cexProp42Sig.ot o k0) = .fSort := rfl
    rw [hot, orientedLe_fSort] at h
    exact h
  split_ifs with hle
  · exact le_antisymm le_top
      ((hadj (true, true)).mp (by simp only [↓reduceIte]; exact ⟨hle.1, hle.2⟩))
  · refine le_antisymm ?_ ((hadj (false, true)).mp (by simp only; exact bot_le))
    have hr := (hadj (cexB2Alg.resOp o k0 v z)).mpr le_rfl
    rcases hr_eq : (cexB2Alg.resOp o k0 v z : Bool × Bool) with ⟨r1, r2⟩
    change (if (cexB2Alg.resOp o k0 v z : Bool × Bool).1
      then (v 1 : Bool × Bool) else (false, false)) ≤ (z : Bool × Bool) at hr
    rw [hr_eq] at hr
    cases r1
    · change cexB2Alg.resOp o k0 v z ≤ (false, true); rw [hr_eq]; exact ⟨le_rfl, le_top⟩
    · simp only [↓reduceIte] at hr; exact absurd ⟨hr.1, hr.2⟩ hle

private def cexDivMArgs (M : MStruct cexProp42Sig .gSort) (N : MStruct cexProp42Sig .fSort) :
    (i : Fin cexDivSO.arity) → MStruct cexProp42Sig (SortTag.gSort.act (cexDivSO.ot i))
  | ⟨0, _⟩ => M
  | ⟨1, _⟩ => N

private def cexDivM (M : MStruct cexProp42Sig .gSort) (N : MStruct cexProp42Sig .fSort) :
    MStruct cexProp42Sig .gSort :=
  .op cexDivSO (cexDivMArgs M N)

private theorem cexNegArgSort (i : Fin cexNegSO.arity) :
    SortTag.gSort.act (cexNegSO.ot i) = .fSort := rfl

private def cexNegM (N : MStruct cexProp42Sig .fSort) : MStruct cexProp42Sig .gSort :=
  .op cexNegSO fun i => cast (congrArg (MStruct cexProp42Sig) (cexNegArgSort i).symm) N

private def cexNegS {α : Type w} (N : Struct cexProp42Sig α .fSort) :
    Struct cexProp42Sig α .gSort :=
  .op cexNegSO fun i => cast (congrArg (Struct cexProp42Sig α) (cexNegArgSort i).symm) N

private theorem cexNegM_inst {α : Type w} (ρ : (t : SortTag) → ℕ → Struct cexProp42Sig α t)
    (N : MStruct cexProp42Sig .fSort) :
    (cexNegM N).inst ρ = cexNegS (N.inst ρ) := by
  rw [cexNegM, MStruct.inst_op, cexNegS]
  congr 1

private theorem cexDivM_occCount (t : SortTag) (id : ℕ)
    (M : MStruct cexProp42Sig .gSort) (N : MStruct cexProp42Sig .fSort) :
    (cexDivM M N).occCount t id = M.occCount t id + N.occCount t id := by
  rw [cexDivM, MStruct.occCount_op]
  change ∑ i : Fin 2, (cexDivMArgs M N i).occCount t id = M.occCount t id + N.occCount t id
  rw [Fin.sum_univ_two]; rfl

private theorem cexNegM_occCount (t : SortTag) (id : ℕ) (N : MStruct cexProp42Sig .fSort) :
    (cexNegM N).occCount t id = N.occCount t id := by
  rw [cexNegM, MStruct.occCount_op]
  change ∑ i : Fin 1, (cast (congrArg (MStruct cexProp42Sig) (cexNegArgSort i).symm) N).occCount
    t id = N.occCount t id
  rw [Fin.sum_univ_one]
  have hs := (cexNegArgSort ⟨0, Nat.zero_lt_one⟩).symm
  revert hs; generalize SortTag.gSort.act (cexNegSO.ot ⟨0, Nat.zero_lt_one⟩) = s₂
  rintro rfl; rfl

private theorem cexNegM_totalMVarOccs (N : MStruct cexProp42Sig .fSort) :
    totalMVarOccs (cexNegM N) = totalMVarOccs N := by
  rw [cexNegM, totalMVarOccs_op]
  change ∑ i : Fin 1, totalMVarOccs
    (cast (congrArg (MStruct cexProp42Sig) (cexNegArgSort i).symm) N) = totalMVarOccs N
  rw [Fin.sum_univ_one]
  have hs := (cexNegArgSort ⟨0, Nat.zero_lt_one⟩).symm
  revert hs; generalize SortTag.gSort.act (cexNegSO.ot ⟨0, Nat.zero_lt_one⟩) = s₂
  rintro rfl; rfl

/-- The 3-premise interpolation-safe analytic structural rule
`Π ⊢ Σ₁, Π ⊢ ¬̌ Π₂, Π ⊢ ¬̌ Π₃ / Π ⊢ (Σ₁ /̌ Π₃) /̌ Π₂` over `cexProp42Sig`, whose conclusion
contains the non-primitive structural residual `/̌`. -/
def ruleR3ary : AnalyticStructuralRule cexProp42Sig where
  numPrem := 3
  premises
    | ⟨0, _⟩ => (.mvar .fSort 0, .mvar .gSort 0)
    | ⟨1, _⟩ => (.mvar .fSort 0, cexNegM (.mvar .fSort 1))
    | ⟨2, _⟩ => (.mvar .fSort 0, cexNegM (.mvar .fSort 2))
  concl := (.mvar .fSort 0, cexDivM (cexDivM (.mvar .gSort 0) (.mvar .fSort 2)) (.mvar .fSort 1))
  concl_linear s id := by
    simp only [MSequent.occCount_mk, cexDivM_occCount, MStruct.occCount_mvar]
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte, true_and] <;> split_ifs <;> omega
  prem_subset_concl i s id h := by
    fin_cases i <;>
      simp only [MSequent.occCount_mk, cexDivM_occCount, cexNegM_occCount,
        MStruct.occCount_mvar] at h ⊢ <;>
      omega

/-- `ruleR3ary` is an interpolation-safe (left-special) analytic structural rule. -/
theorem isInterpolationSafe_ruleR3ary : IsInterpolationSafeRule ruleR3ary := by
  rw [isInterpolationSafeRule_iff, isLeftSpecialRule_iff]
  refine Or.inl ⟨⟨0, rfl, fun i => by fin_cases i <;> rfl, ?_, fun i => ?_⟩, fun i => ?_⟩
  · simp [ruleR3ary, cexDivM_occCount]
  · fin_cases i <;> simp [ruleR3ary, cexNegM_occCount]
  · fin_cases i <;> simp [ruleR3ary, cexNegM_totalMVarOccs]

private theorem evalMStruct_cexDivM (C : CompleteLEAlgebra.{0, v} cexProp42Sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier)
    (M : MStruct cexProp42Sig .gSort) (N : MStruct cexProp42Sig .fSort) :
    evalMStruct C ρ (cexDivM M N) =
      C.resOp (s := .fSort) cexMulOp (0 : Fin 2)
        (fun i : Fin 2 => if i = 0 then evalMStruct C ρ M else evalMStruct C ρ N)
        (evalMStruct C ρ M) := by
  rw [cexDivM, evalMStruct_op]
  have hinterp : C.interpStructOp cexDivSO (fun i => evalMStruct C ρ (cexDivMArgs M N i)) =
      C.resOp (s := .fSort) cexMulOp (0 : Fin 2)
        (fun i => evalMStruct C ρ (cexDivMArgs M N i))
        (evalMStruct C ρ (cexDivMArgs M N ⟨0, Nat.zero_lt_two⟩)) :=
    CompleteLEAlgebra.interpStructOp_res C cexMulOp (0 : Fin 2) rfl _
  rw [hinterp]
  refine C.resOp_congr (s := .fSort) cexMulOp (0 : Fin 2) (fun i hi => ?_) _
  rcases i with ⟨_ | _ | i, hlt⟩
  · exact absurd rfl hi
  · rfl
  · exfalso; change i + 2 < 2 at hlt; omega

private theorem mstruct_cast_eval {C : CompleteLEAlgebra.{0, v} cexProp42Sig}
    {ρ : (t : SortTag) → ℕ → C.Carrier} {s₁ s₂ : SortTag} (h : s₁ = s₂)
    (N : MStruct cexProp42Sig s₁) :
    evalMStruct C ρ (cast (congrArg (MStruct cexProp42Sig) h) N) = evalMStruct C ρ N := by
  subst h; rfl

private theorem evalMStruct_cexNegM (C : CompleteLEAlgebra.{0, v} cexProp42Sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (N : MStruct cexProp42Sig .fSort) :
    evalMStruct C ρ (cexNegM N) = C.interp cexNegOp (fun _ => evalMStruct C ρ N) := by
  rw [cexNegM, evalMStruct_op]
  refine (CompleteLEAlgebra.interpStructOp_prim C cexNegOp _).trans
    (congrArg (C.interp cexNegOp) ?_)
  funext i; exact mstruct_cast_eval (cexNegArgSort i).symm N

private theorem cex_div_adj (C : CompleteLEAlgebra.{0, v} cexProp42Sig) (x y z : C.Carrier) :
    C.interp cexMulOp (fun i : Fin 2 => if i = 0 then x else y) ≤ z ↔
      x ≤ C.resOp (s := .fSort) cexMulOp (0 : Fin 2)
        (fun i : Fin 2 => if i = 0 then z else y) z := by
  let o : cexProp42Sig.Op .fSort := .mul
  let k0 : Fin (cexProp42Sig.arity o) := ⟨0, by decide⟩
  have h := C.orientedLe_interp_iff_resOp o k0
    (fun i : Fin (cexProp42Sig.arity o) => if i = k0 then x else y) z
  have hc := C.resOp_congr o k0
    (v₁ := fun i : Fin (cexProp42Sig.arity o) => if i = k0 then x else y)
    (v₂ := fun i : Fin (cexProp42Sig.arity o) => if i = k0 then z else y)
    (fun i hi => by simp [hi]) z
  rw [orientedLe_fSort, hc] at h
  have hot : SortTag.fSort.act (cexProp42Sig.ot o k0) = .fSort := rfl
  rw [hot, orientedLe_fSort] at h
  exact h

private theorem cex_mul_mono_left (C : CompleteLEAlgebra.{0, v} cexProp42Sig)
    {x₁ x₂ : C.Carrier} (h : x₁ ≤ x₂) (y : C.Carrier) :
    C.interp cexMulOp (fun i : Fin 2 => if i = 0 then x₁ else y) ≤
      C.interp cexMulOp (fun i : Fin 2 => if i = 0 then x₂ else y) := by
  let o : cexProp42Sig.Op .fSort := .mul
  let k0 : Fin (cexProp42Sig.arity o) := ⟨0, by decide⟩
  let v : Fin (cexProp42Sig.arity o) → C.Carrier := fun i => if i = k0 then x₁ else y
  have hm := C.interp_mono_coord o k0 v ((orientedLe_fSort x₁ x₂).mpr h)
  have h1 : Function.update v k0 x₁ = fun i => if i = k0 then x₁ else y :=
    funext fun i => by by_cases hi : i = k0 <;> simp [v, hi]
  have h2 : Function.update v k0 x₂ = fun i => if i = k0 then x₂ else y :=
    funext fun i => by by_cases hi : i = k0 <;> simp [v, hi]
  rw [h1, h2] at hm
  exact hm

/-- The 4-element complete algebra `cexB2Alg` validates `ruleR3ary`. -/
theorem validRule_cexB2Alg_ruleR3ary : ValidRule cexB2Alg ruleR3ary := by
  rw [validRule_iff]
  intro ρ hprem
  have hp1 := hprem ⟨1, by decide⟩
  dsimp only [ruleR3ary] at hp1
  rw [evalMStruct_mvar, evalMStruct_cexNegM, evalMStruct_mvar] at hp1
  change (ρ .fSort 0 : Bool × Bool) ≤ b2NegFn (ρ .fSort 1) at hp1
  dsimp only [ruleR3ary]
  rw [evalMStruct_mvar, evalMStruct_cexDivM, evalMStruct_cexDivM, evalMStruct_mvar,
    evalMStruct_mvar, evalMStruct_mvar, ← cex_div_adj cexB2Alg, ← cex_div_adj cexB2Alg]
  change (if (if (ρ .fSort 0 : Bool × Bool).1
      then (ρ .fSort 1 : Bool × Bool) else (false, false)).1
    then (ρ .fSort 2 : Bool × Bool) else (false, false)) ≤ ρ .gSort 0
  rcases h0 : (ρ .fSort 0 : Bool × Bool) with ⟨a0, b0⟩
  rcases h1 : (ρ .fSort 1 : Bool × Bool) with ⟨a1, b1⟩
  rw [h0, h1] at hp1
  cases a0
  · exact bot_le
  · cases a1
    · exact bot_le
    · cases b1
      · have hp11 : (true : Bool) ≤ (b2NegFn (true, false)).1 := hp1.1
        exact absurd hp11 (by decide)
      · have hp11 : (true : Bool) ≤ (b2NegFn (true, true)).1 := hp1.1
        exact absurd hp11 (by decide)

/-- Unary negation formula `¬ φ` over `cexProp42Sig`. -/
@[expose] def cexNegF {α : Type w} (φ : Formula cexProp42Sig α) : Formula cexProp42Sig α :=
  .app (s := .gSort) (.neg : cexProp42Sig.Op .gSort) (fun _ => φ)

/-- Binary product formula `φ ⊗ ψ` over `cexProp42Sig`. -/
@[expose] def cexMulF {α : Type w} (φ ψ : Formula cexProp42Sig α) : Formula cexProp42Sig α :=
  .app (s := .fSort) (.mul : cexProp42Sig.Op .fSort) (fun i : Fin 2 => if i = 0 then φ else ψ)

private theorem evalFormula_cexNegF (C : CompleteLEAlgebra.{0, v} cexProp42Sig)
    (val : Fin 3 → C.toLEAlgebra.Carrier) (φ : Formula cexProp42Sig (Fin 3)) :
    evalFormula C.toLEAlgebra val (cexNegF φ) =
      C.interp cexNegOp (fun _ => evalFormula C.toLEAlgebra val φ) := by
  exact evalFormula_app C.toLEAlgebra val (s := .gSort) (.neg : cexProp42Sig.Op .gSort) _

private theorem evalFormula_cexMulF (C : CompleteLEAlgebra.{0, v} cexProp42Sig)
    (val : Fin 3 → C.toLEAlgebra.Carrier) (φ ψ : Formula cexProp42Sig (Fin 3)) :
    evalFormula C.toLEAlgebra val (cexMulF φ ψ) =
      C.interp cexMulOp (fun i : Fin 2 =>
        if i = 0 then evalFormula C.toLEAlgebra val φ else evalFormula C.toLEAlgebra val ψ) := by
  refine (evalFormula_app C.toLEAlgebra val (s := .fSort)
    (.mul : cexProp42Sig.Op .fSort) _).trans ?_
  congr 1; funext i; rcases i with ⟨_ | _ | i, hi⟩
  · rfl
  · rfl
  · exfalso; change i + 2 < 2 at hi; omega

/-- Algebraic correspondence for `ruleR3ary`: on every complete `cexProp42Sig`-algebra `C`,
`ruleR3ary` is valid iff the formula inequality `(((z ∧ ¬ y₂) ∧ ¬ y₃) ⊗ y₂) ⊗ y₃ ≤ z` holds. -/
theorem ruleR3ary_equiv_axiom (C : CompleteLEAlgebra.{0, v} cexProp42Sig) :
    ValidRule C ruleR3ary ↔
      ValidFormula C.toLEAlgebra
        (cexMulF
          (cexMulF
            (.and (.and (.atom (0 : Fin 3)) (cexNegF (.atom 1))) (cexNegF (.atom 2)))
            (.atom 1))
          (.atom 2))
        (.atom (0 : Fin 3)) := by
  have heval_lhs : ∀ val : Fin 3 → C.toLEAlgebra.Carrier,
      evalFormula C.toLEAlgebra val
        (cexMulF
          (cexMulF
            (.and (.and (.atom (0 : Fin 3)) (cexNegF (.atom 1))) (cexNegF (.atom 2)))
            (.atom 1))
          (.atom 2)) =
      C.interp cexMulOp (fun i : Fin 2 =>
        if i = 0 then
          C.interp cexMulOp (fun j : Fin 2 =>
            if j = 0 then
              (val 0 ⊓ C.interp cexNegOp (fun _ => val 1)) ⊓ C.interp cexNegOp (fun _ => val 2)
            else val 1)
        else val 2) := fun val => by
    rw [evalFormula_cexMulF, evalFormula_cexMulF, evalFormula_and, evalFormula_and,
      evalFormula_cexNegF, evalFormula_cexNegF, evalFormula_atom, evalFormula_atom,
      evalFormula_atom]
    rfl
  rw [validRule_iff, validFormula_iff]
  constructor
  · intro hr val
    rw [heval_lhs val, evalFormula_atom]
    let x : C.Carrier :=
      (val 0 ⊓ C.interp cexNegOp (fun _ => val 1)) ⊓ C.interp cexNegOp (fun _ => val 2)
    let ρ : (t : SortTag) → ℕ → C.Carrier
      | .fSort, 0 => x
      | .fSort, 1 => val 1
      | .fSort, 2 => val 2
      | .gSort, 0 => val 0
      | _, _ => ⊥
    have hconcl := hr ρ fun i => by
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · dsimp only [ruleR3ary]
        rw [evalMStruct_mvar, evalMStruct_mvar]
        exact le_trans inf_le_left inf_le_left
      · dsimp only [ruleR3ary]
        rw [evalMStruct_mvar, evalMStruct_cexNegM, evalMStruct_mvar]
        exact le_trans inf_le_left inf_le_right
      · dsimp only [ruleR3ary]
        rw [evalMStruct_mvar, evalMStruct_cexNegM, evalMStruct_mvar]
        exact inf_le_right
      · exfalso; change i + 3 < 3 at hi; omega
    dsimp only [ruleR3ary] at hconcl
    rw [evalMStruct_mvar, evalMStruct_cexDivM, evalMStruct_cexDivM, evalMStruct_mvar,
      evalMStruct_mvar, evalMStruct_mvar] at hconcl
    exact (cex_div_adj C _ (val 2) (val 0)).mpr ((cex_div_adj C x (val 1) _).mpr hconcl)
  · intro hax ρ hprem
    have hp0 : ρ .fSort 0 ≤ ρ .gSort 0 := by
      simpa [ruleR3ary, evalMStruct_mvar] using hprem ⟨0, by decide⟩
    have hp1 : ρ .fSort 0 ≤ C.interp cexNegOp (fun _ => ρ .fSort 1) := by
      simpa [ruleR3ary, evalMStruct_cexNegM, evalMStruct_mvar] using hprem ⟨1, by decide⟩
    have hp2 : ρ .fSort 0 ≤ C.interp cexNegOp (fun _ => ρ .fSort 2) := by
      simpa [ruleR3ary, evalMStruct_cexNegM, evalMStruct_mvar] using hprem ⟨2, by decide⟩
    let val : Fin 3 → C.toLEAlgebra.Carrier
      | ⟨0, _⟩ => ρ .gSort 0
      | ⟨1, _⟩ => ρ .fSort 1
      | ⟨2, _⟩ => ρ .fSort 2
    have haxv := hax val
    rw [heval_lhs val, evalFormula_atom] at haxv
    have hstep := (cex_mul_mono_left C
      (cex_mul_mono_left C (le_inf (le_inf hp0 hp1) hp2) (ρ .fSort 1)) (ρ .fSort 2)).trans haxv
    dsimp only [ruleR3ary]
    rw [evalMStruct_mvar, evalMStruct_cexDivM, evalMStruct_cexDivM, evalMStruct_mvar,
      evalMStruct_mvar, evalMStruct_mvar]
    exact (cex_div_adj C (ρ .fSort 0) (ρ .fSort 1) _).mp
      ((cex_div_adj C _ (ρ .fSort 2) (ρ .gSort 0)).mp hstep)

private def cexPiForm : Formula cexProp42Sig (Fin 3) :=
  .and (.and (.atom 0) (cexNegF (.atom 1))) (cexNegF (.atom 2))

private def cexRho : (t : SortTag) → ℕ → Struct cexProp42Sig (Fin 3) t
  | .fSort, 0 => .form .fSort cexPiForm
  | .fSort, 1 => .form .fSort (.atom 1)
  | .fSort, 2 => .form .fSort (.atom 2)
  | .gSort, 0 => .form .gSort (.atom 0)
  | .fSort, _ => .topHat
  | .gSort, _ => .botCheck

private def cutFree_cast_fSort {s : SortTag} (hs : SortTag.fSort = s) (a : Fin 3) :
    CutFreeDeriv cexProp42Sig ∅ (Fin 3)
      (mkFormulaSeq (cast (congrArg (Struct cexProp42Sig (Fin 3)) hs) (.form .fSort (.atom a)))
        (.atom a)) := by
  subst hs; exact .idAtom a

private def cexPremDeriv : (i : Fin ruleR3ary.numPrem) →
    CutFreeDeriv cexProp42Sig ∅ (Fin 3) ((ruleR3ary.premises i).inst cexRho)
  | ⟨0, _⟩ => by
    have d0 : CutFreeDeriv cexProp42Sig ∅ (Fin 3)
        (.form .fSort cexPiForm, .form .gSort (.atom 0)) :=
      .andL₁ (cexNegF (.atom 2)) (.andL₁ (cexNegF (.atom 1)) (.idAtom 0))
    simpa [ruleR3ary, MSequent.inst_mk, MStruct.inst_mvar, cexRho] using d0
  | ⟨1, _⟩ => by
    have d1 : CutFreeDeriv cexProp42Sig ∅ (Fin 3)
        (.form .fSort cexPiForm, cexNegS (.form .fSort (.atom 1))) :=
      .andL₁ (cexNegF (.atom 2)) (.andL₂ (.atom 0)
        (.gL cexNegOp (fun _ => .atom 1) _ fun j =>
          cutFree_cast_fSort (cexNegArgSort j).symm 1))
    have heq : ((ruleR3ary.premises ⟨1, by decide⟩).inst cexRho) =
        (.form .fSort cexPiForm, cexNegS (.form .fSort (.atom 1))) := by
      dsimp only [ruleR3ary]
      rw [MSequent.inst_mk, MStruct.inst_mvar, cexNegM_inst, MStruct.inst_mvar]
      rfl
    exact heq ▸ d1
  | ⟨2, _⟩ => by
    have d2 : CutFreeDeriv cexProp42Sig ∅ (Fin 3)
        (.form .fSort cexPiForm, cexNegS (.form .fSort (.atom 2))) :=
      .andL₂ (.and (.atom 0) (cexNegF (.atom 1)))
        (.gL cexNegOp (fun _ => .atom 2) _ fun j =>
          cutFree_cast_fSort (cexNegArgSort j).symm 2)
    have heq : ((ruleR3ary.premises ⟨2, by decide⟩).inst cexRho) =
        (.form .fSort cexPiForm, cexNegS (.form .fSort (.atom 2))) := by
      dsimp only [ruleR3ary]
      rw [MSequent.inst_mk, MStruct.inst_mvar, cexNegM_inst, MStruct.inst_mvar]
      rfl
    exact heq ▸ d2

private theorem hasMaeharaInterpolant_mono {sig : LESig.{u}}
    {R₁ R₂ : Set (AnalyticStructuralRule sig)} (hR : R₁ ⊆ R₂) {α : Type w}
    {S : Sequent sig α} (hM : HasMaeharaInterpolant sig R₁ S) :
    HasMaeharaInterpolant sig R₂ S := by
  rw [hasMaeharaInterpolant_iff] at hM ⊢
  intro h C X hplug
  obtain ⟨γ, hγ⟩ := hM h C X hplug
  rw [isMaeharaInterpolantAt_iff] at hγ
  obtain ⟨⟨d₁⟩, ⟨d₂⟩, hp, hn⟩ := hγ
  exact ⟨γ, (isMaeharaInterpolantAt_iff ..).mpr ⟨⟨d₁.mono hR⟩, ⟨d₂.mono hR⟩, hp, hn⟩⟩

private def cexVal : Fin 3 → cexB2Alg.toLEAlgebra.Carrier
  | ⟨0, _⟩ => (true, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (false, true)

private theorem b2_inf_ne_b {x y : Bool × Bool} (hx : x ≠ (false, true))
    (hy : y ≠ (false, true)) : x ⊓ y ≠ (false, true) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem b2_inf_ne_a {x y : Bool × Bool} (hx : x ≠ (true, false))
    (hy : y ≠ (true, false)) : x ⊓ y ≠ (true, false) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem b2_sup_ne_b {x y : Bool × Bool} (hx : x ≠ (false, true))
    (hy : y ≠ (false, true)) : x ⊔ y ≠ (false, true) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem b2_sup_ne_a {x y : Bool × Bool} (hx : x ≠ (true, false))
    (hy : y ≠ (true, false)) : x ⊔ y ≠ (true, false) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem cexB2_eval_avoid (φ : Formula cexProp42Sig (Fin 3)) :
    (φ.posVars ⊆ {0} → φ.negVars ⊆ {2} →
      (evalFormula cexB2Alg.toLEAlgebra cexVal φ : Bool × Bool) ≠ (false, true)) ∧
    (φ.posVars ⊆ {2} → φ.negVars ⊆ {0} →
      (evalFormula cexB2Alg.toLEAlgebra cexVal φ : Bool × Bool) ≠ (true, false)) := by
  induction φ with
  | atom k =>
    refine ⟨fun hp _ => ?_, fun hp _ => ?_⟩
    · have hk : k = 0 := Set.mem_singleton_iff.mp (hp (by simp))
      subst hk; rw [evalFormula_atom]
      exact fun h => Bool.false_ne_true (congrArg Prod.fst h).symm
    · have hk : k = 2 := Set.mem_singleton_iff.mp (hp (by simp))
      subst hk; rw [evalFormula_atom]
      exact fun h => Bool.false_ne_true (congrArg Prod.fst h)
  | bot =>
    exact ⟨fun _ _ => by
        rw [evalFormula_bot]; exact fun h => Bool.false_ne_true (congrArg Prod.snd h),
      fun _ _ => by
        rw [evalFormula_bot]; exact fun h => Bool.false_ne_true (congrArg Prod.fst h)⟩
  | top =>
    exact ⟨fun _ _ => by
        rw [evalFormula_top]; exact fun h => Bool.false_ne_true (congrArg Prod.fst h).symm,
      fun _ _ => by
        rw [evalFormula_top]; exact fun h => Bool.false_ne_true (congrArg Prod.snd h).symm⟩
  | and φ ψ ih₁ ih₂ =>
    exact ⟨fun hp hn => by
        rw [evalFormula_and]
        change (φ.and ψ).vars .pos ⊆ {0} at hp
        change (φ.and ψ).vars .dual ⊆ {2} at hn
        rw [Formula.vars_and] at hp hn
        exact b2_inf_ne_b (ih₁.1 (Set.subset_union_left.trans hp) (Set.subset_union_left.trans hn))
          (ih₂.1 (Set.subset_union_right.trans hp) (Set.subset_union_right.trans hn)),
      fun hp hn => by
        rw [evalFormula_and]
        change (φ.and ψ).vars .pos ⊆ {2} at hp
        change (φ.and ψ).vars .dual ⊆ {0} at hn
        rw [Formula.vars_and] at hp hn
        exact b2_inf_ne_a (ih₁.2 (Set.subset_union_left.trans hp) (Set.subset_union_left.trans hn))
          (ih₂.2 (Set.subset_union_right.trans hp) (Set.subset_union_right.trans hn))⟩
  | or φ ψ ih₁ ih₂ =>
    exact ⟨fun hp hn => by
        rw [evalFormula_or]
        change (φ.or ψ).vars .pos ⊆ {0} at hp
        change (φ.or ψ).vars .dual ⊆ {2} at hn
        rw [Formula.vars_or] at hp hn
        exact b2_sup_ne_b (ih₁.1 (Set.subset_union_left.trans hp) (Set.subset_union_left.trans hn))
          (ih₂.1 (Set.subset_union_right.trans hp) (Set.subset_union_right.trans hn)),
      fun hp hn => by
        rw [evalFormula_or]
        change (φ.or ψ).vars .pos ⊆ {2} at hp
        change (φ.or ψ).vars .dual ⊆ {0} at hn
        rw [Formula.vars_or] at hp hn
        exact b2_sup_ne_a (ih₁.2 (Set.subset_union_left.trans hp) (Set.subset_union_left.trans hn))
          (ih₂.2 (Set.subset_union_right.trans hp) (Set.subset_union_right.trans hn))⟩
  | @app s o args ih =>
    cases s with
    | fSort =>
      let i1 : Fin (cexProp42Sig.arity o) := ⟨1, Nat.one_lt_two⟩
      refine ⟨fun hp hn => ?_, fun hp hn => ?_⟩
      · have hp1 : (args i1).posVars ⊆ {0} := fun a ha => by
          apply hp; change a ∈ (Formula.app o args).vars .pos; rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i1, ha⟩
        have hn1 : (args i1).negVars ⊆ {2} := fun a ha => by
          apply hn; change a ∈ (Formula.app o args).vars .dual
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i1, ha⟩
        have h1 := (ih i1).1 hp1 hn1
        rw [evalFormula_app]
        by_cases hcond :
            (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) : Bool × Bool).1 =
              true
        · change (if (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) :
              Bool × Bool).1
            then evalFormula cexB2Alg.toLEAlgebra cexVal (args i1)
            else (false, false)) ≠ ((false, true) : cexB2Alg.toLEAlgebra.Carrier)
          simp only [hcond, ↓reduceIte]; exact h1
        · change (if (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) :
              Bool × Bool).1
            then evalFormula cexB2Alg.toLEAlgebra cexVal (args i1)
            else (false, false)) ≠ ((false, true) : cexB2Alg.toLEAlgebra.Carrier)
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact fun h => Bool.false_ne_true (congrArg Prod.snd h)
      · have hp1 : (args i1).posVars ⊆ {2} := fun a ha => by
          apply hp; change a ∈ (Formula.app o args).vars .pos; rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i1, ha⟩
        have hn1 : (args i1).negVars ⊆ {0} := fun a ha => by
          apply hn; change a ∈ (Formula.app o args).vars .dual
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i1, ha⟩
        have h1 := (ih i1).2 hp1 hn1
        rw [evalFormula_app]
        by_cases hcond :
            (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) : Bool × Bool).1 =
              true
        · change (if (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) :
              Bool × Bool).1
            then evalFormula cexB2Alg.toLEAlgebra cexVal (args i1)
            else (false, false)) ≠ ((true, false) : cexB2Alg.toLEAlgebra.Carrier)
          simp only [hcond, ↓reduceIte]; exact h1
        · change (if (evalFormula cexB2Alg.toLEAlgebra cexVal (args ⟨0, Nat.zero_lt_two⟩) :
              Bool × Bool).1
            then evalFormula cexB2Alg.toLEAlgebra cexVal (args i1)
            else (false, false)) ≠ ((true, false) : cexB2Alg.toLEAlgebra.Carrier)
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact fun h => Bool.false_ne_true (congrArg Prod.fst h)
    | gSort =>
      let i0 : Fin (cexProp42Sig.arity o) := ⟨0, Nat.zero_lt_one⟩
      have hevalG : ∀ (args' : Fin (cexProp42Sig.arity o) → Formula cexProp42Sig (Fin 3)),
          (evalFormula cexB2Alg.toLEAlgebra cexVal (.app o args') : cexB2Alg.toLEAlgebra.Carrier) =
            (b2NegFn (evalFormula cexB2Alg.toLEAlgebra cexVal (args' i0) : Bool × Bool) :
              cexB2Alg.toLEAlgebra.Carrier) := fun args' => by
        rw [evalFormula_app]; rfl
      refine ⟨fun hp hn => ?_, fun hp hn => ?_⟩
      · have hp0 : (args i0).posVars ⊆ {2} := fun a ha => by
          apply hn; change a ∈ (Formula.app o args).vars .dual
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i0, ha⟩
        have hn0 : (args i0).negVars ⊆ {0} := fun a ha => by
          apply hp; change a ∈ (Formula.app o args).vars .pos
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i0, ha⟩
        have h0 := (ih i0).2 hp0 hn0
        rw [hevalG args]
        rcases e0 : (evalFormula cexB2Alg.toLEAlgebra cexVal (args i0) : Bool × Bool) with ⟨a0, b0⟩
        change (evalFormula cexB2Alg.toLEAlgebra cexVal (args i0) : Bool × Bool) ≠
          (true, false) at h0
        change (b2NegFn (a0, b0) : Bool × Bool) ≠ (false, true)
        rw [e0] at h0; cases a0 <;> cases b0 <;> simp_all [b2NegFn]
      · have hp0 : (args i0).posVars ⊆ {0} := fun a ha => by
          apply hn; change a ∈ (Formula.app o args).vars .dual
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i0, ha⟩
        have hn0 : (args i0).negVars ⊆ {2} := fun a ha => by
          apply hp; change a ∈ (Formula.app o args).vars .pos
          rw [Formula.vars_app, Set.mem_iUnion]
          exact ⟨i0, ha⟩
        have h0 := (ih i0).1 hp0 hn0
        rw [hevalG args]
        rcases e0 : (evalFormula cexB2Alg.toLEAlgebra cexVal (args i0) : Bool × Bool) with ⟨a0, b0⟩
        change (evalFormula cexB2Alg.toLEAlgebra cexVal (args i0) : Bool × Bool) ≠
          (false, true) at h0
        change (b2NegFn (a0, b0) : Bool × Bool) ≠ (true, false)
        rw [e0] at h0; cases a0 <;> cases b0 <;> simp_all [b2NegFn]

private def cexDivSArgs (M : Struct cexProp42Sig (Fin 3) .gSort)
    (N : Struct cexProp42Sig (Fin 3) .fSort) :
    (i : Fin cexDivSO.arity) → Struct cexProp42Sig (Fin 3) (SortTag.gSort.act (cexDivSO.ot i))
  | ⟨0, _⟩ => M
  | ⟨1, _⟩ => N

private def cexDivS (M : Struct cexProp42Sig (Fin 3) .gSort)
    (N : Struct cexProp42Sig (Fin 3) .fSort) : Struct cexProp42Sig (Fin 3) .gSort :=
  .op cexDivSO (cexDivSArgs M N)

private abbrev cexDivK0 : Fin cexDivSO.arity := ⟨0, Nat.zero_lt_two⟩

private abbrev cexDivCtxRest :
    (i : Fin cexDivSO.arity) → i ≠ cexDivK0 →
      Struct cexProp42Sig (Fin 3) (SortTag.gSort.act (cexDivSO.ot i))
  | ⟨0, _⟩, hi => absurd rfl hi
  | ⟨1, _⟩, _ => .form .fSort (.atom 1)

private theorem cexDivHoleSort :
    SortTag.gSort = SortTag.gSort.act (cexDivSO.ot cexDivK0) := rfl

private theorem cexDivM_inst (ρ : (t : SortTag) → ℕ → Struct cexProp42Sig (Fin 3) t)
    (M : MStruct cexProp42Sig .gSort) (N : MStruct cexProp42Sig .fSort) :
    (cexDivM M N).inst ρ = cexDivS (M.inst ρ) (N.inst ρ) := by
  rw [cexDivM, MStruct.inst_op, cexDivS]
  congr 1; funext i
  rcases i with ⟨_ | _ | i, hi⟩
  · rfl
  · rfl
  · exfalso; change i + 2 < 2 at hi; omega

private theorem evalStruct_cexDivS (val : Fin 3 → cexB2Alg.Carrier)
    (M : Struct cexProp42Sig (Fin 3) .gSort) (N : Struct cexProp42Sig (Fin 3) .fSort) :
    (evalStruct cexB2Alg val (cexDivS M N) : Bool × Bool) =
      if ((evalStruct cexB2Alg val N : Bool × Bool).1 ≤
          (evalStruct cexB2Alg val M : Bool × Bool).1 ∧
          (evalStruct cexB2Alg val N : Bool × Bool).2 ≤
          (evalStruct cexB2Alg val M : Bool × Bool).2)
      then ((true, true) : Bool × Bool) else (false, true) := by
  rw [cexDivS, evalStruct_op]
  have hinterp : cexB2Alg.interpStructOp cexDivSO
      (fun i => evalStruct cexB2Alg val (cexDivSArgs M N i)) =
      cexB2Alg.resOp (s := .fSort) cexMulOp (0 : Fin 2)
        (fun i => evalStruct cexB2Alg val (cexDivSArgs M N i))
        (evalStruct cexB2Alg val (cexDivSArgs M N ⟨0, Nat.zero_lt_two⟩)) :=
    CompleteLEAlgebra.interpStructOp_res cexB2Alg cexMulOp (0 : Fin 2) rfl _
  rw [hinterp]
  exact cexB2Alg_resOp_mul_zero
    (fun i => evalStruct cexB2Alg val (cexDivSArgs M N i))
    (evalStruct cexB2Alg val (cexDivSArgs M N ⟨0, Nat.zero_lt_two⟩))

private theorem cexConcl_not_hasMaehara :
    ¬ HasMaeharaInterpolant cexProp42Sig {ruleR3ary} (ruleR3ary.concl.inst cexRho) := by
  classical
  rw [hasMaeharaInterpolant_iff]
  intro hM
  let X : Struct cexProp42Sig (Fin 3) .gSort :=
    cexDivS (.form .gSort (.atom 0)) (.form .fSort (.atom 2))
  let holeC : Ctx cexProp42Sig (Fin 3) .gSort (SortTag.gSort.act (cexDivSO.ot cexDivK0)) :=
    cast (congrArg (Ctx cexProp42Sig (Fin 3) .gSort) cexDivHoleSort) .hole
  let c : Ctx cexProp42Sig (Fin 3) .gSort .gSort := .op cexDivSO cexDivK0 cexDivCtxRest holeC
  let C : SeqCtx cexProp42Sig (Fin 3) .gSort := .right (.form .fSort cexPiForm) c
  have hholePlug : ∀ Z : Struct cexProp42Sig (Fin 3) .gSort,
      holeC.plug Z = cast (congrArg (Struct cexProp42Sig (Fin 3)) cexDivHoleSort) Z := fun Z => by
    have hp : ∀ (t : SortTag) (ht : SortTag.gSort = t) (Z' : Struct cexProp42Sig (Fin 3) .gSort),
        (cast (congrArg (Ctx cexProp42Sig (Fin 3) .gSort) ht) Ctx.hole).plug Z' =
          cast (congrArg (Struct cexProp42Sig (Fin 3)) ht) Z' := by
      intro t ht Z'; subst ht; exact Ctx.plug_hole Z'
    exact hp _ cexDivHoleSort Z
  have hcPlug : ∀ Z : Struct cexProp42Sig (Fin 3) .gSort,
      c.plug Z = cexDivS Z (.form .fSort (.atom 1)) := fun Z => by
    dsimp only [c]; rw [Ctx.plug_op, cexDivS]
    congr 1; funext i
    rcases i with ⟨_ | _ | i, hi⟩
    · have h0 : (⟨0, hi⟩ : Fin cexDivSO.arity) = cexDivK0 := rfl
      simp only [h0, ↓reduceDIte, hholePlug]; rfl
    · have h1 : (⟨1, hi⟩ : Fin cexDivSO.arity) ≠ cexDivK0 :=
        fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero 0)
      simp only [h1, ↓reduceDIte]; rfl
    · exfalso; change i + 2 < 2 at hi; omega
  have hplug : C.plug X = ruleR3ary.concl.inst cexRho := by
    dsimp only [C, ruleR3ary]
    rw [SeqCtx.plug_right, hcPlug, MSequent.inst_mk, MStruct.inst_mvar, cexDivM_inst,
      cexDivM_inst, MStruct.inst_mvar, MStruct.inst_mvar, MStruct.inst_mvar]
    rfl
  obtain ⟨γ, hγ⟩ := hM .gSort C X hplug
  rw [isMaeharaInterpolantAt_iff] at hγ
  obtain ⟨hLeft, hCtx, hpos, hneg⟩ := hγ
  have hvalidR : ValidRuleSet cexB2Alg {ruleR3ary} := by
    rw [validRuleSet_iff]; intro r hr; rw [Set.mem_singleton_iff.mp hr]
    exact validRule_cexB2Alg_ruleR3ary
  let valC : Fin 3 → cexB2Alg.Carrier := fun i => cexVal i
  have hvalEq : valC = (cexVal : Fin 3 → cexB2Alg.toLEAlgebra.Carrier) := rfl
  have hle1 : (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool) ≤ (false, true) := by
    have hs := (validSequent_iff.mp (provable_sound hLeft cexB2Alg hvalidR)) valC
    have hX : (evalStruct cexB2Alg valC X : Bool × Bool) = (false, true) := by
      dsimp only [X]
      rw [evalStruct_cexDivS, evalStruct_form, evalStruct_form, hvalEq,
        evalFormula_atom, evalFormula_atom]
      have hv0 : (cexVal 0 : Bool × Bool) = (true, false) := rfl
      have hv2 : (cexVal 2 : Bool × Bool) = (false, true) := rfl
      have hnot : ¬ ((cexVal 2 : Bool × Bool).1 ≤ (cexVal 0 : Bool × Bool).1 ∧
          (cexVal 2 : Bool × Bool).2 ≤ (cexVal 0 : Bool × Bool).2) := by
        rw [hv0, hv2]; intro h; exact absurd h.2 (by decide)
      simp only [hnot, ↓reduceIte]; rfl
    have hmk : mkFormulaSeq X γ = (.form .fSort γ, X) := rfl
    rw [hmk, evalStruct_form] at hs
    exact le_trans hs (le_of_eq hX)
  have hle2 : (false, true) ≤ (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool) := by
    have hs := (validSequent_iff.mp (provable_sound hCtx cexB2Alg hvalidR)) valC
    have hPi : (evalStruct cexB2Alg valC (.form .fSort cexPiForm) : Bool × Bool) =
        (true, false) := by
      rw [evalStruct_form, hvalEq]
      dsimp only [cexPiForm]
      rw [evalFormula_and, evalFormula_and, evalFormula_atom,
        evalFormula_cexNegF cexB2Alg cexVal (.atom 1),
        evalFormula_cexNegF cexB2Alg cexVal (.atom 2),
        evalFormula_atom, evalFormula_atom]
      have hv0 : (cexVal 0 : Bool × Bool) = (true, false) := rfl
      have hv1 : (cexVal 1 : Bool × Bool) = (false, true) := rfl
      have hv2 : (cexVal 2 : Bool × Bool) = (false, true) := rfl
      change (((cexVal 0 ⊓ b2NegFn (cexVal 1)) ⊓ b2NegFn (cexVal 2)) : Bool × Bool) =
        (true, false)
      rw [hv0, hv1, hv2]; rfl
    have hR : (evalStruct cexB2Alg valC (c.plug (.form .gSort γ)) : Bool × Bool) =
        if (false ≤ (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).1 ∧
            true ≤ (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).2)
        then (true, true) else (false, true) := by
      rw [hcPlug, evalStruct_cexDivS, evalStruct_form, evalStruct_form, hvalEq, evalFormula_atom]
      have hv1 : (cexVal 1 : Bool × Bool) = (false, true) := rfl
      change (if ((cexVal 1 : Bool × Bool).1 ≤
          (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).1 ∧
          (cexVal 1 : Bool × Bool).2 ≤
          (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).2)
        then ((true, true) : Bool × Bool) else (false, true)) = _
      rw [hv1]
    rw [SeqCtx.plug_right] at hs
    have hs' : (evalStruct cexB2Alg valC (.form .fSort cexPiForm) : Bool × Bool) ≤
        (evalStruct cexB2Alg valC (c.plug (.form .gSort γ)) : Bool × Bool) := hs
    rw [hPi, hR] at hs'
    by_contra hnot
    have hnot' : ¬ (false ≤ (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).1 ∧
        true ≤ (evalFormula cexB2Alg.toLEAlgebra cexVal γ : Bool × Bool).2) :=
      fun ⟨h1, h2⟩ => hnot ⟨h1, h2⟩
    simp only [hnot', ↓reduceIte] at hs'
    exact absurd (hs'.1 rfl) (by intro h; cases h)
  have hXpos : X.posVars ⊆ {0} := by
    intro a ha
    change a ∈ X.vars .pos at ha
    dsimp only [X, cexDivS] at ha
    rw [Struct.vars_op, Set.mem_iUnion] at ha
    rcases ha with ⟨i, hi⟩; fin_cases i
    · change a ∈ (Struct.form .gSort (.atom (0 : Fin 3))).vars .pos at hi
      simpa using hi
    · change a ∈ (Struct.form .fSort (.atom (2 : Fin 3))).vars .dual at hi
      simp at hi
  have hXneg : X.negVars ⊆ {2} := by
    intro a ha
    change a ∈ X.vars .dual at ha
    dsimp only [X, cexDivS] at ha
    rw [Struct.vars_op, Set.mem_iUnion] at ha
    rcases ha with ⟨i, hi⟩; fin_cases i
    · change a ∈ (Struct.form .gSort (.atom (0 : Fin 3))).vars .dual at hi
      simp at hi
    · change a ∈ (Struct.form .fSort (.atom (2 : Fin 3))).vars .pos at hi
      simpa using hi
  exact (cexB2_eval_avoid γ).1 (hpos.trans (Set.inter_subset_left.trans hXpos))
    (hneg.trans (Set.inter_subset_left.trans hXneg)) (le_antisymm hle1 hle2)

/-- Counterexample to the literal interpolation-safe preservation statement without `AllPrimConcl`
(or passing to `sig.star`): there exists an LE-signature and an interpolation-safe analytic
structural rule `r` that does not preserve `HasMaeharaInterpolant` in $\mathcal{L}_{\mathrm{LE}}$,
so $\mathbf{D.LE} + \{r\}$ does not satisfy the local Maehara interpolation property. -/
theorem counterexample_proposition_4_2_without_allPrimConcl :
    ∃ (sig : LESig.{0}) (r : AnalyticStructuralRule sig),
      IsInterpolationSafeRule r ∧
      ¬ PreservesAnalyticRule r (HasMaeharaInterpolant sig {r} (α := Fin 3)) ∧
      ¬ HasLocalMaeharaProp sig {r} (Fin 3) := by
  have hprems : ∀ i : Fin ruleR3ary.numPrem,
      HasMaeharaInterpolant cexProp42Sig {ruleR3ary} ((ruleR3ary.premises i).inst cexRho) :=
    fun i => hasMaeharaInterpolant_mono (Set.empty_subset _)
      (corollary_3_8_local_interpolation ⟨cexPremDeriv i⟩)
  refine ⟨cexProp42Sig, ruleR3ary, isInterpolationSafe_ruleR3ary,
    fun hpres => cexConcl_not_hasMaehara ((preservesAnalyticRule_iff ..).mp hpres cexRho hprems),
    fun hloc => cexConcl_not_hasMaehara
      ((preservesAnalyticRule_iff ..).mp
        (((hasLocalMaeharaProp_iff _ _ _).mp hloc).rule ruleR3ary (Set.mem_singleton _))
        cexRho hprems)⟩

/-- Counterexample to the literal Maehara interpolation theorem for interpolation-safe extensions
without `AllPrimConcl` (or passing to `sig.star`): there exists an LE-signature, an
interpolation-safe analytic structural rule `r`, and a sequent `S` provable in
$\mathbf{D.LE} + \{r\}$ that admits no Maehara interpolant in $\mathcal{L}_{\mathrm{LE}}$. -/
theorem counterexample_theorem_4_3_without_allPrimConcl :
    ∃ (sig : LESig.{0}) (r : AnalyticStructuralRule sig) (S : Sequent sig (Fin 3)),
      IsInterpolationSafeRule r ∧
      Provable sig {r} (Fin 3) S ∧
      ¬ HasMaeharaInterpolant sig {r} S :=
  ⟨cexProp42Sig, ruleR3ary, ruleR3ary.concl.inst cexRho, isInterpolationSafe_ruleR3ary,
    ⟨(CutFreeDeriv.rule ruleR3ary (Set.mem_singleton _) cexRho
      (fun i => (cexPremDeriv i).mono (Set.empty_subset _))).toDisplayDeriv⟩,
    cexConcl_not_hasMaehara⟩

end Prop42Counterexample

/-! ### Part B: Single-Coordinate Primitive-Residual Counterexample to Lemma 2.5 -/

section SingleCoordPrimResCounterexample

private inductive SinglePrimOp : Type 0 | base | res deriving DecidableEq

private def cexSinglePrimSig : LESig.{0} where
  Op _ := SinglePrimOp
  arity _ := 2
  ot {_} o i := match o, i with | .base, _ => .pos | .res, ⟨0, _⟩ => .dual | .res, ⟨1, _⟩ => .pos
  primRes {_} o k := match o, k with
    | .base, ⟨0, _⟩ => none | .base, ⟨1, _⟩ => some .res
    | .res, ⟨0, _⟩ => none | .res, ⟨1, _⟩ => some .base
  primRes_arity _ _ _ _ := rfl
  primRes_ot o k o' h j := by cases o <;> fin_cases k <;> cases h <;> fin_cases j <;> rfl
  primRes_symm {s} o k o' h := by cases s <;> cases o <;> fin_cases k <;> cases h <;> rfl

private abbrev spBase : SinglePrimOp := .base
private abbrev spRes : SinglePrimOp := .res
private abbrev spK0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
private abbrev spK1 : Fin 2 := ⟨1, Nat.one_lt_two⟩

private def spResBaseArgs : (s : SortTag) →
    Struct cexSinglePrimSig ℕ s.flip → Struct cexSinglePrimSig ℕ s → (i : Fin 2) →
      Struct cexSinglePrimSig ℕ (s.flip.act
        ((StructOp.res (sig := cexSinglePrimSig) (s := s) spBase spK0 rfl).ot i))
  | .fSort, W, _, ⟨0, _⟩ => W | .fSort, _, b, ⟨1, _⟩ => b
  | .gSort, U, _, ⟨0, _⟩ => U | .gSort, _, d, ⟨1, _⟩ => d

private def spResBase (s : SortTag) (W : Struct cexSinglePrimSig ℕ s.flip)
    (b : Struct cexSinglePrimSig ℕ s) : Struct cexSinglePrimSig ℕ s.flip :=
  .op (StructOp.res (sig := cexSinglePrimSig) (s := s) spBase spK0 rfl) (spResBaseArgs s W b)

private def spResResArgs : (s : SortTag) →
    Struct cexSinglePrimSig ℕ s.flip → Struct cexSinglePrimSig ℕ s → (i : Fin 2) →
      Struct cexSinglePrimSig ℕ ((OrderType.resSort s .dual).act
        ((StructOp.res (sig := cexSinglePrimSig) (s := s) spRes spK0 rfl).ot i))
  | .fSort, d, _, ⟨0, _⟩ => d | .fSort, _, U, ⟨1, _⟩ => U
  | .gSort, b, _, ⟨0, _⟩ => b | .gSort, _, W, ⟨1, _⟩ => W

private def spResRes : (s : SortTag) →
    Struct cexSinglePrimSig ℕ s.flip → Struct cexSinglePrimSig ℕ s → Struct cexSinglePrimSig ℕ s
  | .fSort, d, U => .op (StructOp.res (sig := cexSinglePrimSig) (s := .fSort) spRes spK0 rfl)
    (spResResArgs .fSort d U)
  | .gSort, b, W => .op (StructOp.res (sig := cexSinglePrimSig) (s := .gSort) spRes spK0 rfl)
    (spResResArgs .gSort b W)

private def spPrimBaseArgs (s : SortTag) (a b : Struct cexSinglePrimSig ℕ s) : (i : Fin 2) →
    Struct cexSinglePrimSig ℕ (s.act (cexSinglePrimSig.ot (s := s) spBase i))
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b

private def spPrimResArgs : (s : SortTag) →
    Struct cexSinglePrimSig ℕ s.flip → Struct cexSinglePrimSig ℕ s → (i : Fin 2) →
      Struct cexSinglePrimSig ℕ (s.act (cexSinglePrimSig.ot (s := s) spRes i))
  | .fSort, a, _, ⟨0, _⟩ => a | .fSort, _, W, ⟨1, _⟩ => W
  | .gSort, a, _, ⟨0, _⟩ => a | .gSort, _, W, ⟨1, _⟩ => W

private theorem sp_resStructOp_k0_eq {s : SortTag} (o : cexSinglePrimSig.Op s)
    (hnone : cexSinglePrimSig.primRes o spK0 = none)
    (args : (i : Fin 2) → Struct cexSinglePrimSig ℕ (s.act (cexSinglePrimSig.ot o i)))
    (Y : Struct cexSinglePrimSig ℕ s.flip)
    (args' : (j : Fin 2) → Struct cexSinglePrimSig ℕ
      ((OrderType.resSort s (cexSinglePrimSig.ot o spK0)).act
        ((StructOp.res (sig := cexSinglePrimSig) (s := s) o spK0 hnone).ot j)))
    (h0 : HEq Y (args' spK0)) (h1 : HEq (args spK1) (args' spK1)) :
    Struct.op (cexSinglePrimSig.resStructOp o spK0) (resArgs o spK0 args Y) =
      .op (StructOp.res (sig := cexSinglePrimSig) (s := s) o spK0 hnone) args' := by
  refine Struct.op_congr (cexSinglePrimSig.resStructOp_of_none o spK0 hnone) fun i j hij => ?_
  rcases j with ⟨_ | _ | j, hj⟩
  · exact (resArgs_heq_self o spK0 args Y i hij).trans h0
  · exact ((resArgs_heq_ne o spK0 args Y i (fun h => by dsimp at hij h; omega)).trans
      (by rw [show i.cast (cexSinglePrimSig.resStructOp_arity o spK0) = spK1 from
        Fin.ext hij])).trans h1
  · exfalso; change j + 2 < 2 at hj; omega

private theorem sp_resStructOp_k1_eq {s : SortTag} (o : cexSinglePrimSig.Op s)
    {o' : cexSinglePrimSig.Op (OrderType.resSort s (cexSinglePrimSig.ot o spK1))}
    (hsome : cexSinglePrimSig.primRes o spK1 = some o')
    (args : (i : Fin 2) → Struct cexSinglePrimSig ℕ (s.act (cexSinglePrimSig.ot o i)))
    (Y : Struct cexSinglePrimSig ℕ s.flip)
    (args' : (j : Fin 2) → Struct cexSinglePrimSig ℕ
      ((OrderType.resSort s (cexSinglePrimSig.ot o spK1)).act (cexSinglePrimSig.ot o' j)))
    (h0 : HEq (args spK0) (args' spK0)) (h1 : HEq Y (args' spK1)) :
    Struct.op (cexSinglePrimSig.resStructOp o spK1) (resArgs o spK1 args Y) =
      .op (.prim o') args' := by
  refine Struct.op_congr (cexSinglePrimSig.resStructOp_of_some o spK1 hsome) fun i j hij => ?_
  rcases j with ⟨_ | _ | j, hj⟩
  · exact ((resArgs_heq_ne o spK1 args Y i (fun h => by dsimp at hij h; omega)).trans
      (by rw [show i.cast (cexSinglePrimSig.resStructOp_arity o spK1) = spK0 from
        Fin.ext hij])).trans h0
  · exact (resArgs_heq_self o spK1 args Y i hij).trans h1
  · exfalso; change j + 2 < 2 at hj; omega

private theorem sp_display_fSort (a b : Struct cexSinglePrimSig ℕ .fSort)
    (W : Struct cexSinglePrimSig ℕ .gSort) :
    DisplayEquiv cexSinglePrimSig ℕ (a, spResBase .fSort W b) (a, spResRes .gSort b W) :=
  let h1 := sp_resStructOp_k0_eq spBase rfl (spPrimBaseArgs .fSort a b) W
    (spResBaseArgs .fSort W b) HEq.rfl HEq.rfl
  let h2 := sp_resStructOp_k1_eq spBase rfl (spPrimBaseArgs .fSort a b) W
    (spPrimResArgs .gSort a W) HEq.rfl HEq.rfl
  let h3 : _ = spResRes .gSort b W := sp_resStructOp_k0_eq spRes rfl
    (spPrimResArgs .gSort a W) b (spResResArgs .gSort b W) HEq.rfl HEq.rfl
  (DisplayEquiv.single (h1 ▸ (DisplayStep.bwd (sig := cexSinglePrimSig) (s := .fSort)
    spBase spK0 (spPrimBaseArgs .fSort a b) W : DisplayStep cexSinglePrimSig ℕ (a, _) _))).trans
    ((DisplayEquiv.single (h2 ▸ (DisplayStep.fwd (sig := cexSinglePrimSig) (s := .fSort)
      spBase spK1 (spPrimBaseArgs .fSort a b) W : DisplayStep cexSinglePrimSig ℕ _ (b, _)))).trans
      (DisplayEquiv.single (h3 ▸ (DisplayStep.fwd (sig := cexSinglePrimSig) (s := .gSort)
        spRes spK0 (spPrimResArgs .gSort a W) b : DisplayStep cexSinglePrimSig ℕ _ (a, _)))))

private theorem sp_display_gSort (U : Struct cexSinglePrimSig ℕ .fSort)
    (c d : Struct cexSinglePrimSig ℕ .gSort) :
    DisplayEquiv cexSinglePrimSig ℕ (spResBase .gSort U d, c) (spResRes .fSort d U, c) :=
  let h1 := sp_resStructOp_k0_eq spBase rfl (spPrimBaseArgs .gSort c d) U
    (spResBaseArgs .gSort U d) HEq.rfl HEq.rfl
  let h2 := sp_resStructOp_k1_eq spBase rfl (spPrimBaseArgs .gSort c d) U
    (spPrimResArgs .fSort c U) HEq.rfl HEq.rfl
  let h3 : _ = spResRes .fSort d U := sp_resStructOp_k0_eq spRes rfl
    (spPrimResArgs .fSort c U) d (spResResArgs .fSort d U) HEq.rfl HEq.rfl
  (DisplayEquiv.single (h1 ▸ (DisplayStep.bwd (sig := cexSinglePrimSig) (s := .gSort)
    spBase spK0 (spPrimBaseArgs .gSort c d) U : DisplayStep cexSinglePrimSig ℕ (_, c) _))).trans
    ((DisplayEquiv.single (h2 ▸ (DisplayStep.fwd (sig := cexSinglePrimSig) (s := .gSort)
      spBase spK1 (spPrimBaseArgs .gSort c d) U : DisplayStep cexSinglePrimSig ℕ _ (_, d)))).trans
      (DisplayEquiv.single (h3 ▸ (DisplayStep.fwd (sig := cexSinglePrimSig) (s := .fSort)
        spRes spK0 (spPrimResArgs .fSort c U) d : DisplayStep cexSinglePrimSig ℕ _ (_, c)))))

private theorem sp_op_inj_heq {s : SortTag} {o₁ o₂ : StructOp cexSinglePrimSig s}
    {a₁ : (i : Fin o₁.arity) → Struct cexSinglePrimSig ℕ (s.act (o₁.ot i))}
    {a₂ : (i : Fin o₂.arity) → Struct cexSinglePrimSig ℕ (s.act (o₂.ot i))}
    (h : Struct.op o₁ a₁ = Struct.op o₂ a₂) : o₁ = o₂ ∧
      ∀ (i : Fin o₁.arity) (j : Fin o₂.arity), i.val = j.val → HEq (a₁ i) (a₂ j) := by
  cases h; exact ⟨rfl, fun i j hij => by cases Fin.ext hij; rfl⟩

private theorem sp_not_ctx_plug_form {h s₁ : SortTag} (c : Ctx cexSinglePrimSig ℕ h s₁)
    (X : Struct cexSinglePrimSig ℕ h) (hX : ∀ A, X ≠ .form h A)
    (A : Formula cexSinglePrimSig ℕ) : c.plug X ≠ .form s₁ A := by
  cases c with | hole => rw [Ctx.plug_hole]; exact hX A | op _ _ _ _ => simp [Ctx.plug_op]

private theorem sp_not_ctx_plug_resBase {h s : SortTag} (c : Ctx cexSinglePrimSig ℕ h s.flip)
    (X : Struct cexSinglePrimSig ℕ h) (hX : ∀ A, X ≠ .form h A)
    (hNotBase : ∀ (hs : h = s.flip) (u : Struct cexSinglePrimSig ℕ s.flip)
      (v : Struct cexSinglePrimSig ℕ s), hs ▸ X ≠ spResBase s u v)
    (m n : ℕ) : c.plug X ≠ spResBase s (.form s.flip (.atom m)) (.form s (.atom n)) := by
  cases c with
  | hole => rw [Ctx.plug_hole]; exact hNotBase rfl _ _
  | op o k rest sub =>
    intro heq; rw [Ctx.plug_op] at heq; dsimp only [spResBase] at heq
    obtain ⟨ho, ha⟩ := sp_op_inj_heq heq; cases ho
    have hk := eq_of_heq (ha k k rfl); dsimp only at hk
    split_ifs at hk with hkk
    · cases s <;> fin_cases k <;> exact sp_not_ctx_plug_form sub X hX _ hk
    · exact absurd rfl hkk

private theorem spResRes_ne_form (s' : SortTag) (u' : Struct cexSinglePrimSig ℕ s'.flip)
    (v' : Struct cexSinglePrimSig ℕ s') (A : Formula cexSinglePrimSig ℕ) :
    spResRes s' u' v' ≠ .form s' A := by cases s' <;> exact fun h => by cases h

private theorem spResRes_ne_resBase (s' s : SortTag) (hs : s' = s.flip)
    (u' : Struct cexSinglePrimSig ℕ s'.flip) (v' : Struct cexSinglePrimSig ℕ s')
    (u : Struct cexSinglePrimSig ℕ s.flip) (v : Struct cexSinglePrimSig ℕ s) :
    hs ▸ spResRes s' u' v' ≠ spResBase s u v := by
  cases s' <;> cases s <;> cases hs <;> exact fun h => by cases h

private theorem sp_not_isSubstruct {h : SortTag} (X : Struct cexSinglePrimSig ℕ h)
    (hX : ∀ A, X ≠ .form h A)
    (hG : ∀ (hs : h = SortTag.gSort.flip) (u : Struct cexSinglePrimSig ℕ SortTag.gSort.flip)
      (v : Struct cexSinglePrimSig ℕ .gSort), hs ▸ X ≠ spResBase .gSort u v)
    (hD : ∀ (hs : h = SortTag.fSort.flip) (u : Struct cexSinglePrimSig ℕ SortTag.fSort.flip)
      (v : Struct cexSinglePrimSig ℕ .fSort), hs ▸ X ≠ spResBase .fSort u v) :
    ¬ IsSubstruct (spResBase .gSort (.form .fSort (.atom 0)) (.form .gSort (.atom 1)),
      spResBase .fSort (.form .gSort (.atom 2)) (.form .fSort (.atom 3))) X := by
  rw [isSubstruct_iff]; rintro ⟨C, hC⟩
  cases C with
  | left c _ =>
    rw [SeqCtx.plug_left] at hC; exact sp_not_ctx_plug_resBase c X hX hG 0 1 (Prod.mk.inj hC).1
  | right _ c =>
    rw [SeqCtx.plug_right] at hC; exact sp_not_ctx_plug_resBase c X hX hD 2 3 (Prod.mk.inj hC).2

end SingleCoordPrimResCounterexample

/-- Even when every primitive connective carries at most one primitive residual and the
primitive-residuation graph is completely acyclic (two disjoint Heyting-like binary pairs),
Lemma 2.5 (`lem:four_possible_decompositions`, `main.tex:643`) still fails: there exist
display-equivalent sequents `(Γ, Δ) ≡_D (Γ', Δ')` such that neither `Γ'` nor `Δ'` occurs as a
substructure of `(Γ, Δ)`. -/
theorem counterexample_lemma_2_5_single_coord_primRes :
    ∃ (sig : LESig.{0}) (Γ Γ' : Struct sig ℕ .fSort) (Δ Δ' : Struct sig ℕ .gSort),
      (∀ {s : SortTag} (o : sig.Op s) (k₁ k₂ : Fin (sig.arity o)),
        k₁ ≠ k₂ → sig.primRes o k₁ = none ∨ sig.primRes o k₂ = none) ∧
      DisplayEquiv sig ℕ (Γ, Δ) (Γ', Δ') ∧
      ¬ IsSubstruct (Γ, Δ) Γ' ∧
      ¬ IsSubstruct (Γ, Δ) Δ' := by
  let Γ := spResBase .gSort (.form .fSort (.atom 0)) (.form .gSort (.atom 1))
  let Γ' := spResRes .fSort (.form .gSort (.atom 1)) (.form .fSort (.atom 0))
  let Δ := spResBase .fSort (.form .gSort (.atom 2)) (.form .fSort (.atom 3))
  let Δ' := spResRes .gSort (.form .fSort (.atom 3)) (.form .gSort (.atom 2))
  refine ⟨cexSinglePrimSig, Γ, Γ', Δ, Δ', ?_, ?_, ?_, ?_⟩
  · intro s o k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact absurd rfl hne | (left; cases o <;> rfl) | (right; cases o <;> rfl)
  · exact (sp_display_gSort (.form .fSort (.atom 0)) Δ (.form .gSort (.atom 1))).trans
      (sp_display_fSort Γ' (.form .fSort (.atom 3)) (.form .gSort (.atom 2)))
  · exact sp_not_isSubstruct Γ' (spResRes_ne_form .fSort _ _)
      (fun hs => spResRes_ne_resBase .fSort .gSort hs _ _)
      (fun hs => spResRes_ne_resBase .fSort .fSort hs _ _)
  · exact sp_not_isSubstruct Δ' (spResRes_ne_form .gSort _ _)
      (fun hs => spResRes_ne_resBase .gSort .gSort hs _ _)
      (fun hs => spResRes_ne_resBase .gSort .fSort hs _ _)

/-! ### Part C: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- The basic modal signature `modalSig` satisfies `NoMultiCoordPrimRes`. -/
theorem witness_noMultiCoordPrimRes_modalSig : NoMultiCoordPrimRes modalSig :=
  noMultiCoordPrimRes_of_noPrimRes fun _ _ => rfl

/-- The binary signature `cexProp42Sig` (having a binary $\mathcal{F}$-connective $\otimes$ and no
primitive residuals) satisfies `NoMultiCoordPrimRes` non-vacuously. -/
theorem witness_noMultiCoordPrimRes_binary :
    NoMultiCoordPrimRes cexProp42Sig ∧
    ∃ o : cexProp42Sig.Op .fSort, cexProp42Sig.arity o = 2 :=
  ⟨noMultiCoordPrimRes_of_noPrimRes fun _ _ => rfl, ⟨.mul, rfl⟩⟩

/-- Non-trivial display-equivalent sequents `◇̂ p ⊢ q` and `p ⊢ ■̌ q` over `modalSig` and `Fin 2`,
jointly satisfying all hypotheses of the converse display decomposition and the Maehara–Lyndon
display equivalence theorem. -/
theorem witness_displayEquiv_lemma_2_5 :
    ∃ (Γ Γ' : Struct modalSig (Fin 2) .fSort) (Δ Δ' : Struct modalSig (Fin 2) .gSort),
      NoMultiCoordPrimRes modalSig ∧
      DisplayEquiv modalSig (Fin 2) (Γ, Δ) (Γ', Δ') ∧
      (Γ, Δ) ≠ (Γ', Δ') ∧
      ((∃ C : SeqCtx modalSig (Fin 2) .fSort, C.plug Γ' = (Γ, Δ) ∧
          ∀ X : Struct modalSig (Fin 2) .fSort, DisplayEquiv modalSig (Fin 2) (C.plug X) (X, Δ')) ∨
       (∃ C : SeqCtx modalSig (Fin 2) .gSort, C.plug Δ' = (Γ, Δ) ∧
          ∀ Y : Struct modalSig (Fin 2) .gSort,
            DisplayEquiv modalSig (Fin 2) (C.plug Y) (Γ', Y))) ∧
      (HasMaeharaInterpolant modalSig ∅ (Γ, Δ) ↔
        ∀ S', DisplayEquiv modalSig (Fin 2) (Γ, Δ) S' → HasLyndonInterpolant modalSig ∅ S') := by
  let o : modalSig.Op .fSort := .dia
  let Γ : Struct modalSig (Fin 2) .fSort := .op (.prim o) (fun _ => .form .fSort (.atom 0))
  let Δ : Struct modalSig (Fin 2) .gSort := .form .gSort (.atom 1)
  let Γ' : Struct modalSig (Fin 2) .fSort := .form .fSort (.atom 0)
  let Δ' : Struct modalSig (Fin 2) .gSort :=
    .op (modalSig.resStructOp o ⟨0, Nat.zero_lt_one⟩)
      (resArgs o ⟨0, Nat.zero_lt_one⟩ (fun _ => .form .fSort (.atom 0)) Δ)
  have hdisp : DisplayEquiv modalSig (Fin 2) (Γ, Δ) (Γ', Δ') :=
    DisplayEquiv.single (DisplayStep.fwd o ⟨0, Nat.zero_lt_one⟩
      (fun _ => .form .fSort (.atom 0)) Δ)
  have hne : (Γ, Δ) ≠ (Γ', Δ') := fun h => by
    have h1 : Struct.op (.prim o) (fun _ => .form .fSort (.atom (0 : Fin 2))) =
        .form .fSort (.atom 0) := (Prod.mk.inj h).1
    nomatch h1
  exact ⟨Γ, Γ', Δ, Δ', witness_noMultiCoordPrimRes_modalSig, hdisp, hne,
    lemma_2_5_four_possible_decompositions witness_noMultiCoordPrimRes_modalSig hdisp,
    lemma_3_4_display_lyndon_iff_maehara (Γ, Δ)⟩

/-- Concrete non-trivial derivable formula sequent `◇ (p ∧ q) ⊢ ◇ p ∨ r` over `modalSig` and
`Fin 3`, witnessing `LELogicDeriv` and constructive Lyndon interpolation where the interpolant
strictly eliminates the unshared variables `q` and `r`. -/
theorem witness_corollary_3_9_nontrivial :
    ∃ (φ ψ γ : Formula modalSig (Fin 3)),
      LELogicDeriv modalSig ∅ φ ψ ∧
      LELogicDeriv modalSig ∅ φ γ ∧
      LELogicDeriv modalSig ∅ γ ψ ∧
      γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧
      γ.negVars ⊆ φ.negVars ∩ ψ.negVars ∧
      (1 : Fin 3) ∈ φ.posVars ∧ (1 : Fin 3) ∉ γ.posVars ∧
      (2 : Fin 3) ∈ ψ.posVars ∧ (2 : Fin 3) ∉ γ.posVars := by
  let o : modalSig.Op .fSort := .dia
  let k0 : Fin (modalSig.arity o) := ⟨0, Nat.zero_lt_one⟩
  let dia : Formula modalSig (Fin 3) → Formula modalSig (Fin 3) := fun A => .app o (fun _ => A)
  let φ : Formula modalSig (Fin 3) := dia (.and (.atom 0) (.atom 1))
  let ψ : Formula modalSig (Fin 3) := .or (dia (.atom 0)) (.atom 2)
  have hd₁ : LELogicDeriv modalSig ∅ φ (dia (.atom 0)) := by
    have hm := LELogicDeriv.appMono (sig := modalSig) (ax := ∅) o k0
      (fun _ => .atom (0 : Fin 3)) (LELogicDeriv.andL₁ (.atom (0 : Fin 3)) (.atom 1))
    have h1 : (fun i : Fin (modalSig.arity o) =>
        if i = k0 then Formula.and (.atom (0 : Fin 3)) (.atom 1) else .atom 0) =
        (fun _ : Fin (modalSig.arity o) =>
          Formula.and (Formula.atom (sig := modalSig) (0 : Fin 3)) (Formula.atom 1)) :=
      funext fun i => by
        have hi : i = k0 := Fin.ext (by have hlt : i.val < 1 := i.isLt; simp [k0]; omega)
        simp only [hi, ↓reduceIte]
    have h2 : (fun i : Fin (modalSig.arity o) =>
        if i = k0 then Formula.atom (0 : Fin 3) else .atom 0) =
        (fun _ : Fin (modalSig.arity o) => Formula.atom (sig := modalSig) (0 : Fin 3)) :=
      funext fun i => by
        have hi : i = k0 := Fin.ext (by have hlt : i.val < 1 := i.isLt; simp [k0]; omega)
        simp only [hi, ↓reduceIte]
    simpa only [φ, dia, h1, h2] using hm
  have hd : LELogicDeriv modalSig ∅ φ ψ := hd₁.trans (.orR₁ (dia (.atom 0)) (.atom 2))
  obtain ⟨γ, h₁, h₂, hpos, hneg⟩ := corollary_3_9_lyndon_interpolation_LLE hd
  have h1φ : (1 : Fin 3) ∈ φ.posVars := by
    change (1 : Fin 3) ∈ φ.vars .pos
    dsimp only [φ, dia]
    rw [Formula.vars_app, Set.mem_iUnion]
    exact ⟨k0, by change (1 : Fin 3) ∈ ((Formula.atom 0).and (.atom 1)).vars .pos; simp⟩
  have h1ψ : (1 : Fin 3) ∉ ψ.posVars := by
    change (1 : Fin 3) ∉ ψ.vars .pos
    dsimp only [ψ, dia]
    rw [Formula.vars_or, Formula.vars_app, Set.mem_union, Set.mem_iUnion]
    rintro (⟨_, h⟩ | h) <;> simp at h
  have h2ψ : (2 : Fin 3) ∈ ψ.posVars := by
    change (2 : Fin 3) ∈ ψ.vars .pos
    dsimp only [ψ]; rw [Formula.vars_or, Formula.vars_atom]; exact Or.inr rfl
  have h2φ : (2 : Fin 3) ∉ φ.posVars := by
    change (2 : Fin 3) ∉ φ.vars .pos
    dsimp only [φ, dia]
    rw [Formula.vars_app, Set.mem_iUnion]
    rintro ⟨_, h⟩; simp at h
  exact ⟨φ, ψ, γ, hd, h₁, h₂, hpos, hneg, h1φ, fun h => h1ψ (hpos h).2,
    h2ψ, fun h => h2φ (hpos h).1⟩

/-- Primitive $\mathcal{F}$-connective for `tenseSig`: $\Diamond$. -/
inductive TenseFOp : Type 0 | dia deriving DecidableEq
/-- Primitive $\mathcal{G}$-connective for `tenseSig`: $\blacksquare$. -/
inductive TenseGOp : Type 0 | box deriving DecidableEq

/-- Unary fully-residuated tense LE-signature with adjoint pair `◇ ⊣ ■` (`fSort` and `gSort`
monotone unary connectives mutually registered as primitive residuals). -/
@[expose] def tenseSig : LESig.{0} where
  Op | .fSort => TenseFOp | .gSort => TenseGOp
  arity := fun {_} _ => 1
  ot := fun {_} _ _ => .pos
  primRes := fun {s} o _ => match s, o with | .fSort, .dia => some .box | .gSort, .box => some .dia
  primRes_arity := fun _ _ _ _ => rfl
  primRes_ot := fun _ k _ _ j => by fin_cases k; fin_cases j; rfl
  primRes_symm := fun {s} o _ o' h => by cases s <;> cases o <;> cases o' <;> cases h <;> rfl

/-- The tense signature `tenseSig` is fully residuated. -/
theorem tenseSig_isFullyResiduated : tenseSig.IsFullyResiduated := by
  rw [LESig.isFullyResiduated_def]
  intro s o _
  cases s <;> cases o <;> rfl

private abbrev tenseBoxOp : tenseSig.Op .gSort := .box

private theorem tenseBoxArgSort (i : Fin (StructOp.prim tenseBoxOp).arity) :
    SortTag.gSort.act ((StructOp.prim tenseBoxOp).ot i) = .gSort := rfl

private def tenseBoxM (M : MStruct tenseSig .gSort) : MStruct tenseSig .gSort :=
  .op (.prim tenseBoxOp) fun i =>
    cast (congrArg (MStruct tenseSig) (tenseBoxArgSort i).symm) M

private theorem mstruct_cast_occCount (t : SortTag) (id : ℕ) {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    (M : MStruct tenseSig s₁) :
    (cast (congrArg (MStruct tenseSig) hs) M).occCount t id = M.occCount t id := by
  subst hs; rfl

private theorem mstruct_cast_totalMVarOccs {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    (M : MStruct tenseSig s₁) :
    totalMVarOccs (cast (congrArg (MStruct tenseSig) hs) M) = totalMVarOccs M := by
  subst hs; rfl

private theorem tenseBoxM_occCount (t : SortTag) (id : ℕ) (M : MStruct tenseSig .gSort) :
    (tenseBoxM M).occCount t id = M.occCount t id := by
  rw [tenseBoxM, MStruct.occCount_op]
  change ∑ i : Fin 1, (cast (congrArg (MStruct tenseSig) (tenseBoxArgSort i).symm) M).occCount
    t id = M.occCount t id
  rw [Fin.sum_univ_one]
  exact mstruct_cast_occCount t id (tenseBoxArgSort ⟨0, Nat.zero_lt_one⟩).symm M

private theorem tenseBoxM_totalMVarOccs (M : MStruct tenseSig .gSort) :
    totalMVarOccs (tenseBoxM M) = totalMVarOccs M := by
  rw [tenseBoxM, totalMVarOccs_op]
  change ∑ i : Fin 1, totalMVarOccs
    (cast (congrArg (MStruct tenseSig) (tenseBoxArgSort i).symm) M) = totalMVarOccs M
  rw [Fin.sum_univ_one]
  exact mstruct_cast_totalMVarOccs (tenseBoxArgSort ⟨0, Nat.zero_lt_one⟩).symm M

private theorem tenseBoxM_inst (ρ : (t : SortTag) → ℕ → Struct tenseSig (Fin 1) t)
    (M : MStruct tenseSig .gSort) :
    (tenseBoxM M).inst ρ = .op (.prim tenseBoxOp) (fun _ => M.inst ρ) := by
  rw [tenseBoxM, MStruct.inst_op]
  congr 1

/-- The interpolation-safe transitive structural rule `X ⊢ ■̌ Y / X ⊢ ■̌ ■̌ Y` over `tenseSig`,
corresponding to the modal K4 axiom `◇ ◇ p ⊢ ◇ p`. -/
def tenseTransRule : AnalyticStructuralRule tenseSig where
  numPrem := 1
  premises _ := (.mvar .fSort 0, tenseBoxM (.mvar .gSort 0))
  concl := (.mvar .fSort 0, tenseBoxM (tenseBoxM (.mvar .gSort 0)))
  concl_linear s id := by
    simp only [MSequent.occCount_mk, tenseBoxM_occCount, MStruct.occCount_mvar]
    cases s <;> simp only [reduceCtorEq, false_and, ↓reduceIte, true_and] <;> split_ifs <;> omega
  prem_subset_concl i s id h := by
    simpa only [MSequent.occCount_mk, tenseBoxM_occCount, MStruct.occCount_mvar] using h

/-- `tenseTransRule` is interpolation-safe and has a primitive-only conclusion (`AllPrimConcl`). -/
theorem tenseTransRule_safe_and_prim :
    IsInterpolationSafeRule tenseTransRule ∧ tenseTransRule.AllPrimConcl := by
  rw [isInterpolationSafeRule_iff, isLeftSpecialRule_iff]
  refine ⟨Or.inl ⟨⟨0, rfl, fun _ => rfl, ?_, fun _ => ?_⟩, fun _ => ?_⟩,
    allPrimConcl_of_isFullyResiduated tenseSig_isFullyResiduated tenseTransRule⟩
  · simp [tenseTransRule, tenseBoxM_occCount]
  · simp [tenseTransRule, tenseBoxM_occCount]
  · simp [tenseTransRule, tenseBoxM_totalMVarOccs]

/-- Non-trivial joint-hypothesis witness for the fully residuated / `AllPrimConcl` interpolation
theorem: over `tenseSig` with `tenseTransRule`, the signature is fully residuated, the rule is
interpolation-safe with `AllPrimConcl`, the transitivity sequent `◇ ◇ p ⊢ ◇ p` is cut-free
derivable, and admits both Maehara and Lyndon interpolants. -/
theorem witness_theorem_4_3_prim :
    ∃ (S : Sequent tenseSig (Fin 1)),
      tenseSig.IsFullyResiduated ∧
      IsInterpolationSafeRule tenseTransRule ∧
      tenseTransRule.AllPrimConcl ∧
      Provable tenseSig {tenseTransRule} (Fin 1) S ∧
      HasMaeharaInterpolant tenseSig {tenseTransRule} S ∧
      HasLyndonInterpolant tenseSig {tenseTransRule} S := by
  let diaO : tenseSig.Op .fSort := .dia
  let diaF : Formula tenseSig (Fin 1) → Formula tenseSig (Fin 1) :=
    fun A => .app diaO (fun _ => A)
  let p : Formula tenseSig (Fin 1) := .atom 0
  let dp : Formula tenseSig (Fin 1) := diaF p
  let ddp : Formula tenseSig (Fin 1) := diaF dp
  let boxS : Struct tenseSig (Fin 1) .gSort → Struct tenseSig (Fin 1) .gSort :=
    fun Δ => .op (.prim tenseBoxOp) (fun _ => Δ)
  let diaS : Struct tenseSig (Fin 1) .fSort → Struct tenseSig (Fin 1) .fSort :=
    fun Γ => .op (.prim diaO) (fun _ => Γ)
  have hstep_fwd : ∀ (Γ : Struct tenseSig (Fin 1) .fSort) (Δ : Struct tenseSig (Fin 1) .gSort),
      DisplayStep tenseSig (Fin 1) (diaS Γ, Δ) (Γ, boxS Δ) := fun Γ Δ => by
    have hs := DisplayStep.fwd (sig := tenseSig) diaO ⟨0, Nat.zero_lt_one⟩ (fun _ => Γ) Δ
    have hres : Struct.op (tenseSig.resStructOp diaO ⟨0, Nat.zero_lt_one⟩)
        (resArgs diaO ⟨0, Nat.zero_lt_one⟩ (fun _ => Γ) Δ) = boxS Δ := by
      refine Struct.op_congr (tenseSig.resStructOp_of_some diaO ⟨0, Nat.zero_lt_one⟩ rfl)
        fun i j hij => ?_
      fin_cases j
      exact resArgs_heq_self diaO ⟨0, Nat.zero_lt_one⟩ (fun _ => Γ) Δ i hij
    exact congrArg (Prod.mk Γ) hres ▸ hs
  have hstep_bwd : ∀ (Γ : Struct tenseSig (Fin 1) .fSort) (Δ : Struct tenseSig (Fin 1) .gSort),
      DisplayStep tenseSig (Fin 1) (Γ, boxS Δ) (diaS Γ, Δ) := fun Γ Δ => (hstep_fwd Γ Δ).symm
  have d1 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (diaS (.form .fSort p), .form .gSort dp) :=
    .fR diaO (fun _ => p) (fun _ => .form .fSort p) (fun _ => .idAtom 0)
  have d2 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (.form .fSort p, boxS (.form .gSort dp)) :=
    .display (hstep_fwd (.form .fSort p) (.form .gSort dp)) d1
  let ρ : (t : SortTag) → ℕ → Struct tenseSig (Fin 1) t
    | .fSort, _ => .form .fSort p
    | .gSort, _ => .form .gSort dp
  have hpremEq : ∀ i : Fin tenseTransRule.numPrem,
      (.form .fSort p, boxS (.form .gSort dp)) = (tenseTransRule.premises i).inst ρ := fun _ => by
    dsimp only [tenseTransRule]
    rw [MSequent.inst_mk, MStruct.inst_mvar, tenseBoxM_inst, MStruct.inst_mvar]
  have hconclEq : tenseTransRule.concl.inst ρ =
      (.form .fSort p, boxS (boxS (.form .gSort dp))) := by
    dsimp only [tenseTransRule]
    rw [MSequent.inst_mk, MStruct.inst_mvar, tenseBoxM_inst, tenseBoxM_inst, MStruct.inst_mvar]
  have d3 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (.form .fSort p, boxS (boxS (.form .gSort dp))) :=
    hconclEq ▸ .rule tenseTransRule (Set.mem_singleton _) ρ (fun i => hpremEq i ▸ d2)
  have d4 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (diaS (.form .fSort p), boxS (.form .gSort dp)) :=
    .display (hstep_bwd (.form .fSort p) (boxS (.form .gSort dp))) d3
  have d5 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (.form .fSort dp, boxS (.form .gSort dp)) :=
    .fL diaO (fun _ => p) d4
  have d6 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (diaS (.form .fSort dp), .form .gSort dp) :=
    .display (hstep_bwd (.form .fSort dp) (.form .gSort dp)) d5
  have d7 : CutFreeDeriv tenseSig {tenseTransRule} (Fin 1)
      (.form .fSort ddp, .form .gSort dp) :=
    .fL diaO (fun _ => dp) d6
  have hp : Provable tenseSig {tenseTransRule} (Fin 1) (.form .fSort ddp, .form .gSort dp) :=
    ⟨d7.toDisplayDeriv⟩
  have hthm := theorem_4_3_maehara_interpolation_fullyResiduated tenseSig_isFullyResiduated
    (RSet := {tenseTransRule}) (α := Fin 1) fun r hr => by
      rw [Set.mem_singleton_iff.mp hr]
      exact tenseTransRule_safe_and_prim.1
  have ⟨hM, hL⟩ := hthm.1 _ hp
  exact ⟨(.form .fSort ddp, .form .gSort dp), tenseSig_isFullyResiduated,
    tenseTransRule_safe_and_prim.1, tenseTransRule_safe_and_prim.2, hp, hM, hL⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_17161

end
