module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25337.CircuitRepresentability
public import Papers.arxiv_2603_25337.NormalForms
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `I`-Substitution Optimizations and Latin Squares (Sections 4.1–4.2.1, `main.tex:454-555`)

This module formalizes Sections 4.1 and 4.2.1 of Matsuoka (`arXiv:2603.25337`):
1. **Section 4.1 (`main.tex:456-470`)**: general `I`-substitution optimization for unary functions
   (`optUnaryComb`), exact `β₁`-step counts comparing `const_i` (`2r + 2` steps) against `I`
   (`1` step), and the concrete optimized literal `C_3^4` for `r = 5` (`45` vs `67` `β₁`-steps,
   saving `22` `β₁`-steps on every input).
2. **Section 4.2.1 (`main.tex:472-555`)**: general `I`-substitution optimization for two-variable
   rows (`optRowComb`) and matrices (`optBinaryComb`), the `5 × 5` transpose example `M^T` using
   `13` `const_f` terms (vs `25`), **Discrepancy #6** counterexamples to the paper's literal
   `row_0` (`main.tex:499`) and fifth row (`main.tex:527-531`), the `5 × 5` Latin square
   (`main.tex:539-553`), and the general impossibility theorem proving that no injective row
   (hence no row or column of any Latin square of order `r ≥ 2`) admits any `I`-substitution.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### General `Option`-mask cyclic evaluation helpers -/

/-- First `some c` encountered in a list `l : List (Option (Fin r))`, falling back to `fallback`
if all entries are `none`. -/
@[expose] public def firstSomeOr (r : ℕ) : List (Option (Fin r)) → Fin r → Fin r
  | [], fallback => fallback
  | some c :: _, _ => c
  | none :: rest, fallback => firstSomeOr r rest fallback

/-- Cyclic first `some` value of `mask : Fin r → Option (Fin r)` starting at `x` and scanning
`x, x + 1, ..., x + r - 1 (mod r)`, falling back to `0` if `mask` is everywhere `none`. -/
@[expose] public def firstSomeFrom (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r))
    (x : Fin r) : Fin r :=
  firstSomeOr r ((List.finRange r).map fun k ↦ mask (finAddMod x k))
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩

private theorem firstSomeOr_eq_of_mem_some {r : ℕ} {l : List (Option (Fin r))}
    (h : ∃ c, some c ∈ l) (fb₁ fb₂ : Fin r) :
    firstSomeOr r l fb₁ = firstSomeOr r l fb₂ := by
  induction l with
  | nil => rcases h with ⟨c, hc⟩; cases hc
  | cons o rest ih =>
    cases o with
    | some c => rfl
    | none =>
      refine ih ?_
      rcases h with ⟨c, hc⟩
      rcases List.mem_cons.mp hc with heq | hmem
      · cases heq
      · exact ⟨c, hmem⟩

private theorem firstSomeOr_cycle_indep {r : ℕ} [NeZero r] {mask : Fin r → Option (Fin r)}
    (hmask : ∃ m, (mask m).isSome) (x fb : Fin r) :
    firstSomeOr r ((List.finRange r).map fun k ↦ mask (finAddMod x k)) fb =
      firstSomeFrom r mask x := by
  rcases hmask with ⟨m, hm⟩
  cases hmeq : mask m with
  | none => simp [hmeq] at hm
  | some c =>
    refine firstSomeOr_eq_of_mem_some ⟨c, ?_⟩ fb _
    let d : Fin r := ⟨(m.val + r - x.val) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩
    have hadd : finAddMod x d = m := by
      ext
      simp only [finAddMod_val, d]
      have h1 : x.val + (m.val + r - x.val) % r ≡ x.val + (m.val + r - x.val) [MOD r] :=
        Nat.ModEq.add_left x.val (Nat.mod_modEq _ r)
      have h2 : x.val + (m.val + r - x.val) = m.val + r := by omega
      rw [h2] at h1
      change (x.val + (m.val + r - x.val) % r) % r = m.val
      have h3 : (x.val + (m.val + r - x.val) % r) % r = (m.val + r) % r := h1
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
    rw [List.mem_map]
    exact ⟨d, List.mem_finRange d, by rw [hadd, hmeq]⟩

/-- Number of `some` entries in `l : List (Option α)`. -/
@[expose] public def countSome {α : Type*} : List (Option α) → ℕ
  | [] => 0
  | some _ :: rest => countSome rest + 1
  | none :: rest => countSome rest

/-- Number of `none` entries in `l : List (Option α)`. -/
@[expose] public def countNone {α : Type*} : List (Option α) → ℕ
  | [] => 0
  | some _ :: rest => countNone rest
  | none :: rest => countNone rest + 1

private theorem countSome_add_countNone {α : Type*} (l : List (Option α)) :
    countSome l + countNone l = l.length := by
  induction l with
  | nil => rfl
  | cons o rest ih => cases o <;> simp [countSome, countNone] <;> omega

private theorem countSome_perm {α : Type*} {l₁ l₂ : List (Option α)} (hp : l₁.Perm l₂) :
    countSome l₁ = countSome l₂ := by
  induction hp with
  | nil => rfl
  | cons o _ ih => cases o <;> simp [countSome, ih]
  | swap o₁ o₂ _ => cases o₁ <;> cases o₂ <;> simp [countSome]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem countNone_perm {α : Type*} {l₁ l₂ : List (Option α)} (hp : l₁.Perm l₂) :
    countNone l₁ = countNone l₂ := by
  have h1 := countSome_add_countNone l₁
  have h2 := countSome_add_countNone l₂
  have hs := countSome_perm hp
  have hl := hp.length_eq
  omega

private theorem finRange_cyclic_perm (r : ℕ) (x : Fin r) :
    ((List.finRange r).map fun k ↦ finAddMod x k).Perm (List.finRange r) := by
  have hinj : Function.Injective (fun k : Fin r ↦ finAddMod x k) :=
    (cyclicPerm r x).injective
  have hnd : ((List.finRange r).map fun k ↦ finAddMod x k).Nodup :=
    (List.nodup_finRange r).map hinj
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange r)]
  intro y
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨(cyclicPerm r x).symm y, (cyclicPerm r x).apply_symm_apply y⟩

/-! ### Section 4.1: Optimized unary and literal combinators (`main.tex:456-470`) -/

/-- Auxiliary slot term for `optUnaryComb`: `const_c` for `some c`, `I` for `none`. -/
@[expose] public def optConstTerm (r : ℕ) : Option (Fin r) → Term
  | some c => constComb r c
  | none => idComb

private theorem isPureLambda_optConstTerm (r : ℕ) (o : Option (Fin r)) :
    (optConstTerm r o).IsPureLambda := by
  cases o with
  | some c => exact isPureLambda_constComb r c
  | none => trivial

private theorem lc_optConstTerm (r : ℕ) (o : Option (Fin r)) : (optConstTerm r o).LC := by
  cases o with
  | some c => exact lc_constComb r c
  | none => exact lc_idComb

private theorem hasMonoType_optConstTerm (r : ℕ) (o : Option (Fin r)) :
    HasMonoType [] (optConstTerm r o) (.arr (Ty.baseType r) (Ty.baseType r)) := by
  cases o with
  | some c => exact hasMonoType_constComb r c
  | none =>
    refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun x _ ↦ ?_
    simpa using
      HasTypeGen.id (mono := true) (x := x) (Ty.lc_baseType r)

/-- Optimized unary combinator (`main.tex:460-470`), replacing selected `const_i` arguments
with the identity combinator `I` according to `mask : Fin r → Option (Fin r)`. -/
@[expose] public def optUnaryComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstTerm r (mask k)))
    (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))

/-- `optUnaryComb r mask` is pure lambda (pair-free). -/
public theorem isPureLambda_optUnaryComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    (optUnaryComb r mask).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, isPureLambda_valComb r _⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_optConstTerm r (mask k)

/-- `optUnaryComb r mask` is locally closed. -/
public theorem lc_optUnaryComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    (optUnaryComb r mask).LC := by
  refine ⟨lcAt_appList Nat.zero_lt_one ?_, Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_optConstTerm r (mask k)) (Nat.zero_le 1)

/-- `optUnaryComb r mask` has type `T_r -> T_r`. -/
public theorem hasType_optUnaryComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    HasType [] (optUnaryComb r mask) (.arr (Ty.baseType r) (Ty.baseType r)) := by
  refine HasTypeGen.abs ∅ (Ty.lc_baseType r) fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstTerm r (mask k)))
      (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun k ↦ optConstTerm r (mask k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
    simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r _),
      map_openTm_descArgs_of_lc (fun k ↦ lc_optConstTerm r (mask k))]
  rw [hopen]
  have hh : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (Ty.baseType r) (Ty.baseType r))
        (.arr (Ty.baseType r) (Ty.baseType r))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) (Ty.lc_baseType r)
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := Ty.baseType r) (Ty.lc_baseType r) (by simp)
  have happ : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ optConstTerm r (mask k)))
      (.arr (Ty.baseType r) (Ty.baseType r)) := by
    refine hasTypeGen_appList_closed (A := .arr (Ty.baseType r) (Ty.baseType r))
      (args := descArgs fun k ↦ optConstTerm r (mask k)) (by simpa using hh) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    exact (hasMonoType_optConstTerm r (mask k)).mono_to_poly
  exact HasTypeGen.app_closed_r happ (hasType_valComb r _)

private theorem relatesInSteps_cong_appR {t s s' : Term} {n : ℕ} (ht : t.LC)
    (h : Relation.RelatesInSteps StepBeta1 s s' n) :
    Relation.RelatesInSteps StepBeta1 (.app t s) (.app t s') n :=
  RelatesInSteps.beta1_appR ht h

private theorem composeChain_optConst_steps (r : ℕ) (l : List (Option (Fin r))) (fb : Fin r) :
    Relation.RelatesInSteps StepBeta1
      (composeChain (l.map (optConstTerm r)) (valComb r fb))
      (valComb r (firstSomeOr r l fb))
      (countSome l * (2 * r + 2) + countNone l) := by
  induction l with
  | nil =>
    simp [firstSomeOr, countSome, countNone]
  | cons o rest ih =>
    cases o with
    | some c =>
      have h1 := relatesInSteps_cong_appR (lc_constComb r c) ih
      have h2 := constComb_beta1_steps r c (firstSomeOr r rest fb)
      have htot := h1.trans h2
      have harith :
          (countSome rest * (2 * r + 2) + countNone rest) + (2 * r + 2) =
            countSome (some c :: rest) * (2 * r + 2) + countNone (some c :: rest) := by
        simp [countSome, countNone]; ring
      simpa [optConstTerm, firstSomeOr, harith] using htot
    | none =>
      have h1 := relatesInSteps_cong_appR lc_idComb ih
      have h2 := Relation.RelatesInSteps.single
        (idComb_beta1_step (lc_valComb r (firstSomeOr r rest fb)))
      have htot := h1.trans h2
      have harith :
          (countSome rest * (2 * r + 2) + countNone rest) + 1 =
            countSome (none :: rest) * (2 * r + 2) + countNone (none :: rest) := by
        simp [countSome, countNone]; omega
      simpa [optConstTerm, firstSomeOr, harith] using htot

/-- Exact `β₁`-step evaluation of `optUnaryComb r mask` on `valComb r x`: reaches
`valComb r (firstSomeFrom r mask x)` in `r + 2 + k_const * (2r + 2) + k_id` `β₁`-steps,
where `k_const` is the number of `some` entries and `k_id` is the number of `none` (`I`) entries
in `mask`. -/
public theorem optUnaryComb_beta1_steps (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r))
    (x : Fin r) :
    Relation.RelatesInSteps StepBeta1
      (.app (optUnaryComb r mask) (valComb r x))
      (valComb r (firstSomeFrom r mask x))
      (r + 2 + countSome ((List.finRange r).map mask) * (2 * r + 2) +
        countNone ((List.finRange r).map mask)) := by
  have h1 : StepBeta1 (.app (optUnaryComb r mask) (valComb r x))
      (.app (Term.appList (valComb r x) (descArgs fun k ↦ optConstTerm r (mask k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_optUnaryComb r mask) (lc_valComb r x))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstTerm r (mask k)))
        (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).openTm (valComb r x) =
        .app (Term.appList (valComb r x) (descArgs fun k ↦ optConstTerm r (mask k)))
          (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) := by
      simp [Term.openTm_appList, Term.openTm_of_lc (lc_valComb r _),
        map_openTm_descArgs_of_lc (fun k ↦ lc_optConstTerm r (mask k))]
    rw [hopen] at hhead; exact hhead
  have h2 := valComb_apply_steps r x (fun k ↦ optConstTerm r (mask k))
    (fun k ↦ lc_optConstTerm r (mask k))
    (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩) (lc_valComb r _)
  have hmap : ((List.finRange r).map fun k ↦ optConstTerm r (mask (finAddMod x k))) =
      ((List.finRange r).map fun k ↦ mask (finAddMod x k)).map (optConstTerm r) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h2
  have h3 := composeChain_optConst_steps r ((List.finRange r).map fun k ↦ mask (finAddMod x k))
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩
  have hperm : ((List.finRange r).map fun k ↦ mask (finAddMod x k)).Perm
      ((List.finRange r).map mask) := by
    have hcomp : ((List.finRange r).map fun k ↦ mask (finAddMod x k)) =
        ((List.finRange r).map fun k ↦ finAddMod x k).map mask := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact (finRange_cyclic_perm r x).map mask
  have hcs := countSome_perm hperm
  have hcn := countNone_perm hperm
  have htot := (Relation.RelatesInSteps.single h1).trans (h2.trans h3)
  have harith : 1 + (r + 1 + (countSome ((List.finRange r).map fun k ↦ mask (finAddMod x k)) *
      (2 * r + 2) + countNone ((List.finRange r).map fun k ↦ mask (finAddMod x k)))) =
      r + 2 + countSome ((List.finRange r).map mask) * (2 * r + 2) +
        countNone ((List.finRange r).map mask) := by rw [hcs, hcn]; omega
  simpa [firstSomeFrom, harith] using htot

/-- Multi-step `StepBeta1` evaluation of `optUnaryComb r mask`. -/
public theorem optUnaryComb_beta1 (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) (x : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (optUnaryComb r mask) (valComb r x))
      (valComb r (firstSomeFrom r mask x)) :=
  (optUnaryComb_beta1_steps r mask x).reflTransGen

/-- Mask for the paper's optimized literal `C_3^4` at `r = 5` (`main.tex:469`):
`fun C_3^4 h = h const_0 const_4 const_0 I I v_0`. -/
@[expose] public def optLiteralC34Mask : Fin 5 → Option (Fin 5)
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => none
  | ⟨2, _⟩ => some ⟨0, by decide⟩
  | ⟨3, _⟩ => some ⟨4, by decide⟩
  | ⟨4, _⟩ => some ⟨0, by decide⟩

/-- The paper's concrete optimized literal `C_3^4` for `r = 5` (`main.tex:469`). -/
@[expose] public def optLiteralC34 : Term :=
  optUnaryComb 5 optLiteralC34Mask

/-- Typing for `optLiteralC34` (`main.tex:469`). -/
public theorem hasType_optLiteralC34 :
    HasType [] optLiteralC34 (.arr (Ty.baseType 5) (Ty.baseType 5)) :=
  hasType_optUnaryComb 5 optLiteralC34Mask

/-- Exact `45`-step `β₁`-evaluation of `optLiteralC34` representing `C_3^4` (`main.tex:469`),
strictly improving on the `67` `β₁`-steps required by unoptimized `literalComb 5 3 4` (`22` steps
saved on every input `x : Fin 5`). -/
public theorem optLiteralC34_beta1_steps (x : Fin 5) :
    Relation.RelatesInSteps StepBeta1
      (.app optLiteralC34 (valComb 5 x))
      (valComb 5 (literalFn 5 ⟨3, by decide⟩ ⟨4, by decide⟩ x)) 45 := by
  have hval : firstSomeFrom 5 optLiteralC34Mask x =
      literalFn 5 ⟨3, by decide⟩ ⟨4, by decide⟩ x := by
    fin_cases x <;> decide
  have hsteps : 5 + 2 + countSome ((List.finRange 5).map optLiteralC34Mask) * (2 * 5 + 2) +
      countNone ((List.finRange 5).map optLiteralC34Mask) = 45 := by decide
  simpa [optLiteralC34, hval, hsteps] using optUnaryComb_beta1_steps 5 optLiteralC34Mask x

/-- Unoptimized `literalComb 5 3 4` requires `67` `β₁`-steps on every input `x : Fin 5`
(contrast `optLiteralC34_beta1_steps`, which requires `45 < 67` `β₁`-steps). -/
public theorem literalComb_C34_unopt_steps (x : Fin 5) :
    Relation.RelatesInSteps StepBeta1
      (.app (literalComb 5 ⟨3, by decide⟩ ⟨4, by decide⟩) (valComb 5 x))
      (valComb 5 (literalFn 5 ⟨3, by decide⟩ ⟨4, by decide⟩ x)) 67 := by
  let fullMask : Fin 5 → Option (Fin 5) :=
    fun k ↦ some (literalFn 5 ⟨3, by decide⟩ ⟨4, by decide⟩ k)
  have hterm : literalComb 5 ⟨3, by decide⟩ ⟨4, by decide⟩ = optUnaryComb 5 fullMask := rfl
  have hval : firstSomeFrom 5 fullMask x = literalFn 5 ⟨3, by decide⟩ ⟨4, by decide⟩ x := by
    fin_cases x <;> decide
  have hsteps : 5 + 2 + countSome ((List.finRange 5).map fullMask) * (2 * 5 + 2) +
      countNone ((List.finRange 5).map fullMask) = 67 := by decide
  rw [hterm]
  simpa [hval, hsteps] using optUnaryComb_beta1_steps 5 fullMask x

/-! ### Section 4.2.1: Optimized two-variable combinators, Discrepancy #6, and Latin squares -/

/-- Auxiliary slot term for `optRowComb`: `const_f_c` for `some c`, `I` for `none`. -/
@[expose] public def optConstFTerm (r : ℕ) [NeZero r] : Option (Fin r) → Term
  | some c => constFComb r c
  | none => idComb

private theorem isPureLambda_optConstFTerm (r : ℕ) [NeZero r] (o : Option (Fin r)) :
    (optConstFTerm r o).IsPureLambda := by
  cases o with
  | some c => exact isPureLambda_constFComb r c
  | none => trivial

private theorem lc_optConstFTerm (r : ℕ) [NeZero r] (o : Option (Fin r)) :
    (optConstFTerm r o).LC := by
  cases o with
  | some c => exact lc_constFComb r c
  | none => exact lc_idComb

private theorem hasMonoType_optConstFTerm (r : ℕ) [NeZero r] (o : Option (Fin r)) :
    HasMonoType [] (optConstFTerm r o)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  cases o with
  | some c => exact hasMonoType_constFComb r c
  | none =>
    have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨Ty.lc_baseType r, Ty.lc_baseType r⟩
    refine HasTypeGen.abs ∅ hlcTT fun x _ ↦ ?_
    simpa using HasTypeGen.id (mono := true) (x := x) hlcTT

/-- Optimized row combinator (`main.tex:495-534`), replacing selected `const_f_c` slots with `I`:
`fun F h = (h g_{r-1} ... g_0 I) (F v_0)`. -/
@[expose] public def optRowComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) : Term :=
  .abs (.abs
    (.app
      (.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
      (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))))

/-- `optRowComb r mask` is pure lambda (pair-free). -/
public theorem isPureLambda_optRowComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    (optRowComb r mask).IsPureLambda := by
  refine ⟨⟨Term.isPureLambda_appList trivial ?_, trivial⟩,
    ⟨trivial, isPureLambda_valComb r _⟩⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact isPureLambda_optConstFTerm r (mask k)

/-- `optRowComb r mask` is locally closed. -/
public theorem lc_optRowComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    (optRowComb r mask).LC := by
  refine ⟨⟨lcAt_appList (Term.lcAt_bvar_of_lt (by omega)) ?_,
      Term.lcAt_mono lc_idComb (Nat.zero_le 2)⟩,
    ⟨Term.lcAt_bvar_of_lt (by omega), Term.lcAt_mono (lc_valComb r _) (Nat.zero_le 2)⟩⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨k, _, rfl⟩
  exact Term.lcAt_mono (lc_optConstFTerm r (mask k)) (Nat.zero_le 2)

/-- `optRowComb r mask` has type `(T_r -> T_r) -> (T_r -> T_r)`. -/
public theorem hasType_optRowComb (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r)) :
    HasType [] (optRowComb r mask)
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcTT fun F _ ↦ ?_
  have hopen1 : (Term.abs
      (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
        (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))).openTm (.fvar F) =
      .abs (.app (.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
    simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
      Term.openTmRec_of_lc (lc_valComb r _),
      map_openTmRec_descArgs_of_lc (fun k ↦ lc_optConstFTerm r (mask k))]
  rw [hopen1]
  refine HasTypeGen.abs {F} hlcT fun h hhF ↦ ?_
  have hhF' : h ≠ F := fun heq ↦ hhF (heq ▸ Finset.mem_singleton_self F)
  have hopen2 : (Term.app
      (.app (Term.appList (.bvar 0) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
      (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))).openTm (.fvar h) =
      .app (.app (Term.appList (.fvar h) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
        (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
    simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb, Term.openTm_of_lc (lc_valComb r _),
      map_openTm_descArgs_of_lc (fun k ↦ lc_optConstFTerm r (mask k))]
  rw [hopen2]
  have hh_inst : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))
        (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) hlcT
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .arr (Ty.baseType r) (Ty.baseType r)) hlcTT (by simp)
  have hh_args : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun k ↦ optConstFTerm r (mask k)))
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed (args := descArgs fun k ↦ optConstFTerm r (mask k))
      (by simpa using hh_inst) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨k, _, rfl⟩
    exact (hasMonoType_optConstFTerm r (mask k)).mono_to_poly
  have hleft : HasType [(h, Ty.baseType r)]
      (.app (Term.appList (.fvar h) (descArgs fun k ↦ optConstFTerm r (mask k))) idComb)
      (.arr (Ty.baseType r) (Ty.baseType r)) :=
    HasTypeGen.app_closed_r hh_args (hasType_idComb_inst hlcT)
  have hright : HasType [(F, .arr (Ty.baseType r) (Ty.baseType r))]
      (.app (.fvar F) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (Ty.baseType r) :=
    HasTypeGen.app_closed_r (HasTypeGen.id hlcTT) (hasType_valComb r _)
  refine HasTypeGen.app hleft hright ?_
  simp only [ctxDom_cons, ctxDom_nil, Finset.disjoint_insert_left, Finset.disjoint_empty_left,
    and_true, Finset.mem_insert, Finset.notMem_empty, or_false]
  exact hhF'

private theorem lc_composeChain_optConstF (r : ℕ) [NeZero r] (l : List (Option (Fin r))) :
    (composeChain (l.map (optConstFTerm r)) idComb).LC := by
  induction l with
  | nil => exact lc_idComb
  | cons o rest ih => exact ⟨lc_optConstFTerm r o, ih⟩

/-- Evaluation of a `composeChain` of `const_f_c` and `I` applied to `valComb r k`. -/
private theorem composeChain_optConstF_beta1 (r : ℕ) [NeZero r] (l : List (Option (Fin r)))
    (k : Fin r) :
    Relation.ReflTransGen StepBeta1
      (.app (composeChain (l.map (optConstFTerm r)) idComb) (valComb r k))
      (valComb r (firstSomeOr r l k)) := by
  induction l generalizing k with
  | nil => exact Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r k))
  | cons o rest ih =>
    cases o with
    | some c =>
      have htail_lc := lc_composeChain_optConstF r rest
      have htail0 := ih ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩
      exact constFComb_beta1 r c k htail_lc htail0
    | none =>
      have h1 : StepBeta1
          (.app (.app idComb (composeChain (rest.map (optConstFTerm r)) idComb)) (valComb r k))
          (.app (composeChain (rest.map (optConstFTerm r)) idComb) (valComb r k)) :=
        CongClosure.appL (idComb_beta1_step (lc_composeChain_optConstF r rest)) (lc_valComb r k)
      exact (Relation.ReflTransGen.single h1).trans (ih k)

/-- `StepBeta1` evaluation of `optRowComb r mask` whenever `F v_0 ⟶* v_k` and `mask` contains at
least one `some` entry: evaluates to `valComb r (firstSomeFrom r mask j)`. -/
public theorem optRowComb_beta1 (r : ℕ) [NeZero r] (mask : Fin r → Option (Fin r))
    (hmask : ∃ m, (mask m).isSome) {F : Term} (hFlc : F.LC) {k : Fin r}
    (hF : Relation.ReflTransGen StepBeta1
      (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) (valComb r k))
    (j : Fin r) :
    Relation.ReflTransGen StepBeta1 (.app (.app (optRowComb r mask) F) (valComb r j))
      (valComb r (firstSomeFrom r mask j)) := by
  have h1 : StepBeta1 (.app (optRowComb r mask) F)
      (.abs (.app (.app (Term.appList (.bvar 0) (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_optRowComb r mask) hFlc)
    have hopen : (Term.abs
        (.app (.app (Term.appList (.bvar 0) (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
          (.app (.bvar 1) (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))).openTm F =
        .abs (.app (.app (Term.appList (.bvar 0)
            (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
          (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
      simp [Term.openTmRec_appList, Term.openTmRec_of_lc lc_idComb,
        Term.openTmRec_of_lc (lc_valComb r _),
        map_openTmRec_descArgs_of_lc (fun m ↦ lc_optConstFTerm r (mask m))]
    rw [hopen] at hhead; exact hhead
  have hlc1 := (CongClosure.lc (fun _ _ ↦ Beta1Head.lc) h1).2
  have h2 : StepBeta1
      (.app (.abs (.app (.app (Term.appList (.bvar 0) (descArgs fun m ↦ optConstFTerm r (mask m)))
        idComb) (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)))) (valComb r j))
      (.app (.app (Term.appList (valComb r j) (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))) := by
    have hhead := CongClosure.head (Beta1Head.beta1 hlc1 (lc_valComb r j))
    have hopen : (Term.app
        (.app (Term.appList (.bvar 0) (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
        (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩))).openTm (valComb r j) =
        .app (.app (Term.appList (valComb r j) (descArgs fun m ↦ optConstFTerm r (mask m))) idComb)
          (.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)) := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb, Term.openTm_of_lc hFlc,
        Term.openTm_of_lc (lc_valComb r _),
        map_openTm_descArgs_of_lc (fun m ↦ lc_optConstFTerm r (mask m))]
    rw [hopen] at hhead; exact hhead
  have h3 := (valComb_apply_steps r j (fun m ↦ optConstFTerm r (mask m))
    (fun m ↦ lc_optConstFTerm r (mask m)) idComb lc_idComb).reflTransGen
  have hmap : ((List.finRange r).map fun m ↦ optConstFTerm r (mask (finAddMod j m))) =
      ((List.finRange r).map fun m ↦ mask (finAddMod j m)).map (optConstFTerm r) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap] at h3
  have h3' := ReflTransGen.cong_appL h3
    (show (Term.app F (valComb r ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩)).LC from
      ⟨hFlc, lc_valComb r _⟩)
  have h4 := ReflTransGen.cong_appR
    (lc_composeChain_optConstF r ((List.finRange r).map fun m ↦ mask (finAddMod j m))) hF
  have h5 := composeChain_optConstF_beta1 r ((List.finRange r).map fun m ↦ mask (finAddMod j m)) k
  rw [firstSomeOr_cycle_indep hmask j k] at h5
  exact (Relation.ReflTransGen.single (CongClosure.appL h1 (lc_valComb r j))).trans
    ((Relation.ReflTransGen.single h2).trans (h3'.trans (h4.trans h5)))

/-- Optimized binary combinator from per-row masks `masks : Fin r → Fin r → Option (Fin r)`. -/
@[expose] public def optBinaryComb (r : ℕ) [NeZero r]
    (masks : Fin r → Fin r → Option (Fin r)) : Term :=
  .abs (.app (Term.appList (.bvar 0) (descArgs fun i ↦ optRowComb r (masks i))) idComb)

/-- Total number of `const_f` auxiliary terms used by `optBinaryComb r masks`. -/
@[expose] public def optBinaryConstFCount (r : ℕ) (masks : Fin r → Fin r → Option (Fin r)) : ℕ :=
  ((List.finRange r).map fun i ↦ countSome ((List.finRange r).map (masks i))).sum

/-- `optBinaryComb r masks` is pure lambda (pair-free). -/
public theorem isPureLambda_optBinaryComb (r : ℕ) [NeZero r]
    (masks : Fin r → Fin r → Option (Fin r)) :
    (optBinaryComb r masks).IsPureLambda := by
  refine ⟨Term.isPureLambda_appList trivial ?_, trivial⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨i, _, rfl⟩
  exact isPureLambda_optRowComb r (masks i)

/-- `optBinaryComb r masks` is locally closed. -/
public theorem lc_optBinaryComb (r : ℕ) [NeZero r]
    (masks : Fin r → Fin r → Option (Fin r)) :
    (optBinaryComb r masks).LC := by
  refine ⟨lcAt_appList Nat.zero_lt_one ?_, Term.lcAt_mono lc_idComb (Nat.zero_le 1)⟩
  intro s hs
  simp only [descArgs_eq_reverse_map, List.mem_map] at hs
  rcases hs with ⟨i, _, rfl⟩
  exact Term.lcAt_mono (lc_optRowComb r (masks i)) (Nat.zero_le 1)

/-- `optBinaryComb r masks` has type `T_r -> T_r -> T_r`. -/
public theorem hasType_optBinaryComb (r : ℕ) [NeZero r]
    (masks : Fin r → Fin r → Option (Fin r)) :
    HasType [] (optBinaryComb r masks)
      (.arr (Ty.baseType r) (.arr (Ty.baseType r) (Ty.baseType r))) := by
  have hlcT : (Ty.baseType r).LC := Ty.lc_baseType r
  have hlcTT : (Ty.arr (Ty.baseType r) (Ty.baseType r)).LC := ⟨hlcT, hlcT⟩
  refine HasTypeGen.abs ∅ hlcT fun h _ ↦ ?_
  have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun i ↦ optRowComb r (masks i)))
      idComb).openTm (.fvar h) =
      .app (Term.appList (.fvar h) (descArgs fun i ↦ optRowComb r (masks i))) idComb := by
    simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
      map_openTm_descArgs_of_lc (fun i ↦ lc_optRowComb r (masks i))]
  rw [hopen]
  have hh_inst : HasType [(h, Ty.baseType r)] (.fvar h)
      (Ty.iterArr r (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))
        (.arr (.arr (Ty.baseType r) (Ty.baseType r))
          (.arr (Ty.baseType r) (Ty.baseType r)))) := by
    have h1 := HasTypeGen.id (mono := false) (x := h) (A := Ty.baseType r) hlcT
    simpa [Ty.baseType_eq_all, Ty.openTy_baseType_body] using
      HasTypeGen.allInst h1 (B := .arr (Ty.baseType r) (Ty.baseType r)) hlcTT (by simp)
  have hh_args : HasType [(h, Ty.baseType r)]
      (Term.appList (.fvar h) (descArgs fun i ↦ optRowComb r (masks i)))
      (.arr (.arr (Ty.baseType r) (Ty.baseType r)) (.arr (Ty.baseType r) (Ty.baseType r))) := by
    refine hasTypeGen_appList_closed (args := descArgs fun i ↦ optRowComb r (masks i))
      (by simpa using hh_inst) ?_
    intro s hs
    simp only [descArgs_eq_reverse_map, List.mem_map] at hs
    rcases hs with ⟨i, _, rfl⟩
    exact hasType_optRowComb r (masks i)
  exact HasTypeGen.app_closed_r hh_args (hasType_idComb_inst hlcT)

private theorem composeChain_optRow_beta1 (r : ℕ) [NeZero r]
    (masks : List (Fin r → Option (Fin r))) (hmasks : ∀ m ∈ masks, ∃ k, (m k).isSome)
    (j : Fin r) :
    ∃ c : Fin r, Relation.ReflTransGen StepBeta1
      (.app (composeChain (masks.map (optRowComb r)) idComb) (valComb r j)) (valComb r c) := by
  induction masks generalizing j with
  | nil => exact ⟨j, Relation.ReflTransGen.single (idComb_beta1_step (lc_valComb r j))⟩
  | cons m ms ih =>
    rcases ih (fun m' hm' ↦ hmasks m' (List.mem_cons_of_mem _ hm'))
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ with ⟨c0, hc0⟩
    have htail_lc : (composeChain (ms.map (optRowComb r)) idComb).LC := by
      clear hmasks ih hc0 c0
      induction ms with
      | nil => exact lc_idComb
      | cons _ _ ihs => exact ⟨lc_optRowComb r _, ihs⟩
    exact ⟨firstSomeFrom r m j,
      optRowComb_beta1 r m (hmasks m List.mem_cons_self) htail_lc hc0 j⟩

/-- `StepBeta1` soundness for `optBinaryComb r masks`: whenever every row mask has at least one
`some` entry, `optBinaryComb r masks v_i v_j ⟶*_{β₁} v_{firstSomeFrom r (masks i) j}`. -/
public theorem optBinaryComb_beta1 (r : ℕ) [NeZero r]
    (masks : Fin r → Fin r → Option (Fin r)) (hmasks : ∀ i, ∃ k, (masks i k).isSome)
    (i j : Fin r) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optBinaryComb r masks) (valComb r i)) (valComb r j))
      (valComb r (firstSomeFrom r (masks i) j)) := by
  have h1 : StepBeta1 (.app (optBinaryComb r masks) (valComb r i))
      (.app (Term.appList (valComb r i) (descArgs fun m ↦ optRowComb r (masks m))) idComb) := by
    have hhead := CongClosure.head (Beta1Head.beta1 (lc_optBinaryComb r masks) (lc_valComb r i))
    have hopen : (Term.app (Term.appList (.bvar 0) (descArgs fun m ↦ optRowComb r (masks m)))
        idComb).openTm (valComb r i) =
        .app (Term.appList (valComb r i) (descArgs fun m ↦ optRowComb r (masks m))) idComb := by
      simp [Term.openTm_appList, Term.openTm_of_lc lc_idComb,
        map_openTm_descArgs_of_lc (fun m ↦ lc_optRowComb r (masks m))]
    rw [hopen] at hhead; exact hhead
  have h2 := (valComb_apply_steps r i (fun m ↦ optRowComb r (masks m))
    (fun m ↦ lc_optRowComb r (masks m)) idComb lc_idComb).reflTransGen
  have hfin : ((List.finRange r).map fun k ↦ masks (finAddMod i k)) =
      masks i :: ((List.finRange r).tail.map fun k ↦ masks (finAddMod i k)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
    simp only [List.finRange_succ, List.map_cons, List.tail_cons]
    congr 2; ext; simp [finAddMod_val, Nat.mod_eq_of_lt i.isLt]
  have hmap : ((List.finRange r).map fun k ↦ optRowComb r (masks (finAddMod i k))) =
      optRowComb r (masks i) ::
        (((List.finRange r).tail.map fun k ↦ masks (finAddMod i k)).map (optRowComb r)) := by
    have hc : ((List.finRange r).map fun k ↦ optRowComb r (masks (finAddMod i k))) =
        ((List.finRange r).map fun k ↦ masks (finAddMod i k)).map (optRowComb r) := by
      simp [List.map_map, Function.comp_def]
    rw [hc, hfin, List.map_cons]
  rw [hmap] at h2
  let tailMasks := (List.finRange r).tail.map fun k ↦ masks (finAddMod i k)
  have htail_some : ∀ m ∈ tailMasks, ∃ k, (m k).isSome := by
    intro m hm; simp only [tailMasks, List.mem_map] at hm; rcases hm with ⟨k, _, rfl⟩
    exact hmasks _
  rcases composeChain_optRow_beta1 r tailMasks htail_some
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ with ⟨c0, hc0⟩
  have htail_lc : (composeChain (tailMasks.map (optRowComb r)) idComb).LC := by
    clear htail_some hc0 c0
    induction tailMasks with
    | nil => exact lc_idComb
    | cons _ _ ihs => exact ⟨lc_optRowComb r _, ihs⟩
  have hstep := ReflTransGen.cong_appL ((Relation.ReflTransGen.single h1).trans h2) (lc_valComb r j)
  exact hstep.trans (optRowComb_beta1 r (masks i) (hmasks i) htail_lc hc0 j)

/-- The `5 × 5` example matrix `M` from Section 4.2.1 (`main.tex:476-490`). -/
@[expose] public def optExampleMatrix : Fin 5 → Fin 5 → Fin 5
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨0, by decide⟩

/-- Transpose `M^T` of `optExampleMatrix` (`main.tex:493`). -/
@[expose] public def optExampleTranspose (i j : Fin 5) : Fin 5 :=
  optExampleMatrix j i

/-- Literal transcription of `row_0` in `main.tex:499` (`const_f_0 const_f_1 I I I`), which swaps
`const_f_0` and `const_f_1` at positions `4` and `3`. -/
@[expose] public def optExampleRow0LiteralMask : Fin 5 → Option (Fin 5)
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => none
  | ⟨2, _⟩ => none
  | ⟨3, _⟩ => some ⟨1, by decide⟩
  | ⟨4, _⟩ => some ⟨0, by decide⟩

/-- **Discrepancy #6a (`main.tex:499`)**: the paper's literal `row_0` (`const_f_0 const_f_1 I I I`)
computes `1` on input `0`, whereas row `0` of `M^T` requires `M^T(0, 0) = 0`. -/
public theorem optExampleRow0Literal_counterexample :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optRowComb 5 optExampleRow0LiteralMask) idComb) (valComb 5 ⟨0, by decide⟩))
      (valComb 5 ⟨1, by decide⟩) ∧
    valComb 5 ⟨1, by decide⟩ ≠ valComb 5 (optExampleTranspose ⟨0, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨?_, ?_⟩
  · have h := optRowComb_beta1 5 optExampleRow0LiteralMask
      ⟨⟨4, by decide⟩, rfl⟩ lc_idComb (Relation.ReflTransGen.single (idComb_beta1_step
        (lc_valComb 5 _))) ⟨0, by decide⟩
    have hv : firstSomeFrom 5 optExampleRow0LiteralMask ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    rw [hv] at h
    exact h
  · intro heq
    have hfin := valComb_injective 5 heq
    exact absurd hfin (by decide)

/-- Literal transcription of the 5th row in `main.tex:527-531` (also mislabeled `row_3`), listing
`const_f_4 const_f_3 const_f_2 const_f_1 const_f_0` in descending value order. -/
@[expose] public def optExampleRow4LiteralMask : Fin 5 → Option (Fin 5) :=
  fun k ↦ some k

/-- **Discrepancy #6b (`main.tex:527-531`)**: the paper's literal fifth row
(`const_f_4 const_f_3 const_f_2 const_f_1 const_f_0`) computes `0` on input `0`, whereas row `4`
of `M^T` requires `M^T(4, 0) = 4`. -/
public theorem optExampleRow4Literal_counterexample :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optRowComb 5 optExampleRow4LiteralMask) idComb) (valComb 5 ⟨0, by decide⟩))
      (valComb 5 ⟨0, by decide⟩) ∧
    valComb 5 ⟨0, by decide⟩ ≠ valComb 5 (optExampleTranspose ⟨4, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨?_, ?_⟩
  · have h := optRowComb_beta1 5 optExampleRow4LiteralMask
      ⟨⟨0, by decide⟩, rfl⟩ lc_idComb (Relation.ReflTransGen.single (idComb_beta1_step
        (lc_valComb 5 _))) ⟨0, by decide⟩
    have hv : firstSomeFrom 5 optExampleRow4LiteralMask ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    rw [hv] at h
    exact h
  · intro heq
    have hfin := valComb_injective 5 heq
    exact absurd hfin (by decide)

/-- Repaired 13-`const_f` row masks for `optExampleTranspose` (`main.tex:495-535`). -/
@[expose] public def optExampleRepairedMasks : Fin 5 → Fin 5 → Option (Fin 5)
  | ⟨0, _⟩, ⟨3, _⟩ => some ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨4, _⟩ => some ⟨1, by decide⟩
  | ⟨0, _⟩, _ => none
  | ⟨1, _⟩, ⟨2, _⟩ => some ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => some ⟨2, by decide⟩
  | ⟨1, _⟩, _ => none
  | ⟨2, _⟩, ⟨1, _⟩ => some ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => some ⟨3, by decide⟩
  | ⟨2, _⟩, _ => none
  | ⟨3, _⟩, ⟨0, _⟩ => some ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => some ⟨4, by decide⟩
  | ⟨3, _⟩, _ => none
  | ⟨4, _⟩, ⟨0, _⟩ => some ⟨4, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => some ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨2, _⟩ => some ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨3, _⟩ => some ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨4, _⟩ => some ⟨0, by decide⟩

/-- The repaired optimized representation of `M^T` uses exactly `13` `const_f` terms
(`main.tex:535`, compared to `25` unoptimized). -/
public theorem optExampleRepaired_constFCount :
    optBinaryConstFCount 5 optExampleRepairedMasks = 13 := by decide

/-- Typing for the repaired 13-`const_f` combinator for `M^T`. -/
public theorem hasType_optExampleRepaired :
    HasType [] (optBinaryComb 5 optExampleRepairedMasks)
      (.arr (Ty.baseType 5) (.arr (Ty.baseType 5) (Ty.baseType 5))) :=
  hasType_optBinaryComb 5 optExampleRepairedMasks

/-- Soundness for the repaired 13-`const_f` combinator: represents `M^T` on all 25 entries via
`StepBeta1`. -/
public theorem optExampleRepaired_beta1 (i j : Fin 5) :
    Relation.ReflTransGen StepBeta1
      (.app (.app (optBinaryComb 5 optExampleRepairedMasks) (valComb 5 i)) (valComb 5 j))
      (valComb 5 (optExampleTranspose i j)) := by
  have hsome : ∀ row : Fin 5, ∃ k : Fin 5, (optExampleRepairedMasks row k).isSome := by
    intro row; fin_cases row <;> exact ⟨⟨4, by decide⟩, rfl⟩
  have hval : firstSomeFrom 5 (optExampleRepairedMasks i) j = optExampleTranspose i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [← hval]
  exact optBinaryComb_beta1 5 optExampleRepairedMasks hsome i j

/-- A square matrix `M : Fin r → Fin r → Fin r` is a Latin square if every row and every column
is a bijection on `Fin r` (`main.tex:537`). -/
public def IsLatinSquare (r : ℕ) (M : Fin r → Fin r → Fin r) : Prop :=
  (∀ i, Function.Bijective (M i)) ∧ (∀ j, Function.Bijective fun i ↦ M i j)

private theorem firstSomeFrom_eq_succ_of_none {r : ℕ} [NeZero r]
    {mask : Fin r → Option (Fin r)} (hmask : ∃ m, (mask m).isSome)
    {j : Fin r} (hnone : mask j = none) :
    firstSomeFrom r mask j =
      firstSomeFrom r mask
        (finAddMod j ⟨1 % r, Nat.mod_lt 1 (Nat.pos_of_ne_zero (NeZero.ne r))⟩) := by
  let one : Fin r := ⟨1 % r, Nat.mod_lt 1 (Nat.pos_of_ne_zero (NeZero.ne r))⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  have h1 : firstSomeFrom (m + 1) mask j =
      firstSomeOr (m + 1) (((List.finRange (m + 1)).tail.map fun k ↦ mask (finAddMod j k)))
        ⟨0, Nat.zero_lt_succ m⟩ := by
    unfold firstSomeFrom
    rw [List.finRange_succ, List.map_cons, List.tail_cons]
    have h0 : finAddMod j (0 : Fin (m + 1)) = j := by
      ext; simp [finAddMod_val, Nat.mod_eq_of_lt j.isLt]
    rw [h0, hnone]
    rfl
  have h2 : ((List.finRange (m + 1)).map fun k ↦ mask (finAddMod (finAddMod j one) k)) =
      ((List.finRange (m + 1)).tail.map fun k ↦ mask (finAddMod j k)) ++ [mask j] := by
    apply List.ext_getElem (by simp)
    intro idx hidx₁ hidx₂
    simp only [List.length_map, List.length_finRange] at hidx₁
    by_cases hlast : idx < m
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_tail, List.getElem_finRange]
      congr 1
      ext
      simp only [finAddMod_val, one, Fin.val_cast]
      have hmod1 : (j.val + 1 % (m + 1)) % (m + 1) = (j.val + 1) % (m + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1]
      have hmod2 : ((j.val + 1) % (m + 1) + idx) % (m + 1) = (j.val + (idx + 1)) % (m + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact hmod2
    · have hidx_eq : idx = m := by omega
      subst idx
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_tail, List.length_finRange, Nat.add_sub_cancel,
        Nat.sub_self, List.getElem_singleton, List.getElem_map, List.getElem_finRange]
      congr 1
      ext
      simp only [finAddMod_val, one, Fin.val_cast]
      have hmod1 : (j.val + 1 % (m + 1)) % (m + 1) = (j.val + 1) % (m + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1]
      have hmod2 : ((j.val + 1) % (m + 1) + m) % (m + 1) = j.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : j.val + 1 + m = j.val + (m + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact hmod2
  have htail_some : ∃ c, some c ∈ ((List.finRange (m + 1)).tail.map fun k ↦
      mask (finAddMod j k)) := by
    rcases hmask with ⟨p, hp⟩
    cases hpeq : mask p with
    | none => simp [hpeq] at hp
    | some c =>
      have hpne : p ≠ j := fun heq ↦ by rw [heq, hnone] at hpeq; cases hpeq
      have hmem_all : some c ∈ ((List.finRange (m + 1)).map fun k ↦ mask (finAddMod j k)) := by
        have hperm := (finRange_cyclic_perm (m + 1) j).map mask
        have hcomp : ((List.finRange (m + 1)).map fun k ↦ mask (finAddMod j k)) =
            ((List.finRange (m + 1)).map fun k ↦ finAddMod j k).map mask := by
          simp [List.map_map, Function.comp_def]
        rw [hcomp, hperm.mem_iff]
        exact List.mem_map.mpr ⟨p, List.mem_finRange p, hpeq⟩
      rw [List.finRange_succ, List.map_cons] at hmem_all
      have h0 : finAddMod j (0 : Fin (m + 1)) = j := by
        ext; simp [finAddMod_val, Nat.mod_eq_of_lt j.isLt]
      rw [h0, hnone] at hmem_all
      rcases List.mem_cons.mp hmem_all with hbad | htail
      · cases hbad
      · exact ⟨c, by simpa [List.finRange_succ] using htail⟩
  have happ : ∀ (l₁ l₂ : List (Option (Fin (m + 1)))) (fb : Fin (m + 1)),
      (∃ c, some c ∈ l₁) → firstSomeOr (m + 1) (l₁ ++ l₂) fb = firstSomeOr (m + 1) l₁ fb := by
    intro l₁ l₂ fb h
    induction l₁ with
    | nil => rcases h with ⟨c, hc⟩; cases hc
    | cons o rest ih =>
      cases o with
      | some c => rfl
      | none =>
        refine ih ?_
        rcases h with ⟨c, hc⟩
        rcases List.mem_cons.mp hc with heq | hmem
        · cases heq
        · exact ⟨c, hmem⟩
  rw [h1]
  unfold firstSomeFrom
  rw [h2, happ _ _ _ htail_some]

/-- Impossibility of `I`-optimization on any injective row of size `r ≥ 2`: if `firstSomeFrom r
mask` represents an injective function `row : Fin r → Fin r`, then EVERY slot of `mask` must be
`some` (zero occurrences of `const_f` can be replaced by `I`). -/
public theorem no_id_opt_of_injective_row {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {row : Fin r → Fin r} (hinj : Function.Injective row)
    {mask : Fin r → Option (Fin r)} (hmask : ∃ m, (mask m).isSome)
    (hrep : ∀ j, firstSomeFrom r mask j = row j) :
    ∀ j, (mask j).isSome := by
  intro j
  cases hj : mask j with
  | some _ => rfl
  | none =>
    exfalso
    have heq := firstSomeFrom_eq_succ_of_none hmask hj
    rw [hrep, hrep] at heq
    have hidx := hinj heq
    have hval := congrArg Fin.val hidx
    simp only [finAddMod_val, Nat.mod_eq_of_lt (by omega : 1 < r)] at hval
    by_cases htop : j.val + 1 < r
    · rw [Nat.mod_eq_of_lt htop] at hval; omega
    · have hj_eq : j.val + 1 = r := by omega
      rw [hj_eq, Nat.mod_self] at hval; omega

/-- Impossibility of `I`-optimization for any Latin square `M` of order `r ≥ 2` (and its
transpose): any valid mask table `masks` representing `M` must use all `r * r` `const_f` terms. -/
public theorem latinSquare_constFCount_eq_sq {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {M : Fin r → Fin r → Fin r} (hL : IsLatinSquare r M)
    {masks : Fin r → Fin r → Option (Fin r)}
    (hmasks : ∀ i, ∃ k, (masks i k).isSome)
    (hrep : ∀ i j, firstSomeFrom r (masks i) j = M i j) :
    optBinaryConstFCount r masks = r * r := by
  have hall : ∀ i j, (masks i j).isSome := fun i ↦
    no_id_opt_of_injective_row hr (hL.1 i).1 (hmasks i) (hrep i)
  have hrow : ∀ i, countSome ((List.finRange r).map (masks i)) = r := by
    intro i
    have haux : ∀ (l : List (Fin r)), (∀ j ∈ l, (masks i j).isSome) →
        countSome (l.map (masks i)) = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        have ha := hl a List.mem_cons_self
        cases hma : masks i a with
        | none => simp [hma] at ha
        | some c =>
          simp only [List.map_cons, hma, countSome, List.length_cons,
            ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
    simpa using haux (List.finRange r) (fun j _ ↦ hall i j)
  have hsum : ∀ (l : List (Fin r)), (l.map fun _ ↦ r).sum = l.length * r := by
    intro l
    induction l with
    | nil => simp
    | cons _ l ih => simp [Nat.succ_mul, Nat.add_comm]
  unfold optBinaryConstFCount
  have hmap_eq : ((List.finRange r).map fun i ↦ countSome ((List.finRange r).map (masks i))) =
      (List.finRange r).map fun _ ↦ r := by
    apply List.map_congr_left
    intro i _; exact hrow i
  rw [hmap_eq, hsum, List.length_finRange]

/-- The `5 × 5` Latin square from Section 4.2.1 (`main.tex:539-553`). -/
@[expose] public def latinSquare5 : Fin 5 → Fin 5 → Fin 5
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨4, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨3, by decide⟩

/-- `latinSquare5` (`main.tex:539-553`) is a Latin square. -/
public theorem isLatinSquare_latinSquare5 : IsLatinSquare 5 latinSquare5 := by
  constructor
  · intro i
    refine ⟨?_, ?_⟩
    · intro a b hab; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [latinSquare5]
    · intro y; fin_cases i <;> fin_cases y <;> decide
  · intro j
    refine ⟨?_, ?_⟩
    · intro a b hab; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all [latinSquare5]
    · intro y; fin_cases j <;> fin_cases y <;> decide

/-- Neither `latinSquare5` nor its transpose admits any `I`-substitution optimization
(`main.tex:537`): every valid mask table uses all `25` `const_f` terms. -/
public theorem latinSquare5_no_id_opt
    {masks : Fin 5 → Fin 5 → Option (Fin 5)}
    (hmasks : ∀ i, ∃ k, (masks i k).isSome)
    (hrep : (∀ i j, firstSomeFrom 5 (masks i) j = latinSquare5 i j) ∨
      (∀ i j, firstSomeFrom 5 (masks i) j = latinSquare5 j i)) :
    optBinaryConstFCount 5 masks = 25 := by
  rcases hrep with hM | hMT
  · exact latinSquare_constFCount_eq_sq (by omega) isLatinSquare_latinSquare5 hmasks hM
  · exact latinSquare_constFCount_eq_sq (by omega)
      ⟨isLatinSquare_latinSquare5.2, isLatinSquare_latinSquare5.1⟩ hmasks hMT

end Papers.arxiv_2603_25337
