module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16335.Algorithm
public import Papers.arxiv_2602_16335.Certificate
public import Papers.arxiv_2602_16335.Encoding
public import Papers.arxiv_2602_16335.IntervalCert
public import Papers.arxiv_2602_16335.Uflia
public import Papers.arxiv_2602_16335.UfliaBridge

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Worked Examples, Non-Vacuity Witnesses, and Discrepancy Counterexamples

This module formalizes concrete examples from Stefan Ratschan, Anggha Nugraha, Mikoláš Janota,
and Marek Dančo, *Inductive Satisfiability Certification for Universal Quantifiers and
Uninterpreted Function Symbols* (`arXiv:2602.16335`), together with compiling counterexamples
demonstrating the two statement discrepancies documented in `README.md` (`## Formalization Notes`):

## Main definitions

- `perTermCounterexample`: valid fragment formula
  `(c = 1) ∧ ∀ x. (x ≠ 0 → f(x+c) = 0 ∧ f(x+1) = 1)`.
- `separateReqCounterexample`: valid fragment formula `(c = 1) ∧ ∀ x. 2*f(x+c) = f(x)`.
- `exampleFormula`: Example 1 (`ex:formula`, `main.tex:297-301`),
  `f(0) = 0 ∧ ∀ x. f(-2x + 3) = g(x) + f(-2x + c + 1) - c`.
- `invalidExampleBody`: Example 2 (`Invalid`, `main.tex:303-306`),
  `∀ x. f(2x + 3) = f(x + 1)`.
- `reqIllustration`: Example 4 (`ex:req-illustration`, `main.tex:583-636`),
  `∀ x. f(x + c + 3) + f(x + 4) + f(x + 1) = g(x + 2) + h(x)`.
- `inductionExample`: Example 5 (`main.tex:746-752`),
  `f(0) = 0 ∧ f(c) ≠ 0 ∧ ∀ x. f(x) = f(x + 1)`.
- `exp1Problem`: Equation (`eq:exp1`, `main.tex:860-862`),
  `f(4) = 7 ∧ ∀ x. f(x + 1) = f(x) + 1`.

## Main results

- `perTermCounterexample_refutes_literal_thm2`: refutes the literal per-term `Φ_prop` reading of
  Theorem 2 (`main.tex:573-577`, `656-665`), and `perTermCounterexample_terminates_unsat` shows
  that Algorithm 1 under the repaired per-symbol `Φ_prop` returns `Unsat`.
- `separateReqCounterexample_refutes_literal_thm3`: refutes the literal separate-satisfiability
  reading of Theorem 3 (`main.tex:579-580`, `731-734`).
- `exampleFormula_satisfies_jointReqPivot`, `exampleFormula_terminates_sat`,
  `exampleFormula_has_satCert`: joint non-vacuity witness on Example 1 (`main.tex:297-301`).
- `invalidExample_not_uniform`: confirms Example 2 (`main.tex:303-306`) violates the uniform
  coefficient requirement.
- `reqIllustration_iff`: exact `c ∈ (-2, 1)` characterization of Example 4 (`main.tex:634-635`).
- `inductionExample_unsat`, `inductionExample_finSat`, `inductionExample_nonTerminating`: full
  analysis of Example 5 (`main.tex:746-752`).
- `exp1Problem_terminates_sat`, `exp1Problem_unique_model`: infinite-model benchmark
  (`main.tex:860-862`).
-/

public section

namespace Papers.arxiv_2602_16335

/-! ### Discrepancy 1 counterexample: literal per-term `Φ_prop` (`main.tex:573-577`, `656-665`) -/

/-- The formula `(c = 1) ∧ ∀ x. (x ≠ 0 → f(x + c) = 0 ∧ f(x + 1) = 1)`, which lies in the UFLIA
fragment with uniform nonzero coefficient `c_f = 1`. -/
def perTermCounterexample : UfliaProblem Unit Unit where
  ground := .eq (.lin (.const ())) (.lin (.lit 1))
  ground_isGround := by simp
  body := .imp (.not (.eq (.lin .var) (.lin (.lit 0))))
    (.and (.eq (.app () (.add .var (.const ()))) (.lin (.lit 0)))
          (.eq (.app () (.add .var (.lit 1))) (.lin (.lit 1))))
  coeff _ := 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_imp, UfliaQF.ufApps_not, UfliaQF.ufApps_eq, UfliaQF.ufApps_and,
      UfliaTerm.ufApps_lin, UfliaTerm.ufApps_app, Finset.union_empty, Finset.empty_union,
      Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  coeff_ne_zero := by
    intro _ _ _
    decide

/-- **Discrepancy 1 counterexample (`main.tex:573-577`, `656-665`)**: on the non-empty interval
`B = [0, 0]`, the literal per-term interval extension premise (`psiPerTerm`) is satisfiable for
`perTermCounterexample`, yet `perTermCounterexample` is unsatisfiable. -/
theorem perTermCounterexample_refutes_literal_thm2 :
    let B : IntInterval := ⟨0, 0⟩
    B.IsNonempty ∧
    (∃ (ρ : Unit → ℤ) (fVal : Unit → ℤ → ℤ),
      perTermCounterexample.BaseSatisfiedBy B ρ fVal ∧
      (∃ S ⊆ perTermCounterexample.terms, perTermCounterexample.psiPerTerm B .pos S ρ) ∧
      (∃ S' ⊆ perTermCounterexample.terms, perTermCounterexample.psiPerTerm B .neg S' ρ)) ∧
    ¬ perTermCounterexample.IsSatisfiable := by
  let B : IntInterval := ⟨0, 0⟩
  have hB : B.IsNonempty := (IntInterval.isNonempty_iff B).mpr (le_refl 0)
  refine ⟨hB, ?_, ?_⟩
  · let ρ : Unit → ℤ := fun _ ↦ 1
    let fVal : Unit → ℤ → ℤ := fun _ _ ↦ 0
    let S : Finset (Unit × LinTerm Unit) := perTermCounterexample.terms
    have hBase : perTermCounterexample.BaseSatisfiedBy B ρ fVal := by
      rw [UfliaProblem.baseSatisfiedBy_iff]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · simp [perTermCounterexample, ρ]
      · rw [IntInterval.mem_iff] at hx
        dsimp only [B] at hx
        have hx0 : x = 0 := by omega
        simp [perTermCounterexample, hx0]
    have hExt : ∀ s : Sign, perTermCounterexample.phiExt s S ρ := by
      intro s
      rw [UfliaProblem.phiExt_iff]
      refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' _ ht' ↦ by simp [S] at ht'⟩
      simp only [S, UfliaProblem.terms_eq, perTermCounterexample, UfliaQF.ufApps_imp,
        UfliaQF.ufApps_not, UfliaQF.ufApps_eq, UfliaQF.ufApps_and, UfliaTerm.ufApps_lin,
        UfliaTerm.ufApps_app, Finset.union_empty, Finset.empty_union, Finset.mem_union,
        Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ρ]
    have hPropTerm : perTermCounterexample.phiPropPerTerm S ρ := by
      rw [UfliaProblem.phiPropPerTerm_iff]
      intro x u
      refine ⟨fun p ↦ if p = ((), .add .var (.const ())) then 0 else 1, ?_⟩
      have hmem1 : ((), LinTerm.add .var (.const ())) ∈ S := by
        simp [S, UfliaProblem.terms_eq, perTermCounterexample]
      have hmem2 : ((), LinTerm.add .var (.lit 1)) ∈ S := by
        simp [S, UfliaProblem.terms_eq, perTermCounterexample]
      have hne : ((), LinTerm.add .var (.lit 1)) ≠ ((), LinTerm.add .var (.const ())) := by
        intro h
        cases h
      simp [perTermCounterexample, hmem1, hmem2, hne]
    have hClash : ∀ s : Sign, perTermCounterexample.clashCond B s S ρ := by
      intro s
      rw [UfliaProblem.clashCond_iff]
      intro f t a _ ha
      rw [UfliaQF.mem_argsOf_iff] at ha
      simp [perTermCounterexample] at ha
    exact ⟨ρ, fVal, hBase,
      ⟨S, Finset.Subset.refl _, (UfliaProblem.psiPerTerm_iff _ _ _ _ _).mpr
        ⟨hExt .pos, hPropTerm, hClash .pos⟩⟩,
      ⟨S, Finset.Subset.refl _, (UfliaProblem.psiPerTerm_iff _ _ _ _ _).mpr
        ⟨hExt .neg, hPropTerm, hClash .neg⟩⟩⟩
  · intro hsat
    obtain ⟨ρ, fVal, h⟩ := (UfliaProblem.isSatisfiable_iff _).mp hsat
    rw [UfliaProblem.satisfiedBy_iff] at h
    have hc : ρ () = 1 := by simpa [perTermCounterexample] using h.1
    have h1 := h.2 1
    simp [perTermCounterexample, hc] at h1
    omega

/-- Under the repaired per-symbol `Φ_prop`, `perTermCounterexample` is finitely unsatisfiable
(`Z = {1}`) and Algorithm 1 terminates with `Unsat`. -/
theorem perTermCounterexample_terminates_unsat :
    TerminatesWith perTermCounterexample .unsat := by
  refine intervalCheck_terminates_unsat_of_finUnsat perTermCounterexample {1} ?_
  rintro ⟨ρ, fVal, hg, hZ⟩
  have hc : ρ () = 1 := by simpa [perTermCounterexample] using hg
  have h1 := hZ 1 (by simp)
  simp [perTermCounterexample, hc] at h1
  omega

/-! ### Discrepancy 2 counterexample: literal separate-satisfiability `ReqPivot`
(`main.tex:579-580`, `731-734`) -/

/-- The formula `(c = 1) ∧ ∀ x. 2 * f(x + c) = f(x)`, which lies in the UFLIA fragment with
uniform nonzero coefficient `c_f = 1`. -/
def separateReqCounterexample : UfliaProblem Unit Unit where
  ground := .eq (.lin (.const ())) (.lin (.lit 1))
  ground_isGround := by simp
  body := .eq (.smul 2 (.app () (.add .var (.const ())))) (.app () .var)
  coeff _ := 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_eq, UfliaTerm.ufApps_smul, UfliaTerm.ufApps_app, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  coeff_ne_zero := by
    intro _ _ _
    decide

/-- **Discrepancy 2 counterexample (`main.tex:579-580`, `731-734`)**: `separateReqCounterexample`
is satisfiable and satisfies the literal separate-satisfiability `ReqPivot` condition (even with
repaired per-symbol `Φ_prop`), yet Algorithm 1 diverges and never returns `Sat`. -/
theorem separateReqCounterexample_refutes_literal_thm3 :
    separateReqCounterexample.IsSatisfiable ∧
    separateReqCounterexample.SatisfiesReqPivotSeparate ∧
    NonTerminating separateReqCounterexample ∧
    ¬ TerminatesWith separateReqCounterexample .sat := by
  have hSat : separateReqCounterexample.IsSatisfiable := by
    rw [UfliaProblem.isSatisfiable_iff]
    refine ⟨fun _ ↦ 1, fun _ _ ↦ 0, (UfliaProblem.satisfiedBy_iff _ _ _).mpr ⟨?_, fun x ↦ ?_⟩⟩
    · simp [separateReqCounterexample]
    · simp [separateReqCounterexample]
  have hSep : separateReqCounterexample.SatisfiesReqPivotSeparate := by
    rw [UfliaProblem.satisfiesReqPivotSeparate_iff]
    let S := separateReqCounterexample.terms
    refine ⟨S, S, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ 0, (UfliaProblem.phiExt_iff _ _ _ _).mpr ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_,
        fun _ _ _ _ ht' ↦ by simp [S] at ht'⟩⟩
      simp only [S, UfliaProblem.terms_eq, separateReqCounterexample, UfliaQF.ufApps_eq,
        UfliaTerm.ufApps_smul, UfliaTerm.ufApps_app, Finset.mem_union, Finset.mem_singleton,
        Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · refine ⟨fun _ ↦ 0, (UfliaProblem.phiProp_iff _ _ _).mpr fun x u ↦ ⟨fun _ ↦ 0, ?_⟩⟩
      have h1 : ((), LinTerm.add .var (.const ())) ∈ S := by
        simp [S, UfliaProblem.terms_eq, separateReqCounterexample]
      have h2 : ((), LinTerm.var) ∈ S := by
        simp [S, UfliaProblem.terms_eq, separateReqCounterexample]
      simp [separateReqCounterexample, h1, h2]
    · refine ⟨fun _ ↦ 0, (UfliaProblem.phiExt_iff _ _ _ _).mpr ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_,
        fun _ _ _ _ ht' ↦ by simp [S] at ht'⟩⟩
      simp only [S, UfliaProblem.terms_eq, separateReqCounterexample, UfliaQF.ufApps_eq,
        UfliaTerm.ufApps_smul, UfliaTerm.ufApps_app, Finset.mem_union, Finset.mem_singleton,
        Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · refine ⟨fun _ ↦ 0, (UfliaProblem.phiProp_iff _ _ _).mpr fun x u ↦ ⟨fun _ ↦ 0, ?_⟩⟩
      have h1 : ((), LinTerm.add .var (.const ())) ∈ S := by
        simp [S, UfliaProblem.terms_eq, separateReqCounterexample]
      have h2 : ((), LinTerm.var) ∈ S := by
        simp [S, UfliaProblem.terms_eq, separateReqCounterexample]
      simp [separateReqCounterexample, h1, h2]
  have hNoExt : ∀ n : ℕ, ¬ separateReqCounterexample.extSat n := by
    intro n hext
    obtain ⟨ρ, fVal, hBase, ⟨S, hS, hPos⟩, _⟩ := (UfliaProblem.extSat_iff _ _).mp hext
    rw [UfliaProblem.baseSatisfiedBy_iff] at hBase
    have hc : ρ () = 1 := by simpa [separateReqCounterexample] using hBase.1
    rw [UfliaProblem.psi_iff] at hPos
    let t1 : LinTerm Unit := .add .var (.const ())
    let t2 : LinTerm Unit := .var
    have ht1T : ((), t1) ∈ separateReqCounterexample.terms := by
      simp [UfliaProblem.terms_eq, separateReqCounterexample, t1]
    have ht2T : ((), t2) ∈ separateReqCounterexample.terms := by
      simp [UfliaProblem.terms_eq, separateReqCounterexample, t2]
    by_cases h1 : ((), t1) ∈ S <;> by_cases h2 : ((), t2) ∈ S
    · have heq := ((UfliaProblem.phiExt_iff _ _ _ _).mp hPos.1).1 () t1 t2 h1 h2
      simp [t1, t2, hc] at heq
    · obtain ⟨v, hv⟩ := (UfliaProblem.phiProp_iff _ _ _).mp hPos.2.1 0 (fun _ ↦ 1)
      simp only [separateReqCounterexample, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_smul,
        UfliaTerm.evalReplaced_app] at hv
      change (2 * if ((), t1) ∈ S then v () else 1) = (if ((), t2) ∈ S then v () else 1) at hv
      simp only [h1, h2, ↓reduceIte] at hv
      omega
    · have hlt := ((UfliaProblem.phiExt_iff _ _ _ _).mp hPos.1).2 () t2 t1 h2
        (Finset.mem_sdiff.mpr ⟨ht1T, h1⟩)
      have hsign : ((separateReqCounterexample.coeffSign ()).mul .pos) = .pos := by
        rw [UfliaProblem.coeffSign_eq]
        simp [separateReqCounterexample, Sign.ofCoeff_eq_pos_of_pos]
      rw [hsign, Sign.lt_pos] at hlt
      simp [t1, t2, hc] at hlt
    · obtain ⟨v, hv⟩ := (UfliaProblem.phiProp_iff _ _ _).mp hPos.2.1 0
        (fun p ↦ if p = ((), t1) then 0 else 1)
      simp only [separateReqCounterexample, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_smul,
        UfliaTerm.evalReplaced_app] at hv
      change (2 * if ((), t1) ∈ S then v () else if ((), t1) = ((), t1) then 0 else 1) =
        (if ((), t2) ∈ S then v () else if ((), t2) = ((), t1) then 0 else 1) at hv
      have hne : ((), t2) ≠ ((), t1) := by
        intro heq
        dsimp only [t1, t2] at heq
        cases heq
      simp [h1, h2, hne] at hv
  have hDiv : NonTerminating separateReqCounterexample := by
    rw [nonTerminating_iff_forall]
    intro n
    exact ⟨separateReqCounterexample.baseSat_of_isSatisfiable hSat n, hNoExt n⟩
  have hNotSat : ¬ TerminatesWith separateReqCounterexample .sat := by
    rw [terminatesWith_sat_iff]
    rintro ⟨n, hn⟩
    exact hNoExt n hn
  exact ⟨hSat, hSep, hDiv, hNotSat⟩

/-! ### Example 1 (`ex:formula`, `main.tex:297-301`): Joint non-vacuity witness -/

/-- Example 1 (`ex:formula`, `main.tex:297-301`):
`f(0) = 0 ∧ ∀ x. f(-2x + 3) = g(x) + f(-2x + c + 1) - c`
(`false = f` with `c_f = -2`, `true = g` with `c_g = 1`, and constant `c`). -/
def exampleFormula : UfliaProblem Unit Bool where
  ground := .eq (.app false (.lit 0)) (.lin (.lit 0))
  ground_isGround := by simp
  body := .eq
    (.app false (.add (.smul (-2) .var) (.lit 3)))
    (.add (.add (.app true .var)
                (.app false (.add (.smul (-2) .var) (.add (.const ()) (.lit 1)))))
          (.neg (.lin (.const ()))))
  coeff
    | false => -2
    | true => 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_eq, UfliaTerm.ufApps_app, UfliaTerm.ufApps_add,
      UfliaTerm.ufApps_neg, UfliaTerm.ufApps_lin, Finset.union_empty, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  coeff_ne_zero := by
    intro f _ _
    cases f <;> decide

/-- Example 1 satisfies the joint `ReqPivot` condition (witnessing joint non-vacuity of
Theorems 1, 2, 3, and Property 3 with both negative and positive coefficients and an
uninterpreted constant). -/
theorem exampleFormula_satisfies_jointReqPivot : exampleFormula.SatisfiesReqPivotJoint := by
  rw [UfliaProblem.satisfiesReqPivotJoint_iff]
  let ρ : Unit → ℤ := fun _ ↦ 0
  let fVal : Bool → ℤ → ℤ := fun _ _ ↦ 0
  let tF1 : LinTerm Unit := .add (.smul (-2) .var) (.lit 3)
  let tF2 : LinTerm Unit := .add (.smul (-2) .var) (.add (.const ()) (.lit 1))
  let tG : LinTerm Unit := .var
  let S : Finset (Bool × LinTerm Unit) := {(false, tF2), (true, tG)}
  let S' : Finset (Bool × LinTerm Unit) := {(false, tF1), (true, tG)}
  have hSsub : S ⊆ exampleFormula.terms := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [UfliaProblem.terms_eq, exampleFormula, tF2, tG]
  have hS'sub : S' ⊆ exampleFormula.terms := by
    intro p hp
    simp only [S', Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [UfliaProblem.terms_eq, exampleFormula, tF1, tG]
  have hSat : exampleFormula.SatisfiedBy ρ fVal := by
    rw [UfliaProblem.satisfiedBy_iff]
    exact ⟨by simp [exampleFormula, fVal], fun x ↦ by simp [exampleFormula, ρ, fVal]⟩
  have hExtPos : exampleFormula.phiExt .pos S ρ := by
    rw [UfliaProblem.phiExt_iff]
    refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' ht ht' ↦ ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | cases h
    · rw [Finset.mem_sdiff] at ht'
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
      simp only [UfliaProblem.terms_eq, exampleFormula, UfliaQF.ufApps_eq, UfliaTerm.ufApps_app,
        UfliaTerm.ufApps_add, UfliaTerm.ufApps_neg, UfliaTerm.ufApps_lin, Finset.union_empty,
        Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at ht'
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ht'.1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · have hsign : ((exampleFormula.coeffSign false).mul .pos) = .neg := by
            rw [UfliaProblem.coeffSign_eq]
            simp [exampleFormula, Sign.ofCoeff_eq_neg_of_neg]
          rw [hsign, Sign.lt_neg]
          simp [tF2, ρ]
        · cases h
        · exfalso
          exact ht'.2 (by simp [S, tF2])
      · rcases ht'.1 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · cases h
        · exfalso
          exact ht'.2 (by simp [S, tG])
        · cases h
  have hPropPos : exampleFormula.phiProp S ρ := by
    rw [UfliaProblem.phiProp_iff]
    intro x u
    have hF1 : (false, tF1) ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
      have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
      simp [tF1, tF2] at h0
    have hF2 : (false, tF2) ∈ S := by simp [S]
    have hG : (true, tG) ∈ S := by simp [S]
    refine ⟨fun b ↦ match b with | false => u (false, tF1) | true => 0, ?_⟩
    simp only [exampleFormula, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_app,
      UfliaTerm.evalReplaced_add, UfliaTerm.evalReplaced_neg, UfliaTerm.evalReplaced_lin,
      LinTerm.eval_const]
    change (if (false, tF1) ∈ S then _ else _) =
      ((if (true, tG) ∈ S then _ else _) + (if (false, tF2) ∈ S then _ else _)) + -(ρ ())
    simp [hF1, hF2, hG, ρ, tF1]
  have hExtNeg : exampleFormula.phiExt .neg S' ρ := by
    rw [UfliaProblem.phiExt_iff]
    refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' ht ht' ↦ ?_⟩
    · simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | cases h
    · rw [Finset.mem_sdiff] at ht'
      simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
      simp only [UfliaProblem.terms_eq, exampleFormula, UfliaQF.ufApps_eq, UfliaTerm.ufApps_app,
        UfliaTerm.ufApps_add, UfliaTerm.ufApps_neg, UfliaTerm.ufApps_lin, Finset.union_empty,
        Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at ht'
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ht'.1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exfalso
          exact ht'.2 (by simp [S', tF1])
        · cases h
        · have hsign : ((exampleFormula.coeffSign false).mul .neg) = .pos := by
            rw [UfliaProblem.coeffSign_eq]
            simp [exampleFormula, Sign.ofCoeff_eq_neg_of_neg]
          rw [hsign, Sign.lt_pos]
          simp [tF1, ρ]
      · rcases ht'.1 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · cases h
        · exfalso
          exact ht'.2 (by simp [S', tG])
        · cases h
  have hPropNeg : exampleFormula.phiProp S' ρ := by
    rw [UfliaProblem.phiProp_iff]
    intro x u
    have hF1 : (false, tF1) ∈ S' := by simp [S']
    have hF2 : (false, tF2) ∉ S' := by
      simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
      have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
      simp [tF1, tF2] at h0
    have hG : (true, tG) ∈ S' := by simp [S']
    refine ⟨fun b ↦ match b with | false => u (false, tF2) | true => 0, ?_⟩
    simp only [exampleFormula, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_app,
      UfliaTerm.evalReplaced_add, UfliaTerm.evalReplaced_neg, UfliaTerm.evalReplaced_lin,
      LinTerm.eval_const]
    change (if (false, tF1) ∈ S' then _ else _) =
      ((if (true, tG) ∈ S' then _ else _) + (if (false, tF2) ∈ S' then _ else _)) + -(ρ ())
    simp [hF1, hF2, hG, ρ, tF2]
  exact ⟨ρ, fVal, S, S', hSsub, hS'sub, hSat, hExtPos, hPropPos, hExtNeg, hPropNeg⟩

/-- Algorithm 1 terminates and returns `Sat` on Example 1 (`ex:formula`). -/
theorem exampleFormula_terminates_sat : TerminatesWith exampleFormula .sat :=
  intervalCheck_complete_of_jointReqPivot exampleFormula exampleFormula_satisfies_jointReqPivot

/-- Example 1 admits a genuine Section 5 `SatCert` with finite pre-satisfiability certificate `I`
for some symmetric interval `[-n, n]` (joint non-vacuity witness for Section 5 and Theorem 2). -/
theorem exampleFormula_has_satCert :
    ∃ (n : ℕ) (cert : SatCert (exampleFormula.toIntervalFormula (IntInterval.symm n))),
      cert.preCert.interp.IsFinite := by
  obtain ⟨n, hn⟩ := (terminatesWith_sat_iff exampleFormula).mp exampleFormula_terminates_sat
  obtain ⟨cert, hfin⟩ := interval_sat_cert exampleFormula (IntInterval.symm n)
    (IntInterval.symm_nonempty n) ((UfliaProblem.extSat_iff _ _).mp hn)
  exact ⟨n, cert, hfin⟩

/-! ### Example 2 (Invalid, `main.tex:303-306`): Non-uniform coefficients -/

/-- Quantifier-free body of Example 2 (`Invalid`, `main.tex:303-306`): `f(2x + 3) = f(x + 1)`. -/
def invalidExampleBody : UfliaQF Empty Unit :=
  .eq (.app () (.add (.smul 2 .var) (.lit 3))) (.app () (.add .var (.lit 1)))

/-- Example 2 (`main.tex:303-306`) does not belong to the UFLIA fragment: no single uniform
coefficient `c` matches both arguments of `f` (`2x + 3` and `x + 1`). -/
theorem invalidExample_not_uniform :
    ¬ ∃ coeff : Unit → ℤ,
        ∀ (f : Unit) (t : LinTerm Empty),
          (f, t) ∈ invalidExampleBody.ufApps → t.xCoeff = coeff f := by
  rintro ⟨coeff, h⟩
  have h1 := h () (.add (.smul 2 .var) (.lit 3)) (by simp [invalidExampleBody])
  have h2 := h () (.add .var (.lit 1)) (by simp [invalidExampleBody])
  simp at h1 h2
  omega

/-! ### Example 4 (`ex:req-illustration`, `main.tex:583-636`) -/

/-- Example 4 (`ex:req-illustration`, `main.tex:583-636`):
`∀ x. f(x + c + 3) + f(x + 4) + f(x + 1) = g(x + 2) + h(x)`
(`0 = f`, `1 = g`, `2 = h`, all coefficients `+1`). -/
def reqIllustration : UfliaProblem Unit (Fin 3) where
  ground := .verum
  ground_isGround := by simp
  body := .eq
    (.add (.add (.app 0 (.add .var (.add (.const ()) (.lit 3))))
                (.app 0 (.add .var (.lit 4))))
          (.app 0 (.add .var (.lit 1))))
    (.add (.app 1 (.add .var (.lit 2))) (.app 2 .var))
  coeff _ := 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_eq, UfliaTerm.ufApps_add, UfliaTerm.ufApps_app, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq] at ht
    rcases ht with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp
  coeff_ne_zero := by
    intro _ _ _
    decide

/-- **Example 4 conclusion (`main.tex:634-635`)**: for `S = {f(x+4), g(x+2)}` and
`S' = {f(x+1), h(x)}`, `reqIllustration` satisfies the `ReqPivot` conditions at `ρ` iff
`-2 < ρ () ∧ ρ () < 1`. -/
theorem reqIllustration_iff (ρ : Unit → ℤ) :
    let S : Finset (Fin 3 × LinTerm Unit) :=
      {(0, .add .var (.lit 4)), (1, .add .var (.lit 2))}
    let S' : Finset (Fin 3 × LinTerm Unit) :=
      {(0, .add .var (.lit 1)), (2, .var)}
    (reqIllustration.phiExt .pos S ρ ∧ reqIllustration.phiProp S ρ ∧
     reqIllustration.phiExt .neg S' ρ ∧ reqIllustration.phiProp S' ρ) ↔
    (-2 < ρ () ∧ ρ () < 1) := by
  intro S S'
  let t1 : LinTerm Unit := .add .var (.add (.const ()) (.lit 3))
  let t2 : LinTerm Unit := .add .var (.lit 4)
  let t3 : LinTerm Unit := .add .var (.lit 1)
  let t4 : LinTerm Unit := .add .var (.lit 2)
  let t5 : LinTerm Unit := .var
  have ht1NotS : ((0 : Fin 3), t1) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
    have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
    simp [t1] at h0
  have ht3NotS : ((0 : Fin 3), t3) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
    have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
    simp [t3] at h0
  have ht5NotS : ((2 : Fin 3), t5) ∉ S := by
    simp [S]
  have ht1NotS' : ((0 : Fin 3), t1) ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
    have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
    simp [t1] at h0
  have ht2NotS' : ((0 : Fin 3), t2) ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h.1⟩
    have h0 := congrArg (fun t : LinTerm Unit ↦ t.eval (fun _ ↦ 0) 0) h.2
    simp [t2] at h0
  have ht4NotS' : ((1 : Fin 3), t4) ∉ S' := by
    simp [S']
  have hsignPos : ((reqIllustration.coeffSign 0).mul .pos) = .pos := by
    rw [UfliaProblem.coeffSign_eq]
    simp [reqIllustration, Sign.ofCoeff_eq_pos_of_pos]
  have hsignNeg : ((reqIllustration.coeffSign 0).mul .neg) = .neg := by
    rw [UfliaProblem.coeffSign_eq]
    simp [reqIllustration, Sign.ofCoeff_eq_pos_of_pos]
  constructor
  · rintro ⟨hExtPos, _, hExtNeg, _⟩
    have hlt1 := ((UfliaProblem.phiExt_iff _ _ _ _).mp hExtPos).2 0 t2 t1 (by simp [S, t2])
      (Finset.mem_sdiff.mpr ⟨by simp [UfliaProblem.terms_eq, reqIllustration, t1], ht1NotS⟩)
    rw [hsignPos, Sign.lt_pos] at hlt1
    have hlt2 := ((UfliaProblem.phiExt_iff _ _ _ _).mp hExtNeg).2 0 t3 t1 (by simp [S', t3])
      (Finset.mem_sdiff.mpr ⟨by simp [UfliaProblem.terms_eq, reqIllustration, t1], ht1NotS'⟩)
    rw [hsignNeg, Sign.lt_neg] at hlt2
    simp only [t1, t2, t3, LinTerm.eval_add, LinTerm.eval_var, LinTerm.eval_const,
      LinTerm.eval_lit] at hlt1 hlt2
    omega
  · rintro ⟨hgt, hlt⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [UfliaProblem.phiExt_iff]
      refine ⟨fun f a b ha hb ↦ ?_, fun f a b ha hb ↦ ?_⟩
      · simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
          first | rfl | cases h
      · rw [Finset.mem_sdiff] at hb
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha
        simp only [UfliaProblem.terms_eq, reqIllustration, UfliaQF.ufApps_eq, UfliaTerm.ufApps_add,
          UfliaTerm.ufApps_app, Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at hb
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hsignPos, Sign.lt_pos]
          rcases hb.1 with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | (⟨h, _⟩ | ⟨h, _⟩)
          · simp; omega
          · exact absurd (by simp [S]) hb.2
          · simp
          · cases h
          · cases h
        · rcases hb.1 with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | (⟨_, rfl⟩ | ⟨h, _⟩)
          · cases h
          · cases h
          · cases h
          · exact absurd (by simp [S]) hb.2
          · cases h
    · rw [UfliaProblem.phiProp_iff]
      intro x u
      refine ⟨fun i ↦ match i with
        | 0 => u (2, t5) - u (0, t1) - u (0, t3)
        | 1 => 0
        | 2 => 0, ?_⟩
      have h2S : ((0 : Fin 3), t2) ∈ S := by simp [S, t2]
      have h4S : ((1 : Fin 3), t4) ∈ S := by simp [S, t4]
      simp only [reqIllustration, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_add,
        UfliaTerm.evalReplaced_app]
      change ((if ((0 : Fin 3), t1) ∈ S then _ else _) +
              (if ((0 : Fin 3), t2) ∈ S then _ else _)) +
             (if ((0 : Fin 3), t3) ∈ S then _ else _) =
             (if ((1 : Fin 3), t4) ∈ S then _ else _) +
             (if ((2 : Fin 3), t5) ∈ S then _ else _)
      simp only [ht1NotS, h2S, ht3NotS, h4S, ht5NotS, ↓reduceIte]
      dsimp only [t1, t3, t5]
      omega
    · rw [UfliaProblem.phiExt_iff]
      refine ⟨fun f a b ha hb ↦ ?_, fun f a b ha hb ↦ ?_⟩
      · simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
          first | rfl | cases h
      · rw [Finset.mem_sdiff] at hb
        simp only [S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha
        simp only [UfliaProblem.terms_eq, reqIllustration, UfliaQF.ufApps_eq, UfliaTerm.ufApps_add,
          UfliaTerm.ufApps_app, Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at hb
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hsignNeg, Sign.lt_neg]
          rcases hb.1 with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | (⟨h, _⟩ | ⟨h, _⟩)
          · simp; omega
          · simp
          · exact absurd (by simp [S']) hb.2
          · cases h
          · cases h
        · rcases hb.1 with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, rfl⟩)
          · cases h
          · cases h
          · cases h
          · cases h
          · exact absurd (by simp [S']) hb.2
    · rw [UfliaProblem.phiProp_iff]
      intro x u
      refine ⟨fun i ↦ match i with
        | 0 => u (1, t4) - u (0, t1) - u (0, t2)
        | 1 => 0
        | 2 => 0, ?_⟩
      have h3S' : ((0 : Fin 3), t3) ∈ S' := by simp [S', t3]
      have h5S' : ((2 : Fin 3), t5) ∈ S' := by simp [S', t5]
      simp only [reqIllustration, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_add,
        UfliaTerm.evalReplaced_app]
      change ((if ((0 : Fin 3), t1) ∈ S' then _ else _) +
              (if ((0 : Fin 3), t2) ∈ S' then _ else _)) +
             (if ((0 : Fin 3), t3) ∈ S' then _ else _) =
             (if ((1 : Fin 3), t4) ∈ S' then _ else _) +
             (if ((2 : Fin 3), t5) ∈ S' then _ else _)
      simp only [ht1NotS', ht2NotS', h3S', ht4NotS', h5S', ↓reduceIte]
      dsimp only [t1, t2, t4]
      omega

/-! ### Example 5 (`main.tex:746-752`): Formula requiring induction -/

/-- Example 5 (`main.tex:746-752`): `f(0) = 0 ∧ f(c) ≠ 0 ∧ ∀ x. f(x) = f(x + 1)`. -/
def inductionExample : UfliaProblem Unit Unit where
  ground := .and (.eq (.app () (.lit 0)) (.lin (.lit 0)))
                 (.not (.eq (.app () (.const ())) (.lin (.lit 0))))
  ground_isGround := by simp
  body := .eq (.app () .var) (.app () (.add .var (.lit 1)))
  coeff _ := 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_eq, UfliaTerm.ufApps_app, Finset.mem_union, Finset.mem_singleton,
      Prod.mk.injEq] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  coeff_ne_zero := by
    intro _ _ _
    decide

/-- Example 5 is unsatisfiable in standard integer arithmetic (`main.tex:751`). -/
theorem inductionExample_unsat : ¬ inductionExample.IsSatisfiable := by
  intro hsat
  obtain ⟨ρ, fVal, h⟩ := (UfliaProblem.isSatisfiable_iff _).mp hsat
  rw [UfliaProblem.satisfiedBy_iff] at h
  have hg : fVal () 0 = 0 ∧ fVal () (ρ ()) ≠ 0 := by
    simpa [inductionExample] using h.1
  have h0 : fVal () 0 = 0 := hg.1
  have hc : fVal () (ρ ()) ≠ 0 := hg.2
  have hstep : ∀ x : ℤ, fVal () x = fVal () (x + 1) := by
    intro x
    simpa [inductionExample] using h.2 x
  have hall : ∀ x : ℤ, fVal () x = 0 := by
    intro x
    induction x using Int.induction_on with
    | zero => exact h0
    | succ n ih => rw [← hstep n, ih]
    | pred n ih =>
      have h' := hstep (-(n : ℤ) - 1)
      have heq : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      rw [heq] at h'
      rw [h', ih]
  exact hc (hall (ρ ()))

/-- Every finite set of instantiations of Example 5 is satisfiable (`main.tex:751`). -/
theorem inductionExample_finSat (Z : Finset ℤ) :
    ∃ (ρ : Unit → ℤ) (fVal : Unit → ℤ → ℤ),
      inductionExample.ground.eval ρ fVal 0 ∧ ∀ z ∈ Z, inductionExample.body.eval ρ fVal z := by
  let M : ℕ := Z.sup Int.natAbs
  let cVal : ℤ := (M : ℤ) + 2
  refine ⟨fun _ ↦ cVal, fun _ n ↦ if n = cVal then 1 else 0, ?_, ?_⟩
  · have h0ne : (0 : ℤ) ≠ cVal := by
      dsimp only [cVal]
      omega
    simp [inductionExample, h0ne]
  · intro z hz
    have hle : z.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hz
    have hne1 : z ≠ cVal := by
      dsimp only [cVal]
      omega
    have hne2 : z + 1 ≠ cVal := by
      dsimp only [cVal]
      omega
    simp [inductionExample, hne1, hne2]

/-- Algorithm 1 diverges (never terminates) on Example 5 (`main.tex:751`). -/
theorem inductionExample_nonTerminating : NonTerminating inductionExample := by
  rw [nonTerminating_iff_forall]
  intro n
  refine ⟨?_, fun hext ↦ inductionExample_unsat
    (intervalCheck_sound_sat inductionExample ((terminatesWith_sat_iff _).mpr ⟨n, hext⟩))⟩
  rw [UfliaProblem.baseSat_iff]
  obtain ⟨ρ, fVal, hg, hZ⟩ := inductionExample_finSat (IntInterval.symm n).toFinset
  refine ⟨ρ, fVal, (UfliaProblem.baseSatisfiedBy_iff _ _ _ _).mpr ⟨hg, fun x hx ↦ ?_⟩⟩
  exact hZ x ((IntInterval.mem_toFinset_iff _ x).mpr hx)

/-! ### Equation (`eq:exp1`, `main.tex:860-862`): Infinite-model benchmark -/

/-- Equation (`eq:exp1`, `main.tex:860-862`): `f(4) = 7 ∧ ∀ x. f(x + 1) = f(x) + 1`. -/
def exp1Problem : UfliaProblem Empty Unit where
  ground := .eq (.app () (.lit 4)) (.lin (.lit 7))
  ground_isGround := by simp
  body := .eq (.app () (.add .var (.lit 1))) (.add (.app () .var) (.lin (.lit 1)))
  coeff _ := 1
  uniform_coeff := by
    intro f t ht
    simp only [UfliaQF.ufApps_eq, UfliaTerm.ufApps_app, UfliaTerm.ufApps_add,
      UfliaTerm.ufApps_lin, Finset.union_empty, Finset.mem_union, Finset.mem_singleton,
      Prod.mk.injEq] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  coeff_ne_zero := by
    intro _ _ _
    decide

/-- Algorithm 1 terminates and returns `Sat` on `eq:exp1`
(`f(4) = 7 ∧ ∀ x. f(x + 1) = f(x) + 1`). -/
theorem exp1Problem_terminates_sat : TerminatesWith exp1Problem .sat := by
  apply intervalCheck_complete_of_jointReqPivot
  rw [UfliaProblem.satisfiesReqPivotJoint_iff]
  let ρ : Empty → ℤ := Empty.elim
  let fVal : Unit → ℤ → ℤ := fun _ n ↦ n + 3
  let S : Finset (Unit × LinTerm Empty) := {((), .add .var (.lit 1))}
  let S' : Finset (Unit × LinTerm Empty) := {((), .var)}
  have hSsub : S ⊆ exp1Problem.terms := by
    intro p hp
    simp only [S, Finset.mem_singleton] at hp
    subst hp
    simp [UfliaProblem.terms_eq, exp1Problem]
  have hS'sub : S' ⊆ exp1Problem.terms := by
    intro p hp
    simp only [S', Finset.mem_singleton] at hp
    subst hp
    simp [UfliaProblem.terms_eq, exp1Problem]
  have hSat : exp1Problem.SatisfiedBy ρ fVal := by
    rw [UfliaProblem.satisfiedBy_iff]
    exact ⟨by simp [exp1Problem, fVal], fun x ↦ by simp [exp1Problem, fVal]; omega⟩
  have hsignPos : ((exp1Problem.coeffSign ()).mul .pos) = .pos := by
    rw [UfliaProblem.coeffSign_eq]
    simp [exp1Problem, Sign.ofCoeff_eq_pos_of_pos]
  have hsignNeg : ((exp1Problem.coeffSign ()).mul .neg) = .neg := by
    rw [UfliaProblem.coeffSign_eq]
    simp [exp1Problem, Sign.ofCoeff_eq_pos_of_pos]
  have hExtPos : exp1Problem.phiExt .pos S ρ := by
    rw [UfliaProblem.phiExt_iff]
    refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' ht ht' ↦ ?_⟩
    · simp only [S, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rw [h₁.2, h₂.2]
    · rw [Finset.mem_sdiff] at ht'
      simp only [S, Finset.mem_singleton, Prod.mk.injEq] at ht
      simp only [UfliaProblem.terms_eq, exp1Problem, UfliaQF.ufApps_eq, UfliaTerm.ufApps_app,
        UfliaTerm.ufApps_add, UfliaTerm.ufApps_lin, Finset.union_empty, Finset.mem_union,
        Finset.mem_singleton, Prod.mk.injEq] at ht'
      cases f
      rcases ht with ⟨_, rfl⟩
      rcases ht'.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact absurd (by simp [S]) ht'.2
      · rw [hsignPos, Sign.lt_pos]
        simp
  have hPropPos : exp1Problem.phiProp S ρ := by
    rw [UfliaProblem.phiProp_iff]
    intro x u
    have h1 : ((), LinTerm.add .var (.lit 1)) ∈ S := by simp [S]
    have h2 : ((), LinTerm.var) ∉ S := by
      simp only [S, Finset.mem_singleton, Prod.mk.injEq, not_and]
      intro _ h
      cases h
    refine ⟨fun _ ↦ u ((), .var) + 1, ?_⟩
    simp [exp1Problem, h1, h2]
  have hExtNeg : exp1Problem.phiExt .neg S' ρ := by
    rw [UfliaProblem.phiExt_iff]
    refine ⟨fun f t₁ t₂ h₁ h₂ ↦ ?_, fun f t t' ht ht' ↦ ?_⟩
    · simp only [S', Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rw [h₁.2, h₂.2]
    · rw [Finset.mem_sdiff] at ht'
      simp only [S', Finset.mem_singleton, Prod.mk.injEq] at ht
      simp only [UfliaProblem.terms_eq, exp1Problem, UfliaQF.ufApps_eq, UfliaTerm.ufApps_app,
        UfliaTerm.ufApps_add, UfliaTerm.ufApps_lin, Finset.union_empty, Finset.mem_union,
        Finset.mem_singleton, Prod.mk.injEq] at ht'
      cases f
      rcases ht with ⟨_, rfl⟩
      rcases ht'.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [hsignNeg, Sign.lt_neg]
        simp
      · exact absurd (by simp [S']) ht'.2
  have hPropNeg : exp1Problem.phiProp S' ρ := by
    rw [UfliaProblem.phiProp_iff]
    intro x u
    have h1 : ((), LinTerm.add .var (.lit 1)) ∉ S' := by
      simp only [S', Finset.mem_singleton, Prod.mk.injEq, not_and]
      intro _ h
      cases h
    have h2 : ((), LinTerm.var) ∈ S' := by simp [S']
    refine ⟨fun _ ↦ u ((), .add .var (.lit 1)) - 1, ?_⟩
    simp only [exp1Problem, UfliaQF.evalReplaced_eq, UfliaTerm.evalReplaced_app,
      UfliaTerm.evalReplaced_add, UfliaTerm.evalReplaced_lin, h1, h2, ↓reduceIte, LinTerm.eval_lit]
    omega
  exact ⟨ρ, fVal, S, S', hSsub, hS'sub, hSat, hExtPos, hPropPos, hExtNeg, hPropNeg⟩

/-- Every model of `eq:exp1` satisfies `f(n) = n + 3` for all `n : ℤ` (hence has infinite range). -/
theorem exp1Problem_unique_model {ρ : Empty → ℤ} {fVal : Unit → ℤ → ℤ}
    (h : exp1Problem.SatisfiedBy ρ fVal) (n : ℤ) : fVal () n = n + 3 := by
  rw [UfliaProblem.satisfiedBy_iff] at h
  have h4 : fVal () 4 = 7 := by simpa [exp1Problem] using h.1
  have hstep : ∀ x : ℤ, fVal () (x + 1) = fVal () x + 1 := by
    intro x
    simpa [exp1Problem] using h.2 x
  have hdiff : ∀ k : ℤ, fVal () (4 + k) = 7 + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h4
    | succ m ih =>
      have heq : 4 + ((m : ℤ) + 1) = (4 + (m : ℤ)) + 1 := by omega
      rw [heq, hstep, ih]
      omega
    | pred m ih =>
      have h' := hstep (4 + (-(m : ℤ) - 1))
      have heq : 4 + (-(m : ℤ) - 1) + 1 = 4 + -(m : ℤ) := by omega
      rw [heq, ih] at h'
      omega
  have hn := hdiff (n - 4)
  have heq : 4 + (n - 4) = n := by omega
  rw [heq] at hn
  omega

end Papers.arxiv_2602_16335
