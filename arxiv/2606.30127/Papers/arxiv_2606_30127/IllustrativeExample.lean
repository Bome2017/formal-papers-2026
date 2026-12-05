module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carsten Fuhs, "Beyond Absolute Positiveness
   for Universally Quantified Non-Linear Polynomial Constraints", arXiv:2606.30127,
   https://arxiv.org/abs/2606.30127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2606_30127.TermRewriting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Illustrative Example, Termination Proof, and Degree-2 `{0, 1}` Impossibility

This module formalizes the complete Section 2 Example (`\label{sec:illustrative}`, `main.tex`
lines 169–286) and the Section 5 non-monotonicity remark (`main.tex`, lines 441–444) of
Carsten Fuhs, "Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial
Constraints" (`arXiv:2606.30127`).

## Main definitions

* `illustrativeLang`: the signature `ℱ = {a, s, g, c}` with arities `0, 1, 2, 6`.
* `illustrativeRule`, `illustrativeTRS`: the rewrite rule
  `g(s(x), a) → c(s(s(x)), x, x, x, x, x)`.
* `illustrativeInterp`: the strictly monotonic degree-2 `{0, 1}`-coefficient polynomial
  interpretation `𝒜` (`main.tex` lines 191–194).
* `illustrativeDiffPoly`: the difference polynomial `[g(s(x), a)]_𝒜 - [c(s(s(x)), x, …, x)]_𝒜`.

## Main results

* `illustrativeInterp_strictlyMonotonic`, `illustrativeInterp_totalDegree_le_two`,
  `illustrativeInterp_coeffs_zero_one`: properties of `𝒜`.
* `illustrativeDiffPoly_eq`: `[g(s(x), a)]_𝒜 - [c(s(s(x)), x, …, x)]_𝒜 = 2 - 2 x + x²`.
* `not_isAbsPosStrict_illustrativeDiffPoly`: conventional absolute positiveness fails.
* `caseSplit_illustrativeDiffPoly_shift`: substituting `x ↦ x + 1` yields `1 + x²`.
* `isAbsPosFromStrict_one_illustrativeDiffPoly`, `illustrativeInterp_orients_rule`,
  `illustrativeTRS_terminating`: the threshold-`1` case split certifies the constraint and
  yields a direct termination proof for `\label{illustrative:rule}`.
* `no_deg_le_two_zero_one_absPos_interp`, `no_deg_le_two_zero_one_absPosStrict_interp`:
  no strictly monotonic polynomial interpretation over `ℕ` of total degree `≤ 2` with
  coefficients in `{0, 1}` can certify `\label{illustrative:polt}` directly via conventional
  absolute positiveness (`main.tex` lines 276–284).
* `illustrativeDiffPoly_eval_012`, `illustrativeDiffPoly_not_monotone`: Section 5 observation
  (`main.tex` lines 441–444) that `p(0) = 2`, `p(1) = 1`, `p(2) = 2`, so `p` is non-monotonic.
-/

public section

namespace Papers.arxiv_2606_30127

open FirstOrder MvPolynomial

/-! ### Signature and rewrite rule -/

/-- The four function symbols of the Section 2 signature `ℱ = {a, s, g, c}` (`main.tex`,
line 189), indexed by their arities `a : 0`, `s : 1`, `g : 2`, `c : 6`. -/
inductive IllustrativeSym : ℕ → Type
  | /-- Constant symbol `a` (arity `0`). -/
    a : IllustrativeSym 0
  | /-- Unary function symbol `s` (arity `1`). -/
    s : IllustrativeSym 1
  | /-- Binary function symbol `g` (arity `2`). -/
    g : IllustrativeSym 2
  | /-- Six-ary function symbol `c` (arity `6`). -/
    c : IllustrativeSym 6
  deriving DecidableEq

/-- The signature `ℱ = {a, s, g, c}` of Section 2 (`main.tex`, line 189), with arities
`a : 0`, `s : 1`, `g : 2`, and `c : 6`. -/
@[expose]
def illustrativeLang : FirstOrder.Language.{0, 0} where
  Functions := IllustrativeSym
  Relations _ := PEmpty

/-- Constant symbol `a` (arity `0`). -/
def symA : illustrativeLang.Functions 0 := .a

/-- Unary function symbol `s` (arity `1`). -/
def symS : illustrativeLang.Functions 1 := .s

/-- Binary function symbol `g` (arity `2`). -/
def symG : illustrativeLang.Functions 2 := .g

/-- Six-ary function symbol `c` (arity `6`). -/
def symC : illustrativeLang.Functions 6 := .c

/-- Term constructor for the constant `a`. -/
def termA {V : Type*} : illustrativeLang.Term V :=
  .func symA Fin.elim0

/-- Term constructor for `s(t)`. -/
def termS {V : Type*} (t : illustrativeLang.Term V) : illustrativeLang.Term V :=
  .func symS ![t]

/-- Term constructor for `g(t₁, t₂)`. -/
def termG {V : Type*} (t₁ t₂ : illustrativeLang.Term V) : illustrativeLang.Term V :=
  .func symG ![t₁, t₂]

/-- Term constructor for `c(t₁, t₂, t₃, t₄, t₅, t₆)`. -/
def termC {V : Type*} (t₁ t₂ t₃ t₄ t₅ t₆ : illustrativeLang.Term V) : illustrativeLang.Term V :=
  .func symC ![t₁, t₂, t₃, t₄, t₅, t₆]

/-- Left-hand side `g(s(x), a)` of the illustrative rewrite rule (`main.tex`, line 173). -/
def illustrativeLhs {V : Type*} (x : V) : illustrativeLang.Term V :=
  termG (termS (.var x)) termA

/-- Right-hand side `c(s(s(x)), x, x, x, x, x)` of the illustrative rewrite rule
(`main.tex`, line 173). -/
def illustrativeRhs {V : Type*} (x : V) : illustrativeLang.Term V :=
  termC (termS (termS (.var x))) (.var x) (.var x) (.var x) (.var x) (.var x)

/-- The illustrative rewrite rule `g(s(x), a) → c(s(s(x)), x, x, x, x, x)`
(`\label{illustrative:rule}`, `main.tex`, line 173). -/
def illustrativeRule {V : Type*} (x : V) : RewriteRule illustrativeLang V :=
  ⟨illustrativeLhs x, illustrativeRhs x⟩

/-- The single-rule TRS consisting of `illustrativeRule x`. -/
def illustrativeTRS {V : Type*} (x : V) : TRS illustrativeLang V :=
  {illustrativeRule x}

private lemma term_subst_var {L : FirstOrder.Language} {V : Type*} (t : L.Term V) :
    t.subst FirstOrder.Language.Term.var = t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp [FirstOrder.Language.Term.subst, ih]

/-- Non-vacuity witness for `Rewrites (illustrativeTRS x)`: the rule performs concrete root and
contextual rewrite steps. -/
theorem illustrativeTRS_rewrites_witness {V : Type*} (x : V) :
    Rewrites (illustrativeTRS x) (illustrativeLhs x) (illustrativeRhs x) ∧
      Rewrites (illustrativeTRS x) (termS (illustrativeLhs x)) (termS (illustrativeRhs x)) := by
  have hroot : Rewrites (illustrativeTRS x) (illustrativeLhs x) (illustrativeRhs x) := by
    have hstep := Rewrites.rule (R := illustrativeTRS x)
      (r := illustrativeRule x) (Set.mem_singleton _) FirstOrder.Language.Term.var
    simpa [illustrativeRule, term_subst_var] using hstep
  refine ⟨hroot, ?_⟩
  refine Rewrites.cong symS ![illustrativeLhs x] ![illustrativeRhs x] 0 ?_ ?_
  · simpa using hroot
  · intro j hj
    exact absurd (Subsingleton.elim j 0) hj

/-! ### The concrete polynomial interpretation `𝒜` (`main.tex`, lines 191–195) -/

/-- Interpretation polynomial `a_𝒜 = 1`. -/
noncomputable def polyA : MvPolynomial (Fin 0) ℤ := 1

/-- Interpretation polynomial `s_𝒜(x₁) = 1 + x₁`. -/
noncomputable def polyS : MvPolynomial (Fin 1) ℤ := 1 + X 0

/-- Interpretation polynomial `g_𝒜(x₁, x₂) = x₁ + x₁ x₂ + x₁² + x₂`. -/
noncomputable def polyG : MvPolynomial (Fin 2) ℤ := X 0 + X 0 * X 1 + X 0 ^ 2 + X 1

/-- Interpretation polynomial `c_𝒜(x₁, …, x₆) = x₁ + x₂ + x₃ + x₄ + x₅ + x₆`. -/
noncomputable def polyC : MvPolynomial (Fin 6) ℤ :=
  X 0 + X 1 + X 2 + X 3 + X 4 + X 5

private lemma isAbsPosWeak_polyA : IsAbsPosWeak polyA :=
  isAbsPosWeak_one

private lemma isAbsPosWeak_polyS : IsAbsPosWeak polyS :=
  isAbsPosWeak_one.add (isAbsPosWeak_X 0)

private lemma isAbsPosWeak_polyG : IsAbsPosWeak polyG :=
  (((isAbsPosWeak_X 0).add ((isAbsPosWeak_X 0).mul (isAbsPosWeak_X 1))).add
    ((isAbsPosWeak_X 0).pow 2)).add (isAbsPosWeak_X 1)

private lemma isAbsPosWeak_polyC : IsAbsPosWeak polyC :=
  (((((isAbsPosWeak_X 0).add (isAbsPosWeak_X 1)).add (isAbsPosWeak_X 2)).add
    (isAbsPosWeak_X 3)).add (isAbsPosWeak_X 4)).add (isAbsPosWeak_X 5)

/-- The concrete polynomial interpretation `𝒜` of Section 2 (`main.tex`, lines 187–195). -/
noncomputable def illustrativeInterp : PolyInterpretation illustrativeLang where
  interp f :=
    match f with
    | .a => polyA
    | .s => polyS
    | .g => polyG
    | .c => polyC
  nonneg f :=
    match f with
    | .a => isAbsPosWeak_polyA.isNonnegOnNat
    | .s => isAbsPosWeak_polyS.isNonnegOnNat
    | .g => isAbsPosWeak_polyG.isNonnegOnNat
    | .c => isAbsPosWeak_polyC.isNonnegOnNat

/-- `illustrativeInterp` is strictly monotonic in every argument of every function symbol
(`main.tex`, line 187). -/
theorem illustrativeInterp_strictlyMonotonic : illustrativeInterp.IsStrictlyMonotonic := by
  rw [PolyInterpretation.isStrictlyMonotonic_iff]
  intro k f i x y hyx heq
  cases f with
  | a => exact Fin.elim0 i
  | s =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change evalNat polyS y < evalNat polyS x
    simp only [polyS, evalNat_add, evalNat_one, evalNat_X]
    omega
  | g =>
    change evalNat polyG y < evalNat polyG x
    simp only [polyG, evalNat_add, evalNat_mul, evalNat_pow, evalNat_X]
    match i with
    | 0 =>
      have h1 : x 1 = y 1 := heq 1 (by decide)
      rw [h1]
      nlinarith
    | 1 =>
      have h0 : x 0 = y 0 := heq 0 (by decide)
      rw [h0]
      nlinarith
  | c =>
    change evalNat polyC y < evalNat polyC x
    simp only [polyC, evalNat_add, evalNat_X]
    match i with
    | 0 =>
      have h1 := heq 1 (by decide)
      have h2 := heq 2 (by decide)
      have h3 := heq 3 (by decide)
      have h4 := heq 4 (by decide)
      have h5 := heq 5 (by decide)
      rw [h1, h2, h3, h4, h5]
      omega
    | 1 =>
      have h0 := heq 0 (by decide)
      have h2 := heq 2 (by decide)
      have h3 := heq 3 (by decide)
      have h4 := heq 4 (by decide)
      have h5 := heq 5 (by decide)
      rw [h0, h2, h3, h4, h5]
      omega
    | 2 =>
      have h0 := heq 0 (by decide)
      have h1 := heq 1 (by decide)
      have h3 := heq 3 (by decide)
      have h4 := heq 4 (by decide)
      have h5 := heq 5 (by decide)
      rw [h0, h1, h3, h4, h5]
      omega
    | 3 =>
      have h0 := heq 0 (by decide)
      have h1 := heq 1 (by decide)
      have h2 := heq 2 (by decide)
      have h4 := heq 4 (by decide)
      have h5 := heq 5 (by decide)
      rw [h0, h1, h2, h4, h5]
      omega
    | 4 =>
      have h0 := heq 0 (by decide)
      have h1 := heq 1 (by decide)
      have h2 := heq 2 (by decide)
      have h3 := heq 3 (by decide)
      have h5 := heq 5 (by decide)
      rw [h0, h1, h2, h3, h5]
      omega
    | 5 =>
      have h0 := heq 0 (by decide)
      have h1 := heq 1 (by decide)
      have h2 := heq 2 (by decide)
      have h3 := heq 3 (by decide)
      have h4 := heq 4 (by decide)
      rw [h0, h1, h2, h3, h4]
      omega

/-- Every symbol polynomial in `illustrativeInterp` has total degree at most `2`. -/
theorem illustrativeInterp_totalDegree_le_two {k : ℕ} (f : illustrativeLang.Functions k) :
    (illustrativeInterp.interp f).totalDegree ≤ 2 := by
  cases f with
  | a =>
    change polyA.totalDegree ≤ 2
    rw [polyA, totalDegree_one]
    exact Nat.zero_le 2
  | s =>
    change polyS.totalDegree ≤ 2
    rw [polyS]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_one]
      exact Nat.zero_le 2
    · rw [totalDegree_X]
      exact Nat.le_succ 1
  | g =>
    change polyG.totalDegree ≤ 2
    rw [polyG]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_X]
          exact Nat.le_succ 1
        · refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_X, totalDegree_X]
      · refine (totalDegree_pow _ _).trans ?_
        rw [totalDegree_X]
    · rw [totalDegree_X]
      exact Nat.le_succ 1
  | c =>
    change polyC.totalDegree ≤ 2
    rw [polyC]
    repeat (refine (totalDegree_add _ _).trans (max_le ?_ ?_))
    all_goals (rw [totalDegree_X]; exact Nat.le_succ 1)

/-- Every symbol polynomial in `illustrativeInterp` has coefficients in `{0, 1}`. -/
theorem illustrativeInterp_coeffs_zero_one {k : ℕ} (f : illustrativeLang.Functions k)
    (d : Fin k →₀ ℕ) :
    (illustrativeInterp.interp f).coeff d = 0 ∨ (illustrativeInterp.interp f).coeff d = 1 := by
  cases f with
  | a =>
    change polyA.coeff d = 0 ∨ polyA.coeff d = 1
    rw [polyA, coeff_one]
    split_ifs <;> simp
  | s =>
    change polyS.coeff d = 0 ∨ polyS.coeff d = 1
    have hadd : polyS.coeff d = (1 : MvPolynomial (Fin 1) ℤ).coeff d + (X 0).coeff d := by
      simp [polyS]
    rw [hadd, coeff_one, coeff_X]
    by_cases h0 : (0 : Fin 1 →₀ ℕ) = d
    · subst h0
      have hne : Finsupp.single (0 : Fin 1) 1 ≠ 0 := by
        intro h
        have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp at this
      simp [hne]
    · simp only [h0, ↓reduceIte, zero_add]
      split_ifs <;> simp
  | g =>
    change polyG.coeff d = 0 ∨ polyG.coeff d = 1
    have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * X 1 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    have hadd :
        polyG.coeff d =
          (X 0 : MvPolynomial (Fin 2) ℤ).coeff d +
          (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℤ)).coeff d +
          ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2).coeff d +
          (X 1 : MvPolynomial (Fin 2) ℤ).coeff d := by
      rw [polyG, hmul]
      simp
    rw [hadd, coeff_X, coeff_X, coeff_monomial, coeff_X_pow]
    have h01 : d 0 = 1 ∧ d 1 = 0 ↔ Finsupp.single (0 : Fin 2) 1 = d := by
      constructor
      · rintro ⟨h0, h1⟩
        ext j
        fin_cases j <;> simp [h0, h1]
      · intro h
        rw [← h]
        simp
    have h10 : d 0 = 0 ∧ d 1 = 1 ↔ Finsupp.single (1 : Fin 2) 1 = d := by
      constructor
      · rintro ⟨h0, h1⟩
        ext j
        fin_cases j <;> simp [h0, h1]
      · intro h
        rw [← h]
        simp
    have h11 : d 0 = 1 ∧ d 1 = 1 ↔ Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = d := by
      constructor
      · rintro ⟨h0, h1⟩
        ext j
        fin_cases j <;> simp [h0, h1]
      · intro h
        rw [← h]
        simp
    have h20 : d 0 = 2 ∧ d 1 = 0 ↔ Finsupp.single (0 : Fin 2) 2 = d := by
      constructor
      · rintro ⟨h0, h1⟩
        ext j
        fin_cases j <;> simp [h0, h1]
      · intro h
        rw [← h]
        simp
    simp only [← h01, ← h10, ← h11, ← h20]
    split_ifs <;> omega
  | c =>
    change polyC.coeff d = 0 ∨ polyC.coeff d = 1
    have hadd :
        polyC.coeff d =
          (X 0 : MvPolynomial (Fin 6) ℤ).coeff d +
          (X 1 : MvPolynomial (Fin 6) ℤ).coeff d +
          (X 2 : MvPolynomial (Fin 6) ℤ).coeff d +
          (X 3 : MvPolynomial (Fin 6) ℤ).coeff d +
          (X 4 : MvPolynomial (Fin 6) ℤ).coeff d +
          (X 5 : MvPolynomial (Fin 6) ℤ).coeff d := by
      simp [polyC]
    rw [hadd, coeff_X, coeff_X, coeff_X, coeff_X, coeff_X, coeff_X]
    have hdisj : ∀ i j : Fin 6, i ≠ j →
        Finsupp.single i 1 = d → Finsupp.single j 1 ≠ d := by
      intro i j hij hi hj
      have heq := hi.trans hj.symm
      have := congrArg (fun g : Fin 6 →₀ ℕ ↦ g i) heq
      simp [Finsupp.single_eq_of_ne hij] at this
    by_cases h0 : Finsupp.single (0 : Fin 6) 1 = d
    · simp [h0, hdisj 0 1 (by decide) h0, hdisj 0 2 (by decide) h0,
        hdisj 0 3 (by decide) h0, hdisj 0 4 (by decide) h0, hdisj 0 5 (by decide) h0]
    · by_cases h1 : Finsupp.single (1 : Fin 6) 1 = d
      · simp [h0, h1, hdisj 1 2 (by decide) h1, hdisj 1 3 (by decide) h1,
          hdisj 1 4 (by decide) h1, hdisj 1 5 (by decide) h1]
      · by_cases h2 : Finsupp.single (2 : Fin 6) 1 = d
        · simp [h0, h1, h2, hdisj 2 3 (by decide) h2, hdisj 2 4 (by decide) h2,
            hdisj 2 5 (by decide) h2]
        · by_cases h3 : Finsupp.single (3 : Fin 6) 1 = d
          · simp [h0, h1, h2, h3, hdisj 3 4 (by decide) h3, hdisj 3 5 (by decide) h3]
          · by_cases h4 : Finsupp.single (4 : Fin 6) 1 = d
            · simp [h0, h1, h2, h3, h4, hdisj 4 5 (by decide) h4]
            · by_cases h5 : Finsupp.single (5 : Fin 6) 1 = d
              · simp [h0, h1, h2, h3, h4, h5]
              · simp [h0, h1, h2, h3, h4, h5]

/-! ### Step-by-step evaluation of the illustrative example (`main.tex`, lines 206–275) -/

/-- Interpretation of `s(x)` under `𝒜`: `[s(x)]_𝒜 = 1 + x` (`main.tex`, lines 206–209). -/
theorem illustrativeInterp_evalTerm_s {V : Type*} (x : V) :
    illustrativeInterp.evalTerm (termS (.var x)) = 1 + X x := by
  rw [termS, PolyInterpretation.evalTerm_func]
  change MvPolynomial.aeval (R := ℤ)
    (fun i : Fin 1 ↦ illustrativeInterp.evalTerm (![.var x] i)) polyS = 1 + X x
  simp [polyS]

/-- Interpretation of the left-hand side: `[g(s(x), a)]_𝒜 = 4 + 4 x + x²`
(`main.tex`, line 220). -/
theorem illustrativeInterp_evalTerm_lhs {V : Type*} (x : V) :
    illustrativeInterp.evalTerm (illustrativeLhs x) = 4 + 4 * X x + X x ^ 2 := by
  have ha : illustrativeInterp.evalTerm (termA (V := V)) = 1 := by
    rw [termA, PolyInterpretation.evalTerm_func]
    change MvPolynomial.aeval (R := ℤ)
      (fun i : Fin 0 ↦ illustrativeInterp.evalTerm (Fin.elim0 i)) polyA = 1
    simp [polyA]
  have hs := illustrativeInterp_evalTerm_s x
  rw [illustrativeLhs, termG, PolyInterpretation.evalTerm_func]
  change MvPolynomial.aeval (R := ℤ)
    (fun i : Fin 2 ↦ illustrativeInterp.evalTerm (![termS (.var x), termA] i)) polyG = _
  simp only [polyG, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hs, ha]
  ring

/-- Interpretation of the right-hand side: `[c(s(s(x)), x, x, x, x, x)]_𝒜 = 2 + 6 x`
(`main.tex`, line 220). -/
theorem illustrativeInterp_evalTerm_rhs {V : Type*} (x : V) :
    illustrativeInterp.evalTerm (illustrativeRhs x) = 2 + 6 * X x := by
  have hs := illustrativeInterp_evalTerm_s x
  have hss : illustrativeInterp.evalTerm (termS (termS (.var x))) = 2 + X x := by
    rw [termS, PolyInterpretation.evalTerm_func]
    change MvPolynomial.aeval (R := ℤ)
      (fun i : Fin 1 ↦ illustrativeInterp.evalTerm (![termS (.var x)] i)) polyS = 2 + X x
    simp only [polyS, map_add, map_one, aeval_X, Matrix.cons_val_zero, hs]
    ring
  rw [illustrativeRhs, termC, PolyInterpretation.evalTerm_func]
  change MvPolynomial.aeval (R := ℤ)
    (fun i : Fin 6 ↦ illustrativeInterp.evalTerm
      (![termS (termS (.var x)), .var x, .var x, .var x, .var x, .var x] i)) polyC = _
  simp only [polyC, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, PolyInterpretation.evalTerm_var, hss]
  ring

/-- The difference polynomial `[g(s(x), a)]_𝒜 - [c(s(s(x)), x, x, x, x, x)]_𝒜`. -/
noncomputable def illustrativeDiffPoly {V : Type*} (x : V) : MvPolynomial V ℤ :=
  illustrativeInterp.evalTerm (illustrativeLhs x) -
    illustrativeInterp.evalTerm (illustrativeRhs x)

/-- Exact formula for the difference polynomial (`\label{illustrative:ineq}`, `main.tex`, line 225):
`[g(s(x), a)]_𝒜 - [c(s(s(x)), x, …, x)]_𝒜 = 2 + (-2) x + x²`. -/
theorem illustrativeDiffPoly_eq {V : Type*} (x : V) :
    illustrativeDiffPoly x = 2 + (-2) * X x + X x ^ 2 := by
  rw [illustrativeDiffPoly, illustrativeInterp_evalTerm_lhs, illustrativeInterp_evalTerm_rhs]
  ring

/-- The difference polynomial `2 - 2 x + x²` is not even weakly absolutely positive because its
linear coefficient is `-2 < 0` (`main.tex`, lines 241–247). -/
theorem not_isAbsPosWeak_illustrativeDiffPoly {V : Type*} (x : V) :
    ¬ IsAbsPosWeak (illustrativeDiffPoly x) := by
  classical
  intro h
  have h1 := h.coeff_nonneg (Finsupp.single x 1)
  rw [illustrativeDiffPoly_eq] at h1
  have hne0 : Finsupp.single x 1 ≠ (0 : V →₀ ℕ) := by
    intro heq
    have := congrArg (fun g : V →₀ ℕ ↦ g x) heq
    simp at this
  have hne2 : Finsupp.single x 2 ≠ Finsupp.single x 1 := by
    intro heq
    have := congrArg (fun g : V →₀ ℕ ↦ g x) heq
    simp at this
  have h2 : (2 : MvPolynomial V ℤ).coeff (Finsupp.single x 1) = 0 := by
    have : (2 : MvPolynomial V ℤ) = C 2 := rfl
    rw [this, coeff_C_of_ne_zero hne0]
  have hx : ((-2) * (X x : MvPolynomial V ℤ)).coeff (Finsupp.single x 1) = -2 := by
    have : (-2 : MvPolynomial V ℤ) = C (-2) := by simp
    rw [this, coeff_C_mul, coeff_X_same, mul_one]
  have hsq : ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 1) = 0 := by
    rw [coeff_X_pow]
    simp [hne2]
  have hadd :
      (2 + (-2) * (X x : MvPolynomial V ℤ) + X x ^ 2).coeff (Finsupp.single x 1) =
        (2 : MvPolynomial V ℤ).coeff (Finsupp.single x 1) +
        ((-2) * (X x : MvPolynomial V ℤ)).coeff (Finsupp.single x 1) +
        ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 1) := by
    simp
  rw [hadd, h2, hx, hsq] at h1
  omega

/-- Conventional strict absolute positiveness fails on `illustrativeDiffPoly x`
(`main.tex`, lines 241–247). -/
theorem not_isAbsPosStrict_illustrativeDiffPoly {V : Type*} (x : V) :
    ¬ IsAbsPosStrict (illustrativeDiffPoly x) :=
  fun h ↦ not_isAbsPosWeak_illustrativeDiffPoly x h.toWeak

/-- Case `x = 0` of the threshold-`1` split (`main.tex`, lines 256–257): `p(0) = 2`. -/
theorem caseSplit_illustrativeDiffPoly_zero {V : Type*} (x : V) (b : V → CaseChoice 1)
    (hb : b x = .const ⟨0, Nat.zero_lt_one⟩) :
    caseSplitPoly 1 b (illustrativeDiffPoly x) = 2 := by
  rw [illustrativeDiffPoly_eq]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, caseSplitPoly_X, hb,
    caseChoicePoly_const, Nat.cast_zero, map_zero]
  ring

/-- Case `x ↦ x + 1` of the threshold-`1` split (`\label{illustrative:ineq_one}`,
`main.tex`, lines 259–265): `p(x + 1) = 1 + x²`. -/
theorem caseSplit_illustrativeDiffPoly_shift {V : Type*} (x : V) (b : V → CaseChoice 1)
    (hb : b x = .shift) :
    caseSplitPoly 1 b (illustrativeDiffPoly x) = 1 + X x ^ 2 := by
  rw [illustrativeDiffPoly_eq]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, caseSplitPoly_X, hb,
    caseChoicePoly_shift, Nat.cast_one, map_one]
  ring

/-- The difference polynomial `2 - 2 x + x²` satisfies strict absolute positiveness from `μ = 1`
(`main.tex`, lines 266–274). -/
theorem isAbsPosFromStrict_one_illustrativeDiffPoly {V : Type*} (x : V) :
    IsAbsPosFromStrict 1 (illustrativeDiffPoly x) := by
  rw [isAbsPosFromStrict_iff]
  intro b
  cases hb : b x with
  | const c =>
    have hc0 : c = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim c _
    subst hc0
    rw [caseSplit_illustrativeDiffPoly_zero x b hb]
    have h2 : (2 : MvPolynomial V ℤ) = C 2 := rfl
    rw [h2]
    exact isAbsPosStrict_C (by norm_num)
  | shift =>
    rw [caseSplit_illustrativeDiffPoly_shift x b hb]
    exact isAbsPosStrict_one.add_weak ((isAbsPosWeak_X x).pow 2)

/-- `illustrativeInterp` satisfies the strict term constraint `\label{illustrative:polt}`
(`main.tex`, lines 213–216). -/
theorem illustrativeInterp_orients_rule {V : Type*} (x : V) :
    illustrativeInterp.gt (illustrativeLhs x) (illustrativeRhs x) := by
  rw [PolyInterpretation.gt_iff_isPosOnNat]
  exact (isAbsPosFromStrict_one_illustrativeDiffPoly x).isPosOnNat

/-- Direct termination proof for `\label{illustrative:rule}` (`main.tex`, lines 269–270)
using `illustrativeInterp` and the threshold-`1` case-split criterion. -/
theorem illustrativeTRS_terminating {V : Type*} (x : V) :
    Relation.Terminating (Rewrites (illustrativeTRS x)) := by
  refine illustrativeInterp.terminating_of_absPosFromStrict illustrativeInterp_strictlyMonotonic
    fun r hr ↦ ?_
  rw [illustrativeTRS, Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨1, by simpa [illustrativeRule, illustrativeDiffPoly] using
    isAbsPosFromStrict_one_illustrativeDiffPoly x⟩

/-! ### Section 5 non-monotonicity observation (`main.tex`, lines 441–444) -/

/-- Values `p(0) = 2`, `p(1) = 1`, `p(2) = 2` of the difference polynomial from Section 2
(`main.tex`, Section 5, line 444). -/
theorem illustrativeDiffPoly_eval_012 :
    evalNat (illustrativeDiffPoly ()) (fun _ ↦ 0) = 2 ∧
      evalNat (illustrativeDiffPoly ()) (fun _ ↦ 1) = 1 ∧
      evalNat (illustrativeDiffPoly ()) (fun _ ↦ 2) = 2 := by
  have hev : ∀ n : ℕ,
      evalNat (illustrativeDiffPoly ()) (fun _ ↦ n) = 2 + (-2) * (n : ℤ) + (n : ℤ) ^ 2 := by
    intro n
    have h2 : (2 : MvPolynomial Unit ℤ) = C 2 := rfl
    rw [illustrativeDiffPoly_eq, evalNat_add, evalNat_add, evalNat_mul, evalNat_neg,
      evalNat_pow, evalNat_X, h2, evalNat_C]
  refine ⟨by rw [hev 0]; norm_num, by rw [hev 1]; norm_num, by rw [hev 2]; norm_num⟩

/-- The polynomial `p(x) = 2 - 2 x + x²` is neither monotone nor antitone on `ℕ`
(`main.tex`, Section 5, lines 441–444). -/
theorem illustrativeDiffPoly_not_monotone :
    ¬ Monotone (fun n : ℕ ↦ evalNat (illustrativeDiffPoly ()) (fun _ ↦ n)) ∧
      ¬ Antitone (fun n : ℕ ↦ evalNat (illustrativeDiffPoly ()) (fun _ ↦ n)) := by
  obtain ⟨h0, h1, h2⟩ := illustrativeDiffPoly_eval_012
  constructor
  · intro hm
    have h01 : evalNat (illustrativeDiffPoly ()) (fun _ ↦ 0) ≤
        evalNat (illustrativeDiffPoly ()) (fun _ ↦ 1) := hm (Nat.zero_le 1)
    omega
  · intro ha
    have h12 : evalNat (illustrativeDiffPoly ()) (fun _ ↦ 2) ≤
        evalNat (illustrativeDiffPoly ()) (fun _ ↦ 1) := ha (Nat.le_succ 1)
    omega

/-! ### Impossibility for degree-`≤ 2`, `{0, 1}`-coefficient interpretations (`main.tex`, L276–284)
-/

/-- Helper: additive splitting of `.coeff d`. -/
private lemma coeff_add_apply {V : Type*} (p q : MvPolynomial V ℤ) (d : V →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  simp

/-- Helper: coefficient of `X x ^ n` at `Finsupp.single x m`. -/
private lemma coeff_single_X_pow_self {V : Type*} (x : V) (m n : ℕ) :
    ((X x : MvPolynomial V ℤ) ^ n).coeff (Finsupp.single x m) = if n = m then 1 else 0 := by
  classical
  rw [coeff_X_pow]
  have hiff : Finsupp.single x n = Finsupp.single x m ↔ n = m := by
    constructor
    · intro h
      have := congrArg (fun g : V →₀ ℕ ↦ g x) h
      simpa using this
    · rintro rfl
      rfl
  simp [hiff]

/-- Helper: coefficient of `C r * X x ^ n` at `Finsupp.single x m`. -/
private lemma coeff_C_mul_X_pow_self {V : Type*} (x : V) (m n : ℕ) (r : ℤ) :
    (C r * (X x : MvPolynomial V ℤ) ^ n).coeff (Finsupp.single x m) =
      if n = m then r else 0 := by
  rw [coeff_C_mul, coeff_single_X_pow_self]
  split_ifs <;> ring

/-- Normal form of a unary polynomial of total degree `≤ 2`. -/
private lemma eq_quadratic_fin_one (p : MvPolynomial (Fin 1) ℤ) (hp : p.totalDegree ≤ 2) :
    p = C (p.coeff 0) +
      C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 0 2)) * X 0 ^ 2 := by
  ext d
  have h0 : (Finsupp.single (0 : Fin 1) 1) 0 = 1 := by simp
  have h2 : (Finsupp.single (0 : Fin 1) 2) 0 = 2 := by simp
  rw [coeff_add_apply, coeff_add_apply, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
  have hd_eq : ∀ n : ℕ, d = Finsupp.single (0 : Fin 1) n ↔ d 0 = n := by
    intro n
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      refine Finsupp.ext fun j ↦ ?_
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [h]
  by_cases hm0 : d 0 = 0
  · have hdz : d = 0 := by
      refine Finsupp.ext fun j ↦ ?_
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [hm0]
    subst hdz
    have hne1 : Finsupp.single (0 : Fin 1) 1 ≠ 0 := by
      intro h
      have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
      simp at this
    have hne2 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
      intro h
      have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
      simp at this
    simp [hne1, hne2]
  · by_cases hm1 : d 0 = 1
    · have hd1 : d = Finsupp.single 0 1 := (hd_eq 1).mpr hm1
      subst hd1
      have hne0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h
        have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp at this
      have hne2 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 := by
        intro h
        have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp at this
      simp [hne0, hne2]
    · by_cases hm2 : d 0 = 2
      · have hd2 : d = Finsupp.single 0 2 := (hd_eq 2).mpr hm2
        subst hd2
        have hne0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
          intro h
          have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
          simp at this
        have hne1 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := by
          intro h
          have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
          simp at this
        simp [hne0, hne1]
      · have hgt : 2 < d 0 := by omega
        have hnotin : d ∉ p.support := by
          intro hmem
          have hle := (le_totalDegree hmem).trans hp
          have hge : d 0 ≤ d.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by omega))
          omega
        have hzero : p.coeff d = 0 := notMem_support_iff.mp hnotin
        have hne0 : (0 : Fin 1 →₀ ℕ) ≠ d := by
          intro h
          rw [← h] at hm0
          exact hm0 rfl
        have hne1 : Finsupp.single (0 : Fin 1) 1 ≠ d := by
          intro h
          rw [← h] at hm1
          exact hm1 h0
        have hne2 : Finsupp.single (0 : Fin 1) 2 ≠ d := by
          intro h
          rw [← h] at hm2
          exact hm2 h2
        simp [hzero, hne0, hne1, hne2]

/-- Normal form of a binary polynomial of total degree `≤ 2`. -/
private lemma eq_quadratic_fin_two (p : MvPolynomial (Fin 2) ℤ) (hp : p.totalDegree ≤ 2) :
    p = C (p.coeff 0) +
      C (p.coeff (Finsupp.single 0 1)) * X 0 +
      C (p.coeff (Finsupp.single 1 1)) * X 1 +
      C (p.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
      C (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * (X 0 * X 1) +
      C (p.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
  ext d
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [hmul, coeff_add_apply, coeff_add_apply, coeff_add_apply, coeff_add_apply, coeff_add_apply]
  simp only [coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, coeff_monomial, mul_ite, mul_one, mul_zero]
  have hchar : ∀ (a b : ℕ) (e : Fin 2 →₀ ℕ), e 0 = a → e 1 = b →
      (e = d ↔ d 0 = a ∧ d 1 = b) := by
    intro a b e ha hb
    constructor
    · rintro rfl
      exact ⟨ha, hb⟩
    · rintro ⟨h0, h1⟩
      ext j
      fin_cases j <;> simp [ha, hb, h0, h1]
  have hc00 : (0 : Fin 2 →₀ ℕ) = d ↔ d 0 = 0 ∧ d 1 = 0 := hchar 0 0 0 rfl rfl
  have hc10 : Finsupp.single (0 : Fin 2) 1 = d ↔ d 0 = 1 ∧ d 1 = 0 :=
    hchar 1 0 _ (by simp) (by simp)
  have hc01 : Finsupp.single (1 : Fin 2) 1 = d ↔ d 0 = 0 ∧ d 1 = 1 :=
    hchar 0 1 _ (by simp) (by simp)
  have hc20 : Finsupp.single (0 : Fin 2) 2 = d ↔ d 0 = 2 ∧ d 1 = 0 :=
    hchar 2 0 _ (by simp) (by simp)
  have hc11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = d ↔ d 0 = 1 ∧ d 1 = 1 :=
    hchar 1 1 _ (by simp) (by simp)
  have hc02 : Finsupp.single (1 : Fin 2) 2 = d ↔ d 0 = 0 ∧ d 1 = 2 :=
    hchar 0 2 _ (by simp) (by simp)
  by_cases hsum : d 0 + d 1 ≤ 2
  · have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) ∨
        (d 0 = 2 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 1) ∨ (d 0 = 0 ∧ d 1 = 2) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hdeq : d = 0 := (hc00.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
    · have hdeq : d = Finsupp.single 0 1 := (hc10.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
    · have hdeq : d = Finsupp.single 1 1 := (hc01.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
    · have hdeq : d = Finsupp.single 0 2 := (hc20.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
    · have hdeq : d = Finsupp.single 0 1 + Finsupp.single 1 1 := (hc11.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
    · have hdeq : d = Finsupp.single 1 2 := (hc02.mpr ⟨h0, h1⟩).symm
      simp only [hc00, hc10, hc01, hc20, hc11, hc02, h0, h1]
      rw [hdeq]
      simp
  · have hnotin : d ∉ p.support := by
      intro hmem
      have hle := (le_totalDegree hmem).trans hp
      have hsum_eq : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      omega
    have hzero : p.coeff d = 0 := notMem_support_iff.mp hnotin
    rw [hzero]
    simp only [hc00, hc10, hc01, hc20, hc11, hc02]
    split_ifs <;> omega

/-- Strict monotonicity on `ℕᵏ` of a degree-`≤ 2` polynomial forces the sum of the linear and
pure-quadratic coefficients in every coordinate `i` to be at least `1`. -/
private lemma strictMono_coord_sum_ge_one {k : ℕ} (p : MvPolynomial (Fin k) ℤ)
    (hp : p.totalDegree ≤ 2)
    (hmono : ∀ (i : Fin k) (x y : Fin k → ℕ),
      y i < x i → (∀ j, j ≠ i → x j = y j) → evalNat p y < evalNat p x)
    (i : Fin k) :
    1 ≤ p.coeff (Finsupp.single i 1) + p.coeff (Finsupp.single i 2) := by
  let x : Fin k → ℕ := Function.update (fun _ ↦ 0) i 1
  have hlt : evalNat p (fun _ ↦ 0) < evalNat p x := by
    refine hmono i x (fun _ ↦ 0) ?_ ?_
    · simp [x]
    · intro j hj
      simp [x, Function.update_of_ne hj]
  have hev0 : evalNat p (fun _ ↦ 0) = p.coeff 0 := evalNat_zero_arg p
  have hevx : evalNat p x =
      p.coeff 0 + p.coeff (Finsupp.single i 1) + p.coeff (Finsupp.single i 2) := by
    rw [evalNat_eq_sum]
    have hterm :
        ∀ d ∈ p.support,
          p.coeff d * (∏ j ∈ d.support, (x j : ℤ) ^ d j) =
            if d = 0 then p.coeff 0
            else if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1)
            else if d = Finsupp.single i 2 then p.coeff (Finsupp.single i 2)
            else 0 := by
      intro d hd
      by_cases hother : ∀ j : Fin k, j ≠ i → d j = 0
      · have hle : d i ≤ 2 := by
          have htot := (le_totalDegree hd).trans hp
          have hsum_eq : d.sum (fun _ e ↦ e) = d i := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            rw [Finset.sum_eq_single i]
            · intro j _ hj
              exact hother j hj
            · intro hi
              exact absurd (Finset.mem_univ i) hi
          omega
        have hdeq : d = Finsupp.single i (d i) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp
          · simp [Finsupp.single_eq_of_ne hji, hother j hji]
        have hprod1 : (∏ j ∈ d.support, (x j : ℤ) ^ d j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hji : j = i := by
            by_contra hne
            exact Finsupp.mem_support_iff.mp hj (hother j hne)
          subst hji
          simp [x]
        rw [hprod1, mul_one]
        interval_cases hdi : d i
        · have hd0 : d = 0 := by
            rw [hdeq]
            simp
          simp [hd0]
        · have hne0 : Finsupp.single i 1 ≠ (0 : Fin k →₀ ℕ) := by
            intro h
            have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
            simp at this
          simp [hdeq, hne0]
        · have hne0 : Finsupp.single i 2 ≠ (0 : Fin k →₀ ℕ) := by
            intro h
            have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
            simp at this
          have hne1 : Finsupp.single i 2 ≠ Finsupp.single i 1 := by
            intro h
            have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
            simp at this
          simp [hdeq, hne0, hne1]
      · push Not at hother
        obtain ⟨j, hji, hdj⟩ := hother
        have hprod0 : (∏ l ∈ d.support, (x l : ℤ) ^ d l) = 0 := by
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj) ?_
          simp [x, Function.update_of_ne hji, hdj]
        have hne0 : d ≠ 0 := by
          intro h
          subst h
          exact hdj rfl
        have hne1 : d ≠ Finsupp.single i 1 := by
          intro h
          subst h
          exact hdj (Finsupp.single_eq_of_ne hji)
        have hne2 : d ≠ Finsupp.single i 2 := by
          intro h
          subst h
          exact hdj (Finsupp.single_eq_of_ne hji)
        simp [hprod0, hne0, hne1, hne2]
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        (∑ d ∈ p.support,
            if d = 0 then p.coeff 0
            else if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1)
            else if d = Finsupp.single i 2 then p.coeff (Finsupp.single i 2)
            else 0) =
          (∑ d ∈ p.support, if d = 0 then p.coeff 0 else 0) +
          (∑ d ∈ p.support,
            if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) else 0) +
          (∑ d ∈ p.support,
            if d = Finsupp.single i 2 then p.coeff (Finsupp.single i 2) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases h0 : d = 0
      · subst h0
        have hne1 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single i 1 := by
          intro h
          have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
          simp at this
        have hne2 : (0 : Fin k →₀ ℕ) ≠ Finsupp.single i 2 := by
          intro h
          have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
          simp at this
        simp [hne1, hne2]
      · by_cases h1 : d = Finsupp.single i 1
        · subst h1
          have hne2 : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
            intro h
            have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) h
            simp at this
          simp [h0, hne2]
        · simp [h0, h1]
    rw [hsplit]
    have hsum_single : ∀ e : Fin k →₀ ℕ,
        (∑ d ∈ p.support, if d = e then p.coeff e else 0) = p.coeff e := by
      intro e
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (notMem_support_iff.mp hmem).symm
    rw [hsum_single 0, hsum_single (Finsupp.single i 1), hsum_single (Finsupp.single i 2)]
  omega

/-- Lower bound on any monomial coefficient of `aeval f c` from its linear and pure-quadratic
monomials when `c` and all `f i` are weakly absolutely positive. -/
private lemma coeff_aeval_ge_linear_sq {V : Type*} {k : ℕ}
    (c : MvPolynomial (Fin k) ℤ) (hc : IsAbsPosWeak c)
    (f : Fin k → MvPolynomial V ℤ) (hf : ∀ i, IsAbsPosWeak (f i))
    (e : V →₀ ℕ) :
    ∑ i : Fin k, (c.coeff (Finsupp.single i 1) * (f i).coeff e +
      c.coeff (Finsupp.single i 2) * (f i ^ 2).coeff e) ≤
      (MvPolynomial.aeval f c).coeff e := by
  let S₁ : Finset (Fin k →₀ ℕ) := Finset.univ.image (fun i : Fin k ↦ Finsupp.single i 1)
  let S₂ : Finset (Fin k →₀ ℕ) := Finset.univ.image (fun i : Fin k ↦ Finsupp.single i 2)
  let S : Finset (Fin k →₀ ℕ) := S₁ ∪ S₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases Finset.mem_image.mp hd1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hd2 with ⟨j, _, hji⟩
    have hsum := congrArg (fun g : Fin k →₀ ℕ ↦ g.sum fun _ m ↦ m) hji
    simp at hsum
  have hinj1 : Function.Injective (fun i : Fin k ↦ Finsupp.single i 1) := by
    intro i j hij
    by_contra hne
    have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) hij
    simp [Finsupp.single_eq_of_ne hne] at this
  have hinj2 : Function.Injective (fun i : Fin k ↦ Finsupp.single i 2) := by
    intro i j hij
    by_contra hne
    have := congrArg (fun g : Fin k →₀ ℕ ↦ g i) hij
    simp [Finsupp.single_eq_of_ne hne] at this
  have hterm_nonneg : ∀ d : Fin k →₀ ℕ,
      0 ≤ (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e := by
    intro d
    refine ((isAbsPosWeak_C (hc.coeff_nonneg d)).mul ?_).coeff_nonneg e
    exact isAbsPosWeak_prod d.support fun i _ ↦ (hf i).pow (d i)
  have hexpand : c = ∑ d ∈ c.support ∪ S, monomial d (c.coeff d) := by
    refine c.as_sum.trans (Finset.sum_subset Finset.subset_union_left ?_)
    intro d _ hnot
    rw [notMem_support_iff.mp hnot, map_zero]
  have hcoeff_aeval :
      (MvPolynomial.aeval f c).coeff e =
        ∑ d ∈ c.support ∪ S, (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e := by
    conv_lhs => rw [hexpand]
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
  rw [hcoeff_aeval]
  exact calc
    ∑ i : Fin k, (c.coeff (Finsupp.single i 1) * (f i).coeff e +
        c.coeff (Finsupp.single i 2) * (f i ^ 2).coeff e)
        = (∑ i : Fin k, c.coeff (Finsupp.single i 1) * (f i).coeff e) +
          (∑ i : Fin k, c.coeff (Finsupp.single i 2) * (f i ^ 2).coeff e) :=
          Finset.sum_add_distrib
    _ = (∑ d ∈ S₁, (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e) +
        (∑ d ∈ S₂, (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e) := by
          congr 1
          · rw [Finset.sum_image (fun i _ j _ h ↦ hinj1 h)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hp1 : ((Finsupp.single i 1).prod fun j m ↦ f j ^ m) = f i := by
              simp [Finsupp.prod_single_index]
            rw [hp1, coeff_C_mul]
          · rw [Finset.sum_image (fun i _ j _ h ↦ hinj2 h)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hp2 : ((Finsupp.single i 2).prod fun j m ↦ f j ^ m) = f i ^ 2 := by
              simp [Finsupp.prod_single_index]
            rw [hp2, coeff_C_mul]
    _ = ∑ d ∈ S, (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e := by
          rw [Finset.sum_union hdisj]
    _ ≤ ∑ d ∈ c.support ∪ S, (C (c.coeff d) * d.prod fun i m ↦ f i ^ m).coeff e :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            fun d _ _ ↦ hterm_nonneg d

/-- Helper: degree-8 coefficient of a quadratic composition of a quadratic vanishes. -/
private lemma coeff_eight_quad_comp {V : Type*} (x : V) (a₀ a₁ a₂ b₀ b₁ b₂ b₃ b₄ b₅ : ℤ) :
    (C b₀ + C b₁ * (C a₀ + C a₁ * (X x : MvPolynomial V ℤ) + C a₂ * X x ^ 2) +
        C b₂ * C b₃ +
        C b₄ * (C a₀ + C a₁ * X x + C a₂ * X x ^ 2) ^ 2 +
        C b₅ * ((C a₀ + C a₁ * X x + C a₂ * X x ^ 2) * C b₃)).coeff (Finsupp.single x 8) = 0 := by
  have hexp :
      C b₀ + C b₁ * (C a₀ + C a₁ * (X x : MvPolynomial V ℤ) + C a₂ * X x ^ 2) +
        C b₂ * C b₃ +
        C b₄ * (C a₀ + C a₁ * X x + C a₂ * X x ^ 2) ^ 2 +
        C b₅ * ((C a₀ + C a₁ * X x + C a₂ * X x ^ 2) * C b₃) =
      C (b₀ + b₁ * a₀ + b₂ * b₃ + b₄ * a₀ ^ 2 + b₅ * a₀ * b₃) +
      C (b₁ * a₁ + 2 * b₄ * a₀ * a₁ + b₅ * a₁ * b₃) * X x ^ 1 +
      C (b₁ * a₂ + b₄ * (2 * a₀ * a₂ + a₁ ^ 2) + b₅ * a₂ * b₃) * X x ^ 2 +
      C (2 * b₄ * a₁ * a₂) * X x ^ 3 +
      C (b₄ * a₂ ^ 2) * X x ^ 4 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp]
  have hne0 : Finsupp.single x 8 ≠ (0 : V →₀ ℕ) := by
    intro h
    have := congrArg (fun g : V →₀ ℕ ↦ g x) h
    simp at this
  simp only [coeff_add_apply, coeff_C_of_ne_zero hne0, coeff_C_mul_X_pow_self]
  norm_num

/-- Exhaustive-search impossibility theorem (`main.tex`, Section 2, lines 276–284):
there is no strictly monotonic polynomial interpretation `A` over `ℕ` for `illustrativeLang`
whose symbol polynomials all have total degree `≤ 2` and coefficients in `{0, 1}` for which
weak (hence also strict) absolute positiveness directly certifies the difference polynomial
`[g(s(x), a)]_A - [c(s(s(x)), x, x, x, x, x)]_A`. -/
theorem no_deg_le_two_zero_one_absPos_interp {V : Type*} (x : V)
    (A : PolyInterpretation illustrativeLang)
    (hmono : A.IsStrictlyMonotonic)
    (hdeg : ∀ {k : ℕ} (f : illustrativeLang.Functions k), (A.interp f).totalDegree ≤ 2)
    (hcoeff : ∀ {k : ℕ} (f : illustrativeLang.Functions k) (d : Fin k →₀ ℕ),
      (A.interp f).coeff d = 0 ∨ (A.interp f).coeff d = 1) :
    ¬ IsAbsPosWeak (A.evalTerm (illustrativeLhs x) - A.evalTerm (illustrativeRhs x)) := by
  classical
  intro habs
  -- Extract coefficients of `a`, `s`, `g`, `c` and their `{0, 1}` bounds.
  have hnn : ∀ {k : ℕ} (f : illustrativeLang.Functions k), IsAbsPosWeak (A.interp f) := by
    intro k f
    rw [isAbsPosWeak_iff]
    intro d
    rcases hcoeff f d with h0 | h1 <;> omega
  set a₀ : ℤ := (A.interp symA).coeff 0
  set s₀ : ℤ := (A.interp symS).coeff 0
  set s₁ : ℤ := (A.interp symS).coeff (Finsupp.single 0 1)
  set s₂ : ℤ := (A.interp symS).coeff (Finsupp.single 0 2)
  set g₀₀ : ℤ := (A.interp symG).coeff 0
  set g₁₀ : ℤ := (A.interp symG).coeff (Finsupp.single 0 1)
  set g₀₁ : ℤ := (A.interp symG).coeff (Finsupp.single 1 1)
  set g₂₀ : ℤ := (A.interp symG).coeff (Finsupp.single 0 2)
  set g₁₁ : ℤ := (A.interp symG).coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set g₀₂ : ℤ := (A.interp symG).coeff (Finsupp.single 1 2)
  have ha₀_zo : a₀ = 0 ∨ a₀ = 1 := hcoeff symA 0
  have hs₀_zo : s₀ = 0 ∨ s₀ = 1 := hcoeff symS 0
  have hs₁_zo : s₁ = 0 ∨ s₁ = 1 := hcoeff symS (Finsupp.single 0 1)
  have hs₂_zo : s₂ = 0 ∨ s₂ = 1 := hcoeff symS (Finsupp.single 0 2)
  have hg₁₀_zo : g₁₀ = 0 ∨ g₁₀ = 1 := hcoeff symG (Finsupp.single 0 1)
  have hg₂₀_zo : g₂₀ = 0 ∨ g₂₀ = 1 := hcoeff symG (Finsupp.single 0 2)
  have hg₁₁_zo : g₁₁ = 0 ∨ g₁₁ = 1 :=
    hcoeff symG (Finsupp.single 0 1 + Finsupp.single 1 1)
  -- Strict monotonicity of `s` and `c` gives `s₁ + s₂ ≥ 1` and `c_lin i + c_sq i ≥ 1`.
  have hs_mono : 1 ≤ s₁ + s₂ :=
    strictMono_coord_sum_ge_one (A.interp symS) (hdeg symS)
      (fun i u v h heq ↦ hmono.apply symS i u v h heq) 0
  have hc_mono : ∀ i : Fin 6,
      1 ≤ (A.interp symC).coeff (Finsupp.single i 1) +
        (A.interp symC).coeff (Finsupp.single i 2) :=
    strictMono_coord_sum_ge_one (A.interp symC) (hdeg symC)
      (fun i u v h heq ↦ hmono.apply symC i u v h heq)
  -- Explicit normal forms of `[a]_A`, `[s(x)]_A`, `[s(s(x))]_A`, and `[g(s(x), a)]_A`.
  have ha_eq : A.evalTerm (termA (V := V)) = C a₀ := by
    rw [termA, PolyInterpretation.evalTerm_func, eq_C_of_isEmpty (A.interp symA)]
    simp [a₀]
  have hsx_eq : A.evalTerm (termS (.var x)) = C s₀ + C s₁ * X x + C s₂ * X x ^ 2 := by
    rw [termS, PolyInterpretation.evalTerm_func,
      eq_quadratic_fin_one (A.interp symS) (hdeg symS)]
    simp [s₀, s₁, s₂]
  have hssx_eq : A.evalTerm (termS (termS (.var x))) =
      C s₀ + C s₁ * (C s₀ + C s₁ * X x + C s₂ * X x ^ 2) +
        C s₂ * (C s₀ + C s₁ * X x + C s₂ * X x ^ 2) ^ 2 := by
    rw [termS, PolyInterpretation.evalTerm_func,
      eq_quadratic_fin_one (A.interp symS) (hdeg symS)]
    simp [hsx_eq, s₀, s₁, s₂]
  have hlhs_eq : A.evalTerm (illustrativeLhs x) =
      C g₀₀ + C g₁₀ * (C s₀ + C s₁ * X x + C s₂ * X x ^ 2) + C g₀₁ * C a₀ +
        C g₂₀ * (C s₀ + C s₁ * X x + C s₂ * X x ^ 2) ^ 2 +
        C g₁₁ * ((C s₀ + C s₁ * X x + C s₂ * X x ^ 2) * C a₀) +
        C g₀₂ * C a₀ ^ 2 := by
    rw [illustrativeLhs, termG, PolyInterpretation.evalTerm_func,
      eq_quadratic_fin_two (A.interp symG) (hdeg symG)]
    simp only [map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsx_eq, ha_eq]
    rfl
  -- Prepare the lower bound on coefficients of `[rhs]_A`.
  let f : Fin 6 → MvPolynomial V ℤ :=
    ![A.evalTerm (termS (termS (.var x))), X x, X x, X x, X x, X x]
  have hrhs_eq : A.evalTerm (illustrativeRhs x) = MvPolynomial.aeval f (A.interp symC) := by
    rw [illustrativeRhs, termC, PolyInterpretation.evalTerm_func]
    have hfun : (fun i : Fin 6 ↦ A.evalTerm
        (![termS (termS (.var x)), .var x, .var x, .var x, .var x, .var x] i)) = f := by
      funext i
      fin_cases i <;> simp [f]
    rw [hfun]
  have hssx_weak : IsAbsPosWeak (A.evalTerm (termS (termS (.var x)))) := by
    rw [hssx_eq]
    have hsx_w : IsAbsPosWeak (C s₀ + C s₁ * (X x : MvPolynomial V ℤ) + C s₂ * X x ^ 2) :=
      ((isAbsPosWeak_C (by omega)).add ((isAbsPosWeak_C (by omega)).mul (isAbsPosWeak_X x))).add
        ((isAbsPosWeak_C (by omega)).mul ((isAbsPosWeak_X x).pow 2))
    exact ((isAbsPosWeak_C (by omega)).add ((isAbsPosWeak_C (by omega)).mul hsx_w)).add
      ((isAbsPosWeak_C (by omega)).mul (hsx_w.pow 2))
  have hf_weak : ∀ i : Fin 6, IsAbsPosWeak (f i) := by
    intro i
    fin_cases i
    · exact hssx_weak
    all_goals exact isAbsPosWeak_X x
  have hrhs_ge : ∀ e : V →₀ ℕ,
      ∑ i : Fin 6,
        ((A.interp symC).coeff (Finsupp.single i 1) * (f i).coeff e +
          (A.interp symC).coeff (Finsupp.single i 2) * (f i ^ 2).coeff e) ≤
        (A.evalTerm (illustrativeRhs x)).coeff e := by
    intro e
    rw [hrhs_eq]
    exact coeff_aeval_ge_linear_sq (A.interp symC) (hnn symC) f hf_weak e
  have hcoeff_le : ∀ e : V →₀ ℕ,
      (A.evalTerm (illustrativeRhs x)).coeff e ≤ (A.evalTerm (illustrativeLhs x)).coeff e := by
    intro e
    have h := habs.coeff_nonneg e
    have hsub :
        (A.evalTerm (illustrativeLhs x) - A.evalTerm (illustrativeRhs x)).coeff e =
          (A.evalTerm (illustrativeLhs x)).coeff e - (A.evalTerm (illustrativeRhs x)).coeff e := by
      simp
    omega
  have hne0 : ∀ m : ℕ, m ≠ 0 → Finsupp.single x m ≠ (0 : V →₀ ℕ) := by
    intro m hm h
    have := congrArg (fun g : V →₀ ℕ ↦ g x) h
    simp [hm] at this
  have hsum6 : ∀ g : Fin 6 → ℤ,
      ∑ i : Fin 6, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
    intro g
    rw [Fin.sum_univ_six]
  -- Split on `s₂ = 0` vs `s₂ = 1`.
  rcases hs₂_zo with hs2_0 | hs2_1
  · -- Case 2: `s₂ = 0`, hence `s₁ = 1`.
    have hs1_1 : s₁ = 1 := by omega
    have hlhs_simp : A.evalTerm (illustrativeLhs x) =
        C (g₀₀ + g₁₀ * s₀ + g₀₁ * a₀ + g₂₀ * s₀ ^ 2 + g₁₁ * s₀ * a₀ + g₀₂ * a₀ ^ 2) +
        C (g₁₀ + 2 * g₂₀ * s₀ + g₁₁ * a₀) * X x ^ 1 +
        C g₂₀ * X x ^ 2 := by
      rw [hlhs_eq, hs2_0, hs1_1]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_one]
      ring
    have hssx_simp : A.evalTerm (termS (termS (.var x))) = C (2 * s₀) + C 1 * X x ^ 1 := by
      rw [hssx_eq, hs2_0, hs1_1]
      simp only [map_mul, map_ofNat, map_zero, map_one]
      ring
    have hssx_sq : A.evalTerm (termS (termS (.var x))) ^ 2 =
        C (4 * s₀ ^ 2) + C (4 * s₀) * X x ^ 1 + C 1 * X x ^ 2 := by
      rw [hssx_simp]
      simp only [map_mul, map_pow, map_ofNat, map_one]
      ring
    have hlhs_c1 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 1) =
        g₁₀ + 2 * g₂₀ * s₀ + g₁₁ * a₀ := by
      rw [hlhs_simp]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 1 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hlhs_c2 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 2) = g₂₀ := by
      rw [hlhs_simp]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 2 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hge1 := (hrhs_ge (Finsupp.single x 1)).trans (hcoeff_le (Finsupp.single x 1))
    have hge2 := (hrhs_ge (Finsupp.single x 2)).trans (hcoeff_le (Finsupp.single x 2))
    have hf0_c1 : (f 0).coeff (Finsupp.single x 1) = 1 := by
      change (A.evalTerm (termS (termS (.var x)))).coeff (Finsupp.single x 1) = 1
      rw [hssx_simp]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 1 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hf0_c2 : (f 0).coeff (Finsupp.single x 2) = 0 := by
      change (A.evalTerm (termS (termS (.var x)))).coeff (Finsupp.single x 2) = 0
      rw [hssx_simp]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 2 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hf0sq_c1 : (f 0 ^ 2).coeff (Finsupp.single x 1) = 4 * s₀ := by
      change (A.evalTerm (termS (termS (.var x))) ^ 2).coeff (Finsupp.single x 1) = 4 * s₀
      rw [hssx_sq]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 1 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hf0sq_c2 : (f 0 ^ 2).coeff (Finsupp.single x 2) = 1 := by
      change (A.evalTerm (termS (termS (.var x))) ^ 2).coeff (Finsupp.single x 2) = 1
      rw [hssx_sq]
      simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 2 (by decide)), coeff_C_mul_X_pow_self]
      norm_num
    have hx_c1 : (X x : MvPolynomial V ℤ).coeff (Finsupp.single x 1) = 1 := coeff_X_same x
    have hx_c2 : (X x : MvPolynomial V ℤ).coeff (Finsupp.single x 2) = 0 := by
      have h1 := coeff_single_X_pow_self x 2 1
      simp only [pow_one, OfNat.one_ne_ofNat, ↓reduceIte] at h1
      exact h1
    have hxsq_c1 : ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 1) = 0 := by
      rw [coeff_single_X_pow_self]
      norm_num
    have hxsq_c2 : ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 2) = 1 := by
      rw [coeff_single_X_pow_self]
      norm_num
    rw [hsum6, hlhs_c1] at hge1
    rw [hsum6, hlhs_c2] at hge2
    have hf1 : f 1 = X x := rfl
    have hf2 : f 2 = X x := rfl
    have hf3 : f 3 = X x := rfl
    have hf4 : f 4 = X x := rfl
    have hf5 : f 5 = X x := rfl
    rw [hf1, hf2, hf3, hf4, hf5, hf0_c1, hf0sq_c1, hx_c1, hxsq_c1] at hge1
    rw [hf1, hf2, hf3, hf4, hf5, hf0_c2, hf0sq_c2, hx_c2, hxsq_c2] at hge2
    have hm0 := hc_mono 0
    have hm1 := hc_mono 1
    have hm2 := hc_mono 2
    have hm3 := hc_mono 3
    have hm4 := hc_mono 4
    have hm5 := hc_mono 5
    have hcsq0_nn : 0 ≤ (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) :=
      (hnn symC).coeff_nonneg (Finsupp.single 0 2)
    have hprod_s0 : 0 ≤ 4 * s₀ * (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) :=
      mul_nonneg (by rcases hs₀_zo with h | h <;> omega) hcsq0_nn
    have hg10_le : g₁₀ ≤ 1 := by rcases hg₁₀_zo with h | h <;> omega
    have hg20_le : g₂₀ ≤ 1 := by rcases hg₂₀_zo with h | h <;> omega
    have h2g20s0 : 2 * g₂₀ * s₀ ≤ 2 := by
      rcases hg₂₀_zo with h | h <;> rcases hs₀_zo with h' | h' <;> simp [h, h']
    have hg11a0 : g₁₁ * a₀ ≤ 1 := by
      rcases hg₁₁_zo with h | h <;> rcases ha₀_zo with h' | h' <;> simp [h, h']
    linarith
  · -- Case 1: `s₂ = 1`.
    have hssx_simp : A.evalTerm (termS (termS (.var x))) =
        C (s₀ + s₁ * s₀ + s₀ ^ 2) +
        C (s₁ ^ 2 + 2 * s₀ * s₁) * X x ^ 1 +
        C (s₁ + 2 * s₀ + s₁ ^ 2) * X x ^ 2 +
        C (2 * s₁) * X x ^ 3 +
        C 1 * X x ^ 4 := by
      rw [hssx_eq, hs2_1]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
      ring
    rcases hcoeff symC (Finsupp.single 0 2) with hcsq0_0 | hcsq0_1
    · -- Subcase 1b: `c_sq 0 = 0`, so `c_lin 0 = 1`.
      have hclin0_1 : (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) = 1 := by
        have hm0 := hc_mono 0
        rcases hcoeff symC (Finsupp.single 0 1) with h0 | h1 <;> omega
      have hlhs_simp : A.evalTerm (illustrativeLhs x) =
          C (g₀₀ + g₁₀ * s₀ + g₀₁ * a₀ + g₂₀ * s₀ ^ 2 + g₁₁ * s₀ * a₀ + g₀₂ * a₀ ^ 2) +
          C (g₁₀ * s₁ + 2 * g₂₀ * s₀ * s₁ + g₁₁ * s₁ * a₀) * X x ^ 1 +
          C (g₁₀ + g₂₀ * (2 * s₀ + s₁ ^ 2) + g₁₁ * a₀) * X x ^ 2 +
          C (2 * g₂₀ * s₁) * X x ^ 3 +
          C g₂₀ * X x ^ 4 := by
        rw [hlhs_eq, hs2_1]
        simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
        ring
      rcases hg₂₀_zo with hg20_0 | hg20_1
      · -- Subcase 1b-i: `g₂₀ = 0` contradicts degree-4 coefficient.
        have hlhs_c4 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 4) = 0 := by
          rw [hlhs_simp, hg20_0]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 4 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hf0_c4 : (f 0).coeff (Finsupp.single x 4) = 1 := by
          change (A.evalTerm (termS (termS (.var x)))).coeff (Finsupp.single x 4) = 1
          rw [hssx_simp]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 4 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hge4 := (hrhs_ge (Finsupp.single x 4)).trans (hcoeff_le (Finsupp.single x 4))
        have hterm0 : 1 ≤
            (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) *
              (f 0).coeff (Finsupp.single x 4) +
            (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) *
              (f 0 ^ 2).coeff (Finsupp.single x 4) := by
          rw [hclin0_1, hcsq0_0, hf0_c4]
          norm_num
        have hsum_ge :
            (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) *
              (f 0).coeff (Finsupp.single x 4) +
            (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) *
              (f 0 ^ 2).coeff (Finsupp.single x 4) ≤
            ∑ i : Fin 6,
              ((A.interp symC).coeff (Finsupp.single i 1) * (f i).coeff (Finsupp.single x 4) +
                (A.interp symC).coeff (Finsupp.single i 2) *
                  (f i ^ 2).coeff (Finsupp.single x 4)) := by
          refine Finset.single_le_sum
            (f := fun i : Fin 6 ↦
              (A.interp symC).coeff (Finsupp.single i 1) * (f i).coeff (Finsupp.single x 4) +
                (A.interp symC).coeff (Finsupp.single i 2) *
                  (f i ^ 2).coeff (Finsupp.single x 4))
            (fun i _ ↦ ?_) (Finset.mem_univ (0 : Fin 6))
          exact add_nonneg
            (mul_nonneg ((hnn symC).coeff_nonneg _) ((hf_weak i).coeff_nonneg _))
            (mul_nonneg ((hnn symC).coeff_nonneg _) (((hf_weak i).pow 2).coeff_nonneg _))
        linarith
      · -- Subcase 1b-ii: `g₂₀ = 1` contradicts `coeff x + coeff x^2`.
        have hlhs_c1 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 1) =
            g₁₀ * s₁ + 2 * s₀ * s₁ + g₁₁ * s₁ * a₀ := by
          rw [hlhs_simp, hg20_1]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 1 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hlhs_c2 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 2) =
            g₁₀ + (2 * s₀ + s₁ ^ 2) + g₁₁ * a₀ := by
          rw [hlhs_simp, hg20_1]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 2 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hf0_c1 : (f 0).coeff (Finsupp.single x 1) = s₁ ^ 2 + 2 * s₀ * s₁ := by
          change (A.evalTerm (termS (termS (.var x)))).coeff (Finsupp.single x 1) = _
          rw [hssx_simp]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 1 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hf0_c2 : (f 0).coeff (Finsupp.single x 2) = s₁ + 2 * s₀ + s₁ ^ 2 := by
          change (A.evalTerm (termS (termS (.var x)))).coeff (Finsupp.single x 2) = _
          rw [hssx_simp]
          simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 2 (by decide)),
            coeff_C_mul_X_pow_self]
          norm_num
        have hx_c1 : (X x : MvPolynomial V ℤ).coeff (Finsupp.single x 1) = 1 := coeff_X_same x
        have hx_c2 : (X x : MvPolynomial V ℤ).coeff (Finsupp.single x 2) = 0 := by
          have h1 := coeff_single_X_pow_self x 2 1
          simp only [pow_one, OfNat.one_ne_ofNat, ↓reduceIte] at h1
          exact h1
        have hxsq_c1 : ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 1) = 0 := by
          rw [coeff_single_X_pow_self]
          norm_num
        have hxsq_c2 : ((X x : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 2) = 1 := by
          rw [coeff_single_X_pow_self]
          norm_num
        have hge1 := (hrhs_ge (Finsupp.single x 1)).trans (hcoeff_le (Finsupp.single x 1))
        have hge2 := (hrhs_ge (Finsupp.single x 2)).trans (hcoeff_le (Finsupp.single x 2))
        rw [hsum6, hlhs_c1] at hge1
        rw [hsum6, hlhs_c2] at hge2
        have hf1 : f 1 = X x := rfl
        have hf2 : f 2 = X x := rfl
        have hf3 : f 3 = X x := rfl
        have hf4 : f 4 = X x := rfl
        have hf5 : f 5 = X x := rfl
        rw [hf1, hf2, hf3, hf4, hf5, hclin0_1, hcsq0_0, hf0_c1, hx_c1, hxsq_c1] at hge1
        rw [hf1, hf2, hf3, hf4, hf5, hclin0_1, hcsq0_0, hf0_c2, hx_c2, hxsq_c2] at hge2
        have hm1 := hc_mono 1
        have hm2 := hc_mono 2
        have hm3 := hc_mono 3
        have hm4 := hc_mono 4
        have hm5 := hc_mono 5
        have hg10_le : g₁₀ ≤ 1 := by rcases hg₁₀_zo with h | h <;> omega
        have hg11a0 : g₁₁ * a₀ ≤ 1 := by
          rcases hg₁₁_zo with h | h <;> rcases ha₀_zo with h' | h' <;> simp [h, h']
        rcases hs₁_zo with hs1_0 | hs1_1
        · rw [hs1_0] at hge1 hge2
          linarith
        · rw [hs1_1] at hge1 hge2
          linarith
    · -- Subcase 1a: `c_sq 0 = 1` contradicts degree-8 coefficient.
      have hlhs_c8 : (A.evalTerm (illustrativeLhs x)).coeff (Finsupp.single x 8) = 0 := by
        rw [hlhs_eq, coeff_add_apply]
        have hzero : (C g₀₂ * (C a₀ : MvPolynomial V ℤ) ^ 2).coeff (Finsupp.single x 8) = 0 := by
          rw [← map_pow, ← map_mul, coeff_C_of_ne_zero (hne0 8 (by decide))]
        rw [hzero, add_zero]
        exact coeff_eight_quad_comp x s₀ s₁ s₂ g₀₀ g₁₀ g₀₁ a₀ g₂₀ g₁₁
      have hf0sq_c8 : (f 0 ^ 2).coeff (Finsupp.single x 8) = 1 := by
        change (A.evalTerm (termS (termS (.var x))) ^ 2).coeff (Finsupp.single x 8) = 1
        rw [hssx_simp]
        set p₀ := s₀ + s₁ * s₀ + s₀ ^ 2
        set p₁ := s₁ ^ 2 + 2 * s₀ * s₁
        set p₂ := s₁ + 2 * s₀ + s₁ ^ 2
        set p₃ := 2 * s₁
        have hsq_exp :
            (C p₀ + C p₁ * (X x : MvPolynomial V ℤ) ^ 1 + C p₂ * X x ^ 2 +
              C p₃ * X x ^ 3 + C 1 * X x ^ 4) ^ 2 =
            C (p₀ ^ 2) +
            C (2 * p₀ * p₁) * X x ^ 1 +
            C (2 * p₀ * p₂ + p₁ ^ 2) * X x ^ 2 +
            C (2 * p₀ * p₃ + 2 * p₁ * p₂) * X x ^ 3 +
            C (2 * p₀ + 2 * p₁ * p₃ + p₂ ^ 2) * X x ^ 4 +
            C (2 * p₁ + 2 * p₂ * p₃) * X x ^ 5 +
            C (2 * p₂ + p₃ ^ 2) * X x ^ 6 +
            C (2 * p₃) * X x ^ 7 +
            C 1 * X x ^ 8 := by
          simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
          ring
        rw [hsq_exp]
        simp only [coeff_add_apply, coeff_C_of_ne_zero (hne0 8 (by decide)), coeff_C_mul_X_pow_self]
        norm_num
      have hge8 := (hrhs_ge (Finsupp.single x 8)).trans (hcoeff_le (Finsupp.single x 8))
      have hterm0 : 1 ≤
          (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) *
            (f 0).coeff (Finsupp.single x 8) +
          (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) *
            (f 0 ^ 2).coeff (Finsupp.single x 8) := by
        rw [hcsq0_1, hf0sq_c8]
        have hfirst : 0 ≤ (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) *
            (f 0).coeff (Finsupp.single x 8) :=
          mul_nonneg ((hnn symC).coeff_nonneg _) ((hf_weak 0).coeff_nonneg _)
        linarith
      have hsum_ge :
          (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 1) *
            (f 0).coeff (Finsupp.single x 8) +
          (A.interp symC).coeff (Finsupp.single (0 : Fin 6) 2) *
            (f 0 ^ 2).coeff (Finsupp.single x 8) ≤
          ∑ i : Fin 6,
            ((A.interp symC).coeff (Finsupp.single i 1) * (f i).coeff (Finsupp.single x 8) +
              (A.interp symC).coeff (Finsupp.single i 2) *
                (f i ^ 2).coeff (Finsupp.single x 8)) := by
        refine Finset.single_le_sum
          (f := fun i : Fin 6 ↦
            (A.interp symC).coeff (Finsupp.single i 1) * (f i).coeff (Finsupp.single x 8) +
              (A.interp symC).coeff (Finsupp.single i 2) *
                (f i ^ 2).coeff (Finsupp.single x 8))
          (fun i _ ↦ ?_) (Finset.mem_univ (0 : Fin 6))
        exact add_nonneg
          (mul_nonneg ((hnn symC).coeff_nonneg _) ((hf_weak i).coeff_nonneg _))
          (mul_nonneg ((hnn symC).coeff_nonneg _) (((hf_weak i).pow 2).coeff_nonneg _))
      linarith

/-- Corollary of `no_deg_le_two_zero_one_absPos_interp` for strict absolute positiveness
(`main.tex`, Section 2, lines 276–284). -/
theorem no_deg_le_two_zero_one_absPosStrict_interp {V : Type*} (x : V)
    (A : PolyInterpretation illustrativeLang)
    (hmono : A.IsStrictlyMonotonic)
    (hdeg : ∀ {k : ℕ} (f : illustrativeLang.Functions k), (A.interp f).totalDegree ≤ 2)
    (hcoeff : ∀ {k : ℕ} (f : illustrativeLang.Functions k) (d : Fin k →₀ ℕ),
      (A.interp f).coeff d = 0 ∨ (A.interp f).coeff d = 1) :
    ¬ IsAbsPosStrict (A.evalTerm (illustrativeLhs x) - A.evalTerm (illustrativeRhs x)) :=
  fun h ↦ no_deg_le_two_zero_one_absPos_interp x A hmono hdeg hcoeff h.toWeak

end Papers.arxiv_2606_30127
