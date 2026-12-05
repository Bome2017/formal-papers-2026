module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2609_34883.LambdaSyntax

/-!
# Beta-Reduction, Normal Order, and Church Encodings (`arXiv:2609.34883v1`, Section 4)

Formalization of leftmost-outermost $\beta$-redex indexing, `betaReductionStep`, relational single-
and multi-step $\beta$-reduction, normal-order evaluation and halting uniqueness, and Church
boolean encodings (`TRUE`, `FALSE`, `AND`, `OR`, `NOT`) including the mechanized `andTrueTrue`
trace and complete truth tables from Section 4 of Ciobâcă, Gratie, and Rotariu
(`arXiv:2609.34883v1`).

## Main declarations

* `Papers.arxiv_2609_34883.numRedexes`, `Papers.arxiv_2609_34883.betaReductionStep`,
  `Papers.arxiv_2609_34883.BetaStep`, `Papers.arxiv_2609_34883.BetaStar`,
  `Papers.arxiv_2609_34883.betaStep_iff_exists_betaReductionStep`: $\beta$-redex counting,
  indexed reduction from leftmost-outermost to rightmost-innermost, and exact correspondence with
  relational $\beta$-reduction.
* `Papers.arxiv_2609_34883.normalOrderStep`, `Papers.arxiv_2609_34883.normalOrderAux`,
  `Papers.arxiv_2609_34883.normalOrderEndsInNSteps`,
  `Papers.arxiv_2609_34883.normalOrderStepsUnique`,
  `Papers.arxiv_2609_34883.normalOrderHalts`, `Papers.arxiv_2609_34883.normalOrder`:
  normal-order reduction strategy, termination uniqueness, and $\alpha$-invariance.
* `Papers.arxiv_2609_34883.trueVar`, `Papers.arxiv_2609_34883.falseVar`,
  `Papers.arxiv_2609_34883.andVar`, `Papers.arxiv_2609_34883.orVar`,
  `Papers.arxiv_2609_34883.notVar`, `Papers.arxiv_2609_34883.trueVal`,
  `Papers.arxiv_2609_34883.falseVal`, `Papers.arxiv_2609_34883.andVal`,
  `Papers.arxiv_2609_34883.isTrue`, `Papers.arxiv_2609_34883.isFalse`,
  `Papers.arxiv_2609_34883.isAND`, `Papers.arxiv_2609_34883.andTrueTrue`,
  `Papers.arxiv_2609_34883.church_and_spec`, `Papers.arxiv_2609_34883.church_or_spec`,
  `Papers.arxiv_2609_34883.church_not_spec`: Church boolean values and logical operators with
  mechanized normal-order verification.

## Source correspondence

* `paper.tex`, Section 4 (, lines 344–390).
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Count the total number of $\beta$-redex subterms $(\lambda x.\, b)\;a$ inside a `LambdaTerm`. -/
def numRedexes : LambdaTerm → ℕ
  | .var _ => 0
  | .lam _ body => numRedexes body
  | .app (.lam _ body) arg => 1 + numRedexes body + numRedexes arg
  | .app fn arg => numRedexes fn + numRedexes arg

@[simp]
theorem numRedexes_var (x : ℕ) : numRedexes (.var x) = 0 := rfl

@[simp]
theorem numRedexes_lam (x : ℕ) (body : LambdaTerm) :
    numRedexes (.lam x body) = numRedexes body := rfl

@[simp]
theorem numRedexes_app_lam (x : ℕ) (body arg : LambdaTerm) :
    numRedexes (.app (.lam x body) arg) = 1 + numRedexes body + numRedexes arg := rfl

/-- Indexed single-step $\beta$-reduction (`betaReductionStep` in `paper.tex`, line 346): contracts
the `idx`-th $\beta$-redex ordered from leftmost-outermost (`0`) to rightmost-innermost, returning
`none` when `numRedexes t ≤ idx`. -/
def betaReductionStep : LambdaTerm → ℕ → Option LambdaTerm
  | .var _, _ => none
  | .lam x body, idx => (betaReductionStep body idx).map (LambdaTerm.lam x)
  | .app (.lam x body) arg, idx =>
    if idx = 0 then
      some (caSubst body x arg)
    else if idx - 1 < numRedexes body then
      (betaReductionStep body (idx - 1)).map fun b' ↦ .app (.lam x b') arg
    else
      (betaReductionStep arg (idx - 1 - numRedexes body)).map fun a' ↦
        .app (.lam x body) a'
  | .app fn arg, idx =>
    if idx < numRedexes fn then
      (betaReductionStep fn idx).map fun f' ↦ .app f' arg
    else
      (betaReductionStep arg (idx - numRedexes fn)).map fun a' ↦ .app fn a'

/-- `betaReductionStep t idx` returns `some` term if and only if `idx < numRedexes t`. -/
theorem betaReductionStep_isSome_iff (t : LambdaTerm) (idx : ℕ) :
    (betaReductionStep t idx).isSome ↔ idx < numRedexes t := by
  induction t generalizing idx with
  | var _ => simp [betaReductionStep]
  | lam x body ih => simp [betaReductionStep, ih]
  | app fn arg ihf iha =>
    cases fn with
    | var z =>
      simp [betaReductionStep, numRedexes, iha]
    | lam x body =>
      have ihBody : ∀ k : ℕ, (betaReductionStep body k).isSome ↔ k < numRedexes body := by
        intro k
        simpa [betaReductionStep, numRedexes] using ihf k
      simp only [betaReductionStep, numRedexes_app_lam]
      by_cases hZero : idx = 0
      · subst hZero
        simp
      · rw [ite_eq_right hZero]
        by_cases hLeft : idx - 1 < numRedexes body
        · rw [ite_eq_left hLeft]
          simp only [Option.isSome_map, ihBody (idx - 1)]
          omega
        · rw [ite_eq_right hLeft]
          simp only [Option.isSome_map, iha (idx - 1 - numRedexes body)]
          omega
    | app f₁ f₂ =>
      simp only [betaReductionStep, numRedexes]
      by_cases hLeft : idx < numRedexes (.app f₁ f₂)
      · rw [ite_eq_left hLeft]
        simp only [Option.isSome_map, ihf idx]
        omega
      · rw [ite_eq_right hLeft]
        simp only [Option.isSome_map, iha (idx - numRedexes (.app f₁ f₂))]
        omega

/-- Relational single-step $\beta$-reduction $t \to_\beta t'$ on named $\lambda$-terms. -/
inductive BetaStep : LambdaTerm → LambdaTerm → Prop
  /-- Contraction of a top-level $\beta$-redex $(\lambda x.\, \text{body})\;\text{arg} \to_\beta
  \text{body}[[x/\text{arg}]]$. -/
  | redex (x : ℕ) (body arg : LambdaTerm) :
      BetaStep (.app (.lam x body) arg) (caSubst body x arg)
  /-- Contextual $\beta$-step under a lambda binder. -/
  | lam (x : ℕ) {b b' : LambdaTerm} :
      BetaStep b b' → BetaStep (.lam x b) (.lam x b')
  /-- Contextual $\beta$-step in the function position of an application. -/
  | appLeft {f f' : LambdaTerm} (a : LambdaTerm) :
      BetaStep f f' → BetaStep (.app f a) (.app f' a)
  /-- Contextual $\beta$-step in the argument position of an application. -/
  | appRight (f : LambdaTerm) {a a' : LambdaTerm} :
      BetaStep a a' → BetaStep (.app f a) (.app f a')

/-- Reflexive-transitive closure $\to_\beta^*$ (`betaReductionClosure` in `paper.tex`, line 399). -/
abbrev BetaStar : LambdaTerm → LambdaTerm → Prop :=
  Relation.ReflTransGen BetaStep

private theorem betaStep_of_betaReductionStep :
    ∀ (t : LambdaTerm) {idx : ℕ} {t' : LambdaTerm},
      idx < numRedexes t → betaReductionStep t idx = some t' → BetaStep t t'
  | .var _, _, _, hIdx, _ => absurd hIdx (Nat.not_lt_zero _)
  | .lam x body, _, _, hIdx, hStep => by
    simp only [betaReductionStep, Option.map_eq_some_iff] at hStep
    rcases hStep with ⟨b', hbStep, rfl⟩
    exact BetaStep.lam x (betaStep_of_betaReductionStep body hIdx hbStep)
  | .app (.var z) arg, idx, _, hIdx, hStep => by
    have hArgIdx : idx < numRedexes arg := by simpa [numRedexes] using hIdx
    simp only [betaReductionStep, numRedexes, Nat.not_lt_zero, ite_false, Nat.sub_zero,
      Option.map_eq_some_iff] at hStep
    rcases hStep with ⟨a', haStep, rfl⟩
    exact BetaStep.appRight (.var z) (betaStep_of_betaReductionStep arg hArgIdx haStep)
  | .app (.lam x body) arg, idx, t', hIdx, hStep => by
    simp only [betaReductionStep] at hStep
    by_cases hZero : idx = 0
    · subst hZero
      simp only [ite_true, Option.some.injEq] at hStep
      subst hStep
      exact BetaStep.redex x body arg
    · rw [ite_eq_right hZero] at hStep
      by_cases hLeft : idx - 1 < numRedexes body
      · rw [ite_eq_left hLeft, Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨b', hbStep, rfl⟩
        exact BetaStep.appLeft arg
          (BetaStep.lam x (betaStep_of_betaReductionStep body hLeft hbStep))
      · rw [ite_eq_right hLeft, Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨a', haStep, rfl⟩
        have hArgIdx : idx - 1 - numRedexes body < numRedexes arg := by
          simp only [numRedexes_app_lam] at hIdx
          omega
        exact BetaStep.appRight (.lam x body)
          (betaStep_of_betaReductionStep arg hArgIdx haStep)
  | .app (.app f₁ f₂) arg, idx, t', hIdx, hStep => by
    simp only [betaReductionStep] at hStep
    by_cases hLeft : idx < numRedexes (.app f₁ f₂)
    · rw [ite_eq_left hLeft, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨f', hfStep, rfl⟩
      exact BetaStep.appLeft arg (betaStep_of_betaReductionStep (.app f₁ f₂) hLeft hfStep)
    · rw [ite_eq_right hLeft, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨a', haStep, rfl⟩
      have hArgIdx : idx - numRedexes (.app f₁ f₂) < numRedexes arg := by
        simp only [numRedexes] at hIdx
        omega
      exact BetaStep.appRight (.app f₁ f₂) (betaStep_of_betaReductionStep arg hArgIdx haStep)

/-- Exact correspondence between relational `BetaStep` and indexed `betaReductionStep`:
$t \to_\beta t'$ holds if and only if some valid index `idx < numRedexes t` reduces `t` to `t'`. -/
theorem betaStep_iff_exists_betaReductionStep (t t' : LambdaTerm) :
    BetaStep t t' ↔ ∃ idx : ℕ, idx < numRedexes t ∧ betaReductionStep t idx = some t' := by
  constructor
  · intro h
    induction h with
    | redex x body arg =>
      refine ⟨0, ?_, ?_⟩
      · simp only [numRedexes_app_lam]
        omega
      · simp [betaReductionStep]
    | lam x _ ih =>
      rcases ih with ⟨idx, hIdx, hStep⟩
      exact ⟨idx, hIdx, by simp [betaReductionStep, hStep]⟩
    | @appLeft f f' arg hf ih =>
      rcases ih with ⟨idx, hIdx, hStep⟩
      cases f with
      | var _ =>
        simp at hIdx
      | lam x body =>
        cases hf with
        | lam _ _ =>
          simp only [betaReductionStep, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨b', hbStep, hEq⟩
          injection hEq with _ hbEq
          subst hbEq
          refine ⟨idx + 1, ?_, ?_⟩
          · simp only [numRedexes_app_lam, numRedexes_lam] at hIdx ⊢
            omega
          · have hIdxBody : idx < numRedexes body := by simpa using hIdx
            simp [betaReductionStep, hIdxBody, hbStep]
      | app f₁ f₂ =>
        refine ⟨idx, ?_, ?_⟩
        · simp only [numRedexes] at hIdx ⊢
          omega
        · simp [betaReductionStep, hIdx, hStep]
    | @appRight fn a a' _ ih =>
      rcases ih with ⟨idx, hIdx, hStep⟩
      cases fn with
      | var z =>
        refine ⟨idx, ?_, ?_⟩
        · simpa [numRedexes] using hIdx
        · simp [betaReductionStep, hStep]
      | lam x body =>
        refine ⟨1 + numRedexes body + idx, ?_, ?_⟩
        · simp only [numRedexes_app_lam]
          omega
        · have hNe : 1 + numRedexes body + idx ≠ 0 := by omega
          have hNotLeft : ¬ (1 + numRedexes body + idx) - 1 < numRedexes body := by omega
          have hSub : (1 + numRedexes body + idx) - 1 - numRedexes body = idx := by omega
          rw [betaReductionStep, ite_eq_right hNe, ite_eq_right hNotLeft, hSub]
          simp [hStep]
      | app f₁ f₂ =>
        refine ⟨numRedexes (.app f₁ f₂) + idx, ?_, ?_⟩
        · simp only [numRedexes]
          omega
        · have hNotLeft : ¬ numRedexes (.app f₁ f₂) + idx < numRedexes (.app f₁ f₂) := by omega
          simp [betaReductionStep, hNotLeft, hStep]
  · rintro ⟨idx, hIdx, hStep⟩
    exact betaStep_of_betaReductionStep t hIdx hStep

/-- Redex count on canonical `DeBruijnTerm`s. -/
def DeBruijnTerm.numRedexes : DeBruijnTerm → ℕ
  | .bvar _ => 0
  | .fvar _ => 0
  | .lam body => body.numRedexes
  | .app (.lam body) arg => 1 + body.numRedexes + arg.numRedexes
  | .app fn arg => fn.numRedexes + arg.numRedexes

/-- Indexed $\beta$-reduction on canonical `DeBruijnTerm`s. -/
def DeBruijnTerm.betaReductionStep : DeBruijnTerm → ℕ → Option DeBruijnTerm
  | .bvar _, _ => none
  | .fvar _, _ => none
  | .lam body, idx => (body.betaReductionStep idx).map DeBruijnTerm.lam
  | .app (.lam body) arg, idx =>
    if idx = 0 then
      some (dbSubstBVar 0 arg body)
    else if idx - 1 < body.numRedexes then
      (body.betaReductionStep (idx - 1)).map fun b' ↦ .app (.lam b') arg
    else
      (arg.betaReductionStep (idx - 1 - body.numRedexes)).map fun a' ↦ .app (.lam body) a'
  | .app fn arg, idx =>
    if idx < fn.numRedexes then
      (fn.betaReductionStep idx).map fun f' ↦ .app f' arg
    else
      (arg.betaReductionStep (idx - fn.numRedexes)).map fun a' ↦ .app fn a'

private theorem numRedexes_toDeBruijnAux (b : List ℕ) (t : LambdaTerm) :
    (toDeBruijnAux b t).numRedexes = numRedexes t := by
  induction t generalizing b with
  | var x =>
    simp only [toDeBruijnAux_var, numRedexes_var]
    cases boundLookup x b <;> rfl
  | lam x body ih =>
    simp [DeBruijnTerm.numRedexes, ih (x :: b)]
  | app fn arg ihf iha =>
    cases fn with
    | var z =>
      cases h : boundLookup z b <;>
        simp [h, DeBruijnTerm.numRedexes, numRedexes, iha b]
    | lam x body =>
      have ihBody := ihf b
      simp only [toDeBruijnAux_lam, DeBruijnTerm.numRedexes, numRedexes_lam] at ihBody
      simp [DeBruijnTerm.numRedexes, ihBody, iha b]
    | app f₁ f₂ =>
      have ihFn := ihf b
      simp only [toDeBruijnAux_app] at ihFn
      simp [DeBruijnTerm.numRedexes, numRedexes, ihFn, iha b]

private theorem betaReductionStep_map_toDeBruijnAux (b : List ℕ) (t : LambdaTerm) (idx : ℕ) :
    (betaReductionStep t idx).map (toDeBruijnAux b) =
      (toDeBruijnAux b t).betaReductionStep idx := by
  induction t generalizing b idx with
  | var x =>
    simp only [betaReductionStep, Option.map_none, toDeBruijnAux_var]
    cases boundLookup x b <;> rfl
  | lam x body ih =>
    simp only [betaReductionStep, toDeBruijnAux_lam, DeBruijnTerm.betaReductionStep,
      ← ih (x :: b) idx, Option.map_map]
    rfl
  | app fn arg ihf iha =>
    cases fn with
    | var z =>
      simp only [betaReductionStep, numRedexes_var, Nat.not_lt_zero, ite_false, Nat.sub_zero,
        Option.map_map, Function.comp_def]
      have hRhs :
          (toDeBruijnAux b (.app (.var z) arg)).betaReductionStep idx =
            ((toDeBruijnAux b arg).betaReductionStep idx).map
              (fun a' ↦ .app (toDeBruijnAux b (.var z)) a') := by
        simp only [toDeBruijnAux_app, toDeBruijnAux_var]
        cases boundLookup z b <;> rfl
      rw [hRhs, ← iha b idx, Option.map_map]
      rfl
    | lam x body =>
      have hNumBody : (toDeBruijnAux (x :: b) body).numRedexes = numRedexes body :=
        numRedexes_toDeBruijnAux (x :: b) body
      simp only [betaReductionStep, toDeBruijnAux_app, toDeBruijnAux_lam,
        DeBruijnTerm.betaReductionStep, hNumBody]
      by_cases hZero : idx = 0
      · subst hZero
        simp only [ite_true, Option.map_some]
        rw [caSubst_def, toDeBruijnAux_caSubstWithIds b (defaultSubstIds_valid body x arg)]
      · rw [ite_eq_right hZero, ite_eq_right hZero]
        by_cases hLeft : idx - 1 < numRedexes body
        · rw [ite_eq_left hLeft, ite_eq_left hLeft]
          have ihBody := ihf b (idx - 1)
          simp only [betaReductionStep, toDeBruijnAux_lam, DeBruijnTerm.betaReductionStep,
            Option.map_map, Function.comp_def] at ihBody
          cases hSub : betaReductionStep body (idx - 1) <;>
            cases hSubDB : (toDeBruijnAux (x :: b) body).betaReductionStep (idx - 1)
          · rfl
          · simp [hSub, hSubDB] at ihBody
          · simp [hSub, hSubDB] at ihBody
          · simp only [hSub, hSubDB, Option.map_some, toDeBruijnAux_app, toDeBruijnAux_lam,
              Option.some.injEq, DeBruijnTerm.app.injEq, DeBruijnTerm.lam.injEq,
              and_true] at ihBody ⊢
            exact ihBody
        · rw [ite_eq_right hLeft, ite_eq_right hLeft, ← iha b (idx - 1 - numRedexes body),
            Option.map_map, Option.map_map]
          rfl
    | app f₁ f₂ =>
      have hNumFn :
          ((toDeBruijnAux b f₁).app (toDeBruijnAux b f₂)).numRedexes =
            numRedexes (.app f₁ f₂) :=
        numRedexes_toDeBruijnAux b (.app f₁ f₂)
      simp only [betaReductionStep, toDeBruijnAux_app, DeBruijnTerm.betaReductionStep, hNumFn]
      by_cases hLeft : idx < numRedexes (.app f₁ f₂)
      · rw [ite_eq_left hLeft, ite_eq_left hLeft]
        have ihFn := ihf b idx
        simp only [toDeBruijnAux_app] at ihFn
        rw [← ihFn, Option.map_map, Option.map_map]
        rfl
      · rw [ite_eq_right hLeft, ite_eq_right hLeft, ← iha b (idx - numRedexes (.app f₁ f₂)),
          Option.map_map, Option.map_map]
        rfl

/-- Alpha-equivalent terms have equal redex counts. -/
theorem alphaEquiv_numRedexes_eq {t₁ t₂ : LambdaTerm} (h : AlphaEquiv t₁ t₂) :
    numRedexes t₁ = numRedexes t₂ := by
  rw [alphaEquiv_iff_toDeBruijn_eq] at h
  rw [← numRedexes_toDeBruijnAux [] t₁, ← numRedexes_toDeBruijnAux [] t₂]
  exact congrArg DeBruijnTerm.numRedexes h

/-- Single-step normal-order reduction (`normalOrderStep` in `paper.tex`, line 367): reduces the
leftmost-outermost $\beta$-redex (`idx = 0`), or returns `none` when no $\beta$-redex exists. -/
def normalOrderStep (t : LambdaTerm) : Option LambdaTerm :=
  betaReductionStep t 0

/-- `normalOrderStep t` returns `none` if and only if `t` is in $\beta$-normal form
(`numRedexes t = 0`). -/
theorem normalOrderStep_eq_none_iff (t : LambdaTerm) :
    normalOrderStep t = none ↔ numRedexes t = 0 := by
  have hSome := betaReductionStep_isSome_iff t 0
  cases h : betaReductionStep t 0 with
  | none =>
    simp only [normalOrderStep, h, Option.isSome_none, Bool.false_eq_true, false_iff,
      not_lt, Nat.le_zero] at hSome ⊢
    exact ⟨fun _ ↦ hSome, fun _ ↦ trivial⟩
  | some t' =>
    simp only [normalOrderStep, h, Option.isSome_some, true_iff, reduceCtorEq, false_iff] at hSome ⊢
    omega

/-- Every successful `normalOrderStep` is a valid `BetaStep`. -/
theorem normalOrderStep_toBetaStep {t t' : LambdaTerm} (h : normalOrderStep t = some t') :
    BetaStep t t' := by
  rw [betaStep_iff_exists_betaReductionStep]
  have hLt : 0 < numRedexes t :=
    (betaReductionStep_isSome_iff t 0).mp (by rw [← normalOrderStep, h]; simp)
  exact ⟨0, hLt, h⟩

/-- Bounded `n`-step normal-order evaluator (`normalOrder'` in `paper.tex`, line 375). -/
def normalOrderAux (t : LambdaTerm) : ℕ → LambdaTerm
  | 0 => t
  | n + 1 =>
    match normalOrderStep t with
    | some t' => normalOrderAux t' n
    | none => t

@[simp]
theorem normalOrderAux_zero (t : LambdaTerm) : normalOrderAux t 0 = t := rfl

/-- Step-indexed normal-order halting predicate (`normalOrderEndsInNSteps` in `paper.tex`, line
382). -/
def normalOrderEndsInNSteps (t : LambdaTerm) : ℕ → Prop
  | 0 => normalOrderStep t = none
  | n + 1 => ∃ t' : LambdaTerm, normalOrderStep t = some t' ∧ normalOrderEndsInNSteps t' n

/-- Executable witness verifier executing `n` normal-order steps and confirming normal form at
step `n`. -/
def normalOrderExactResult : LambdaTerm → ℕ → Option LambdaTerm
  | t, 0 => if (normalOrderStep t).isNone then some t else none
  | t, n + 1 => (normalOrderStep t).bind fun t' ↦ normalOrderExactResult t' n

/-- `normalOrderExactResult t n = some res` holds iff `normalOrderEndsInNSteps t n` holds with
`normalOrderAux t n = res`. -/
theorem normalOrderExactResult_eq_some_iff (t res : LambdaTerm) (n : ℕ) :
    normalOrderExactResult t n = some res ↔
      normalOrderEndsInNSteps t n ∧ normalOrderAux t n = res := by
  induction n generalizing t with
  | zero =>
    simp only [normalOrderExactResult, normalOrderEndsInNSteps, normalOrderAux_zero]
    cases normalOrderStep t <;> simp
  | succ n ih =>
    simp only [normalOrderExactResult, normalOrderEndsInNSteps, normalOrderAux]
    cases hStep : normalOrderStep t with
    | none => simp
    | some t' => simp [ih t']

/-- Uniqueness of the halting step count for normal-order evaluation (`normalOrderStepsUnique` in
`paper.tex`, line 385). -/
theorem normalOrderStepsUnique {t : LambdaTerm} {n m : ℕ}
    (hn : normalOrderEndsInNSteps t n) (hm : normalOrderEndsInNSteps t m) :
    n = m := by
  induction n generalizing t m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rcases hm with ⟨t', hSome, _⟩
      rw [normalOrderEndsInNSteps] at hn
      rw [hn] at hSome
      cases hSome
  | succ n ih =>
    rcases hn with ⟨t₁, hSome₁, hn'⟩
    cases m with
    | zero =>
      rw [normalOrderEndsInNSteps] at hm
      rw [hm] at hSome₁
      cases hSome₁
    | succ m =>
      rcases hm with ⟨t₂, hSome₂, hm'⟩
      have hEq : t₁ = t₂ := Option.some.inj (hSome₁.symm.trans hSome₂)
      subst hEq
      exact congrArg Nat.succ (ih hn' hm')

/-- Normal-order halting predicate (`normalOrderHalts` in `paper.tex`, line 359). -/
def normalOrderHalts (t : LambdaTerm) : Prop :=
  ∃ n : ℕ, normalOrderEndsInNSteps t n

/-- Totalized normal-order evaluator (`normalOrder` in `paper.tex`, lines 359 and 387), returning
the unique normal form when `normalOrderHalts t` holds. -/
noncomputable def normalOrder (t : LambdaTerm) : LambdaTerm := by
  classical
  exact if h : normalOrderHalts t then normalOrderAux t h.choose else t

/-- Whenever `normalOrderEndsInNSteps t n` holds, `normalOrder t` equals `normalOrderAux t n`. -/
theorem normalOrder_eq_of_endsInNSteps {t : LambdaTerm} {n : ℕ}
    (hn : normalOrderEndsInNSteps t n) :
    normalOrder t = normalOrderAux t n := by
  have hHalts : normalOrderHalts t := ⟨n, hn⟩
  unfold normalOrder
  rw [dite_eq_left hHalts]
  exact congrArg (normalOrderAux t) (normalOrderStepsUnique hHalts.choose_spec hn)

/-- If `normalOrderEndsInNSteps t n`, then `t` reduces in `BetaStar` to `normalOrderAux t n` and
the result has zero remaining $\beta$-redexes. -/
theorem betaStar_normalOrderAux_of_ends {t : LambdaTerm} {n : ℕ}
    (hn : normalOrderEndsInNSteps t n) :
    BetaStar t (normalOrderAux t n) ∧ numRedexes (normalOrderAux t n) = 0 := by
  induction n generalizing t with
  | zero =>
    exact ⟨Relation.ReflTransGen.refl, (normalOrderStep_eq_none_iff t).mp hn⟩
  | succ n ih =>
    rcases hn with ⟨t', hStep, hn'⟩
    simp only [normalOrderAux, hStep]
    rcases ih hn' with ⟨hStar, hNorm⟩
    exact ⟨Relation.ReflTransGen.head (normalOrderStep_toBetaStep hStep) hStar, hNorm⟩

/-- Alpha-invariance of normal-order evaluation: $\alpha$-equivalent terms halt in the same number
of normal-order steps with $\alpha$-equivalent normal forms. -/
theorem alphaEquiv_normalOrderEndsInNSteps {t₁ t₂ : LambdaTerm} {n : ℕ}
    (hAlpha : AlphaEquiv t₁ t₂) (hEnds : normalOrderEndsInNSteps t₁ n) :
    normalOrderEndsInNSteps t₂ n ∧
      AlphaEquiv (normalOrderAux t₁ n) (normalOrderAux t₂ n) := by
  induction n generalizing t₁ t₂ with
  | zero =>
    have hNum : numRedexes t₂ = 0 := by
      rw [← alphaEquiv_numRedexes_eq hAlpha]
      exact (normalOrderStep_eq_none_iff t₁).mp hEnds
    exact ⟨(normalOrderStep_eq_none_iff t₂).mpr hNum, hAlpha⟩
  | succ n ih =>
    rcases hEnds with ⟨t₁', hStep₁, hRest₁⟩
    have hDB : toDeBruijn t₁ = toDeBruijn t₂ := (alphaEquiv_iff_toDeBruijn_eq t₁ t₂).mp hAlpha
    have hMap₁ := betaReductionStep_map_toDeBruijnAux [] t₁ 0
    have hMap₂ := betaReductionStep_map_toDeBruijnAux [] t₂ 0
    change (normalOrderStep t₁).map toDeBruijn = (toDeBruijn t₁).betaReductionStep 0 at hMap₁
    change (normalOrderStep t₂).map toDeBruijn = (toDeBruijn t₂).betaReductionStep 0 at hMap₂
    rw [hStep₁, Option.map_some, hDB, ← hMap₂] at hMap₁
    rcases Option.map_eq_some_iff.mp hMap₁.symm with ⟨t₂', hStep₂, hEqDB⟩
    have hAlpha' : AlphaEquiv t₁' t₂' := (alphaEquiv_iff_toDeBruijn_eq t₁' t₂').mpr hEqDB.symm
    rcases ih hAlpha' hRest₁ with ⟨hEnds₂, hAlphaRes⟩
    refine ⟨⟨t₂', hStep₂, hEnds₂⟩, ?_⟩
    simpa [normalOrderAux, hStep₁, hStep₂] using hAlphaRes

/-- Alpha-invariance of `normalOrderHalts` and `normalOrder`. -/
theorem alphaEquiv_normalOrder {t₁ t₂ : LambdaTerm} (hAlpha : AlphaEquiv t₁ t₂)
    (hHalts : normalOrderHalts t₁) :
    normalOrderHalts t₂ ∧ AlphaEquiv (normalOrder t₁) (normalOrder t₂) := by
  rcases hHalts with ⟨n, hEnds₁⟩
  rcases alphaEquiv_normalOrderEndsInNSteps hAlpha hEnds₁ with ⟨hEnds₂, hAlphaRes⟩
  refine ⟨⟨n, hEnds₂⟩, ?_⟩
  rw [normalOrder_eq_of_endsInNSteps hEnds₁, normalOrder_eq_of_endsInNSteps hEnds₂]
  exact hAlphaRes

/-- Parameterized Church `TRUE` term $\lambda x.\, \lambda y.\, x$ (`trueVar(x, y)` in
`paper.tex`, line 349). -/
def trueVar (x y : ℕ) : LambdaTerm :=
  .lam x (.lam y (.var x))

/-- Parameterized Church `FALSE` term $\lambda x.\, \lambda y.\, y$. -/
def falseVar (x y : ℕ) : LambdaTerm :=
  .lam x (.lam y (.var y))

/-- Parameterized Church `AND` combinator $\lambda p.\, \lambda q.\, (p\;q)\;p$ (`andVar(p, q)` in
`paper.tex`, line 349). -/
def andVar (p q : ℕ) : LambdaTerm :=
  .lam p (.lam q (.app (.app (.var p) (.var q)) (.var p)))

/-- Parameterized Church `OR` combinator $\lambda p.\, \lambda q.\, (p\;p)\;q$. -/
def orVar (p q : ℕ) : LambdaTerm :=
  .lam p (.lam q (.app (.app (.var p) (.var p)) (.var q)))

/-- Parameterized Church `NOT` combinator $\lambda p.\, \lambda x.\, \lambda y.\, (p\;y)\;x$. -/
def notVar (p x y : ℕ) : LambdaTerm :=
  .lam p (.lam x (.lam y (.app (.app (.var p) (.var y)) (.var x))))

/-- Canonical Church `TRUE` term `trueVar 0 1` (`trueVal()` in `paper.tex`, line 357). -/
def trueVal : LambdaTerm :=
  trueVar 0 1

/-- Canonical Church `FALSE` term `falseVar 0 1`. -/
def falseVal : LambdaTerm :=
  falseVar 0 1

/-- Canonical Church `AND` combinator `andVar 0 1` (`andVal()` in `paper.tex`, line 357). -/
def andVal : LambdaTerm :=
  andVar 0 1

/-- Canonical Church `OR` combinator `orVar 0 1`. -/
def orVal : LambdaTerm :=
  orVar 0 1

/-- Canonical Church `NOT` combinator `notVar 0 1 2`. -/
def notVal : LambdaTerm :=
  notVar 0 1 2

/-- Predicate testing $\alpha$-equivalence to Church `TRUE` (`isTrue` in `paper.tex`, line 349). -/
def isTrue (t : LambdaTerm) : Prop :=
  AlphaEquiv t trueVal

/-- Predicate testing $\alpha$-equivalence to Church `FALSE`. -/
def isFalse (t : LambdaTerm) : Prop :=
  AlphaEquiv t falseVal

/-- Predicate testing $\alpha$-equivalence to Church `AND` (`isAND` in `paper.tex`, line 349). -/
def isAND (t : LambdaTerm) : Prop :=
  AlphaEquiv t andVal

/-- Predicate testing $\alpha$-equivalence to Church `OR`. -/
def isOR (t : LambdaTerm) : Prop :=
  AlphaEquiv t orVal

/-- Predicate testing $\alpha$-equivalence to Church `NOT`. -/
def isNOT (t : LambdaTerm) : Prop :=
  AlphaEquiv t notVal

@[simp]
theorem isTrue_iff (t : LambdaTerm) : isTrue t ↔ AlphaEquiv t trueVal := Iff.rfl

@[simp]
theorem isFalse_iff (t : LambdaTerm) : isFalse t ↔ AlphaEquiv t falseVal := Iff.rfl

/-- `trueVar x y` satisfies `isTrue` whenever `x ≠ y`. -/
theorem isTrue_trueVar {x y : ℕ} (hxy : x ≠ y) : isTrue (trueVar x y) := by
  rw [isTrue, alphaEquiv_iff_toDeBruijn_eq]
  simp [trueVar, trueVal, toDeBruijn_def, boundLookup_cons, hxy]

/-- `falseVar x y` always satisfies `isFalse` (the inner binder `y` takes precedence). -/
theorem isFalse_falseVar (x y : ℕ) : isFalse (falseVar x y) := by
  rw [isFalse, alphaEquiv_iff_toDeBruijn_eq]
  simp [falseVar, falseVal, toDeBruijn_def]

/-- `andVar p q` satisfies `isAND` whenever `p ≠ q`. -/
theorem isAND_andVar {p q : ℕ} (hpq : p ≠ q) : isAND (andVar p q) := by
  rw [isAND, alphaEquiv_iff_toDeBruijn_eq]
  simp [andVar, andVal, toDeBruijn_def, boundLookup_cons, hpq]

/-- `orVar p q` satisfies `isOR` whenever `p ≠ q`. -/
theorem isOR_orVar {p q : ℕ} (hpq : p ≠ q) : isOR (orVar p q) := by
  rw [isOR, alphaEquiv_iff_toDeBruijn_eq]
  simp [orVar, orVal, toDeBruijn_def, boundLookup_cons, hpq]

/-- `notVar p x y` satisfies `isNOT` whenever `p`, `x`, and `y` are pairwise distinct. -/
theorem isNOT_notVar {p x y : ℕ} (hpx : p ≠ x) (hpy : p ≠ y) (hxy : x ≠ y) :
    isNOT (notVar p x y) := by
  rw [isNOT, alphaEquiv_iff_toDeBruijn_eq]
  simp [notVar, notVal, toDeBruijn_def, boundLookup_cons, hpx, hpy, hxy]

/-- Church `TRUE` and Church `FALSE` are disjoint up to $\alpha$-equivalence. -/
theorem not_isFalse_of_isTrue {t : LambdaTerm} (hT : isTrue t) : ¬ isFalse t := by
  intro hF
  have hTF : AlphaEquiv trueVal falseVal := alphaEquiv_trans (alphaEquiv_symm hT) hF
  revert hTF
  decide

/-- Exact 4-step normal-order reduction trace of `((andVal trueVal) trueVal)` matching lines
361–372 of `paper.tex`. -/
theorem andTrueTrue_trace :
    let s0 := LambdaTerm.app (.app andVal trueVal) trueVal
    let help1 := LambdaTerm.lam 1 (.app (.app trueVal (.var 1)) trueVal)
    let s1 := LambdaTerm.app help1 trueVal
    let s2 := LambdaTerm.app (.app trueVal trueVal) trueVal
    let s3 := LambdaTerm.app (.lam 1 trueVal) trueVal
    normalOrderStep s0 = some s1 ∧
      normalOrderStep s1 = some s2 ∧
      normalOrderStep s2 = some s3 ∧
      normalOrderStep s3 = some trueVal ∧
      normalOrderStep trueVal = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Mechanized theorem `andTrueTrue` (`paper.tex`, lines 356–389): `((andVal trueVal) trueVal)`
halts under normal-order reduction in 4 steps and evaluates to `trueVal` (`isTrue`). -/
theorem andTrueTrue :
    let andtruetrue := LambdaTerm.app (.app andVal trueVal) trueVal
    normalOrderEndsInNSteps andtruetrue 4 ∧
      normalOrderHalts andtruetrue ∧
      normalOrder andtruetrue = trueVal ∧
      isTrue (normalOrder andtruetrue) := by
  dsimp only
  rcases andTrueTrue_trace with ⟨h0, h1, h2, h3, h4⟩
  have hEnds : normalOrderEndsInNSteps (.app (.app andVal trueVal) trueVal) 4 :=
    ⟨_, h0, _, h1, _, h2, _, h3, h4⟩
  have hEval : normalOrder (.app (.app andVal trueVal) trueVal) = trueVal := by
    rw [normalOrder_eq_of_endsInNSteps hEnds]
    simp [normalOrderAux, h0, h1, h2, h3]
  have hIsTrue : isTrue (normalOrder (.app (.app andVal trueVal) trueVal)) := by
    rw [isTrue, hEval]
    exact alphaEquiv_refl trueVal
  exact ⟨hEnds, ⟨4, hEnds⟩, hEval, hIsTrue⟩

private theorem eval_normalOrder_of_exactResult {t target : LambdaTerm} {n : ℕ}
    (hExec : (normalOrderExactResult t n).map (fun r ↦ alphaEquivAux [] [] r target) = some true) :
    normalOrderHalts t ∧ AlphaEquiv (normalOrder t) target := by
  rcases Option.map_eq_some_iff.mp hExec with ⟨res, hRes, hAlpha⟩
  rcases (normalOrderExactResult_eq_some_iff t res n).mp hRes with ⟨hEnds, hAux⟩
  refine ⟨⟨n, hEnds⟩, ?_⟩
  rw [normalOrder_eq_of_endsInNSteps hEnds, hAux]
  exact hAlpha

/-- Complete normal-order truth table for Church `AND` up to $\alpha$-equivalence: any terms
satisfying `isAND`, `isTrue`, and `isFalse` evaluate to the expected Church boolean. -/
theorem church_and_spec {op b₁ b₂ : LambdaTerm} (hOp : isAND op) :
    (isTrue b₁ → isTrue b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isTrue (normalOrder (.app (.app op b₁) b₂))) ∧
    (isTrue b₁ → isFalse b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isFalse (normalOrder (.app (.app op b₁) b₂))) ∧
    (isFalse b₁ → isTrue b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isFalse (normalOrder (.app (.app op b₁) b₂))) ∧
    (isFalse b₁ → isFalse b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isFalse (normalOrder (.app (.app op b₁) b₂))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app andVal trueVal) trueVal) (target := trueVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app andVal trueVal) trueVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app andVal trueVal) falseVal) (target := falseVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app andVal trueVal) falseVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app andVal falseVal) trueVal) (target := falseVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app andVal falseVal) trueVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app andVal falseVal) falseVal) (target := falseVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app andVal falseVal) falseVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩

/-- Complete normal-order truth table for Church `OR` up to $\alpha$-equivalence. -/
theorem church_or_spec {op b₁ b₂ : LambdaTerm} (hOp : isOR op) :
    (isTrue b₁ → isTrue b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isTrue (normalOrder (.app (.app op b₁) b₂))) ∧
    (isTrue b₁ → isFalse b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isTrue (normalOrder (.app (.app op b₁) b₂))) ∧
    (isFalse b₁ → isTrue b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isTrue (normalOrder (.app (.app op b₁) b₂))) ∧
    (isFalse b₁ → isFalse b₂ →
      normalOrderHalts (.app (.app op b₁) b₂) ∧ isFalse (normalOrder (.app (.app op b₁) b₂))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app orVal trueVal) trueVal) (target := trueVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app orVal trueVal) trueVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app orVal trueVal) falseVal) (target := trueVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app orVal trueVal) falseVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app orVal falseVal) trueVal) (target := trueVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app orVal falseVal) trueVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb₁ hb₂
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app (.app orVal falseVal) falseVal) (target := falseVal) (n := 4) rfl
    have hCongr : AlphaEquiv (.app (.app orVal falseVal) falseVal) (.app (.app op b₁) b₂) :=
      alphaEquiv_app (alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb₁))
        (alphaEquiv_symm hb₂)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩

/-- Complete normal-order truth table for Church `NOT` up to $\alpha$-equivalence. -/
theorem church_not_spec {op b : LambdaTerm} (hOp : isNOT op) :
    (isTrue b → normalOrderHalts (.app op b) ∧ isFalse (normalOrder (.app op b))) ∧
    (isFalse b → normalOrderHalts (.app op b) ∧ isTrue (normalOrder (.app op b))) := by
  refine ⟨?_, ?_⟩
  · intro hb
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app notVal trueVal) (target := falseVal) (n := 3) rfl
    have hCongr : AlphaEquiv (.app notVal trueVal) (.app op b) :=
      alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩
  · intro hb
    have hCanon := eval_normalOrder_of_exactResult
      (t := .app notVal falseVal) (target := trueVal) (n := 3) rfl
    have hCongr : AlphaEquiv (.app notVal falseVal) (.app op b) :=
      alphaEquiv_app (alphaEquiv_symm hOp) (alphaEquiv_symm hb)
    rcases alphaEquiv_normalOrder hCongr hCanon.1 with ⟨hHalts, hAlpha⟩
    exact ⟨hHalts, alphaEquiv_trans (alphaEquiv_symm hAlpha) hCanon.2⟩

end Papers.arxiv_2609_34883

end
