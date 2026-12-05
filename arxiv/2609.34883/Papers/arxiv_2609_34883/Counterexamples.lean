module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_34883.ChurchRosser
public import Papers.arxiv_2609_34883.ParityMachine

/-!
# Shared-Carrier Counterexamples and Sharp Repairs (`arXiv:2609.34883v1`, Sections 3 and 4)

Machine-checked counterexamples on the shared Turing machine and $\lambda$-calculus carriers
documenting minor inline prose-formula discrepancies in `arXiv:2609.34883v1` alongside their sharp
repaired formulations, together with an explicit witness of syntactic non-confluence without
$\alpha$-equivalence:

1. **Exact power equality vs. polynomial inequality for TM halting steps (`paper.tex`, line 249)**:
   the prose display $\exists m,\; n = |\mathrm{input}|^m$ holds on the empty input `[]` (`1 = 0^0`)
   but fails on the Figure 1 parity Turing machine for every non-empty valid unary input (`|input|
   ≥ 1`, where halting occurs uniquely at `n = |input| + 1`); the sharp repair `HaltsInPolySteps`
   (`n ≤ c * |input|^m + c`) holds across all valid inputs (`parityDTM_haltsInPolySteps`).
2. **Single-bracket vs. recursive double-bracket substitution and `allVars` freshness in
   capture-avoiding substitution (`paper.tex`, line 305 vs. lines 314 and 317–320)**:
   writing single-bracket $\lambda y'.\, ((t_1[y/y'])[x/t'])$ instead of recursive double-bracket
   $\lambda y'.\, ((t_1[y/y'])[[x/t']])$ captures inner bound variables on nested abstractions, and
   requiring $y' \notin \mathrm{free}(t) \cup \mathrm{free}(t')$ instead of
   $y' \notin \mathrm{allVars}(t) \cup \mathrm{free}(t')$ permits inner binder capture during
   $t_1[y/y']$; both are repaired by `caSubst` (`freeVars_caSubst`).
3. **Failure of naive syntactic confluence without `AlphaEquiv` (`paper.tex`, lines 394 and 401)**:
   concrete term `crDivergentTerm` reducing along two $\beta$-paths to syntactically distinct
   $\beta$-normal forms `.lam 4 (.var 1) ≠ .lam 2 (.var 1)` that are `AlphaEquiv`.

## Main declarations

* `Papers.arxiv_2609_34883.HaltsInExactPowerSteps`,
  `Papers.arxiv_2609_34883.parityDTM_haltsInExactPowerSteps_empty`,
  `Papers.arxiv_2609_34883.not_parityDTM_haltsInExactPowerSteps_of_pos`: exact-power step
  predicate, empty-input producer, and refutation on every non-empty Figure 1 input paired with
  `parityDTM_haltsInPolySteps`.
* `Papers.arxiv_2609_34883.singleBracketRenSubst`,
  `Papers.arxiv_2609_34883.singleBracketRenSubst_captures_nested`,
  `Papers.arxiv_2609_34883.freeOnly_fresh_renaming_captures_inner_binder`: shared-carrier
  counterexamples and `caSubst` repairs for line 305's inline substitution formula.
* `Papers.arxiv_2609_34883.crDivergentTerm`,
  `Papers.arxiv_2609_34883.naive_syntactic_church_rosser_counterexample`: explicit witness of
  two $\beta$-reduction paths reaching syntactically distinct, $\alpha$-equivalent normal forms.

## Source correspondence

* `paper.tex`, Section 3 (, line 249) and Section 4
  (, lines 305, 314, 317–320, 394, and 401).
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Literal exact-power step predicate $\exists m \in \mathbb{N},\; n = |\mathrm{input}|^m$ written
in the prose display of `paper.tex` (line 249). -/
def HaltsInExactPowerSteps (δd : DeterministicTransitions) (q0 : MachineControl)
    (input : List String) : Prop :=
  ∃ conf : Configuration, ∃ n m : ℕ,
    n = input.length ^ m ∧
      isConfHalted conf ∧
      isThereAClosedTransitionInNStepsForDTM δd (initialConfiguration input q0) conf n

/-- On the empty input `[]`, `parityDTM` halts in `n = 1 = 0 ^ 0` step (`m = 0`), providing a
concrete producer of `HaltsInExactPowerSteps`. -/
theorem parityDTM_haltsInExactPowerSteps_empty :
    HaltsInExactPowerSteps parityDTM q0Control [] :=
  ⟨parityHaltConfig [], 1, 0, rfl, parityHaltConfig_isHalted [],
    parityDTM_reaches_haltConfig (isInputCorrect_replicate 0)⟩

private theorem succ_ne_pow_of_pos {k : ℕ} (hk : 0 < k) (m : ℕ) :
    k + 1 ≠ k ^ m := by
  cases m with
  | zero =>
    simp only [Nat.pow_zero]
    omega
  | succ m =>
    cases m with
    | zero =>
      rw [Nat.zero_add, Nat.pow_one]
      omega
    | succ d =>
      by_cases hk1 : k = 1
      · subst hk1
        rw [Nat.one_pow]
        decide
      · have hk2 : 2 ≤ k := by omega
        have hPowPos : 1 ≤ k ^ d := Nat.one_le_pow d k hk
        have hSq : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        have hBound : 2 * k ≤ k ^ (d + 1 + 1) := by
          calc
            2 * k = 1 * (2 * k) := (Nat.one_mul _).symm
            _ ≤ k ^ d * (k * k) := Nat.mul_le_mul hPowPos hSq
            _ = k ^ (d + 1 + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        omega

/-- Shared-carrier counterexample to the literal equality $\exists m,\; n = |\mathrm{input}|^m$
(`paper.tex`, line 249): for every non-empty valid `"1"`-input, the Figure 1 linear-time parity
Turing machine halts uniquely at `n = |input| + 1` steps, which never equals `|input| ^ m` for any
`m : ℕ` (whereas `parityDTM_haltsInPolySteps` holds under `HaltsInPolySteps`). -/
theorem not_parityDTM_haltsInExactPowerSteps_of_pos {input : List String}
    (hValid : isInputCorrect input) (hPos : 0 < input.length) :
    ¬ HaltsInExactPowerSteps parityDTM q0Control input := by
  rintro ⟨conf, n, m, hPow, hHalt, hSteps⟩
  obtain ⟨rfl, _⟩ := parityDTM_halts_in_exact_steps hValid hSteps hHalt
  exact succ_ne_pow_of_pos hPos m hPow

/-- Concrete specialization on `input = ["1"]`: `parityDTM` halts in 2 steps (`HaltsInPolySteps`
holds), while `HaltsInExactPowerSteps parityDTM q0Control ["1"]` is false. -/
theorem parityDTM_single_one_not_exactPower :
    HaltsInPolySteps parityDTM q0Control isInputCorrect ∧
      ¬ HaltsInExactPowerSteps parityDTM q0Control ["1"] :=
  ⟨parityDTM_haltsInPolySteps,
    not_parityDTM_haltsInExactPowerSteps_of_pos (isInputCorrect_replicate 1) (by decide)⟩

/-- Literal single-bracket outer step $\lambda y'.\, ((t_1[y/y'])[x/t'])$ as printed on line 305 of
`paper.tex` (contrasted with the recursive double-bracket step $\lambda y'.\, ((t_1[y/y'])[[x/t']])$
described on line 314 and implemented by `caSubst`). -/
def singleBracketRenSubst (y' y : ℕ) (body : LambdaTerm) (x : ℕ)
    (t' : LambdaTerm) : LambdaTerm :=
  .lam y' (rawSubst (rawSubst body y (.var y')) x t')

/-- Shared-carrier counterexample showing why the outer substitution on line 305 of `paper.tex`
must be recursive capture-avoiding `[[x/t']]` (`caSubst`, line 314) rather than single-bracket
capturing `[x/t']` (`rawSubst`): on $t = \lambda 1.\, \lambda 2.\, 0$ and $t' = 1\;2$ at $x = 0$,
`singleBracketRenSubst` captures free variable `2`, whereas `caSubst` preserves `{1, 2}` free. -/
theorem singleBracketRenSubst_captures_nested :
    let body := LambdaTerm.lam 2 (.var 0)
    let t := LambdaTerm.lam 1 body
    let t' := LambdaTerm.app (.var 1) (.var 2)
    let y' := freshVar (defaultSubstIds t 0 t')
    (1 : ℕ) ≠ 0 ∧
      1 ∈ t'.freeVars ∧
      2 ∈ t'.freeVars ∧
      0 ∈ t.freeVars ∧
      y' ∉ t.allVars ∧
      y' ∉ t'.allVars ∧
      2 ∉ (singleBracketRenSubst y' 1 body 0 t').freeVars ∧
      2 ∈ (caSubst t 0 t').freeVars ∧
      ¬ AlphaEquiv (singleBracketRenSubst y' 1 body 0 t') (caSubst t 0 t') := by
  decide

/-- Shared-carrier counterexample showing why freshness of $y'$ (`paper.tex`, lines 305 and
317–320) must exclude `allVars t` (including `boundVars t`) rather than only `freeVars t`: on
$t = \lambda 1.\, \lambda 2.\, 1$ (Church `TRUE`) and $t' = 1$, identifier $y' = 2$ is free in
neither $t$ nor $t'$, yet $\lambda 2.\, ((\lambda 2.\, 1)[1/2]) = \lambda 2.\, \lambda 2.\, 2$ is
Church `FALSE`, whereas `freshVar (defaultSubstIds t 0 t')` preserves `AlphaEquiv`. -/
theorem freeOnly_fresh_renaming_captures_inner_binder :
    let body := LambdaTerm.lam 2 (.var 1)
    let t := LambdaTerm.lam 1 body
    let t' := LambdaTerm.var 1
    let yFresh := freshVar (defaultSubstIds t 0 t')
    2 ∉ t.freeVars ∧
      2 ∉ t'.freeVars ∧
      isTrue t ∧
      isFalse (.lam 2 (rawSubst body 1 (.var 2))) ∧
      ¬ AlphaEquiv (.lam 2 (rawSubst body 1 (.var 2))) t ∧
      AlphaEquiv (.lam yFresh (rawSubst body 1 (.var yFresh))) t := by
  simp only [isTrue_iff, isFalse_iff]
  decide

/-- Concrete $\lambda$-term $(\lambda 0.\, (\lambda 3.\, \lambda 1.\, 0)\;2)\;1$ whose outer-first
and inner-first $\beta$-reduction sequences terminate at syntactically distinct $\alpha$-equivalent
normal forms (`paper.tex`, lines 394 and 401). -/
def crDivergentTerm : LambdaTerm :=
  .app (.lam 0 (.app (.lam 3 (.lam 1 (.var 0))) (.var 2))) (.var 1)

/-- Explicit witness confirming `paper.tex` (lines 394 and 401): `crDivergentTerm` $\beta$-reduces
to two normal forms `n₁ = .lam 4 (.var 1)` and `n₂ = .lam 2 (.var 1)` with `n₁ ≠ n₂` (so no common
syntactic reduct `t₃` with `BetaStar n₁ t₃ ∧ BetaStar n₂ t₃` exists), while `AlphaEquiv n₁ n₂`
holds. -/
theorem naive_syntactic_church_rosser_counterexample :
    let n₁ := LambdaTerm.lam 4 (.var 1)
    let n₂ := LambdaTerm.lam 2 (.var 1)
    BetaStar crDivergentTerm n₁ ∧
      BetaStar crDivergentTerm n₂ ∧
      numRedexes n₁ = 0 ∧
      numRedexes n₂ = 0 ∧
      n₁ ≠ n₂ ∧
      (¬ ∃ t₃ : LambdaTerm, BetaStar n₁ t₃ ∧ BetaStar n₂ t₃) ∧
      AlphaEquiv n₁ n₂ := by
  dsimp only
  have hOut1 :
      BetaStep crDivergentTerm (.app (.lam 3 (.lam 4 (.var 1))) (.var 2)) := by
    rw [betaStep_iff_exists_betaReductionStep]
    exact ⟨0, by decide, rfl⟩
  have hOut2 :
      BetaStep (.app (.lam 3 (.lam 4 (.var 1))) (.var 2)) (.lam 4 (.var 1)) := by
    rw [betaStep_iff_exists_betaReductionStep]
    exact ⟨0, by decide, rfl⟩
  have hIn1 :
      BetaStep crDivergentTerm (.app (.lam 0 (.lam 1 (.var 0))) (.var 1)) := by
    rw [betaStep_iff_exists_betaReductionStep]
    exact ⟨1, by decide, rfl⟩
  have hIn2 :
      BetaStep (.app (.lam 0 (.lam 1 (.var 0))) (.var 1)) (.lam 2 (.var 1)) := by
    rw [betaStep_iff_exists_betaReductionStep]
    exact ⟨0, by decide, rfl⟩
  have hStar₁ : BetaStar crDivergentTerm (.lam 4 (.var 1)) :=
    Relation.ReflTransGen.head hOut1 (Relation.ReflTransGen.single hOut2)
  have hStar₂ : BetaStar crDivergentTerm (.lam 2 (.var 1)) :=
    Relation.ReflTransGen.head hIn1 (Relation.ReflTransGen.single hIn2)
  have hNoJoin : ¬ ∃ t₃ : LambdaTerm,
      BetaStar (.lam 4 (.var 1)) t₃ ∧ BetaStar (.lam 2 (.var 1)) t₃ := by
    rintro ⟨t₃, hs₁, hs₂⟩
    have h₁ : t₃ = .lam 4 (.var 1) := eq_of_betaStar_of_numRedexes_eq_zero rfl hs₁
    have h₂ : t₃ = .lam 2 (.var 1) := eq_of_betaStar_of_numRedexes_eq_zero rfl hs₂
    have hEq : LambdaTerm.lam 4 (.var 1) = .lam 2 (.var 1) := h₁.symm.trans h₂
    revert hEq
    decide
  exact ⟨hStar₁, hStar₂, rfl, rfl, by decide, hNoJoin, by decide⟩

end Papers.arxiv_2609_34883

end
