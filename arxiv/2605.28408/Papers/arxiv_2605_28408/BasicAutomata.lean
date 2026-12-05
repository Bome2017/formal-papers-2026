module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.AutomataConstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basic Predicate Automata and `lemma_for_basic_automata` in $\mathsf{T}_k$

This module formalizes the five deterministic finite automata $A_0$, $A_S$, $A_+$, $A_{V_k}$, and
$A_{\le}$ (Kovalyov `arXiv:2605.28408`, Section 3), proves trailing-zero invariance for all five,
and establishes `lemma_for_basic_automata` inside $\mathsf{T}_{k,\mathrm{ind}}$ and $\mathsf{T}_k$
(with the repaired $A_{V_k}$ positivity guard `0 < x|_d` in part (iv)).

## Main declarations

- DFAs and trailing-zero invariance: `dfaZero`, `dfaSucc`, `dfaAdd`, `dfaVp`, `dfaLe`,
  `isTrailingZeroInvariant_dfaZero` .. `isTrailingZeroInvariant_dfaLe`.
- `lemma_for_basic_automata` (semantic & syntactic): `mWRun_dfa_step_iff`,
  `mWRun_dfaZero_q0_iff`, `mWRun_dfaSucc_iff`, `mWRun_dfaAdd_iff`, `mWRun_dfaVp_iff`,
  `mWRun_dfaLe_iff`, `basicAutoPart1Formula` .. `basicAutoPart5Formula`,
  `basicAutoPart1Sentence` .. `basicAutoPart5Sentence`, `basicAutomataSentence`,
  `lemma_for_basic_automata_ind`, `lemma_for_basic_automata`.

## Source correspondence

- `paper__1_.tex`: Section 3 (TikZ automata $A_0$, $A_S$, $A_+$,
  $A_{V_k}$, $A_{\le}$ and `lemma_for_basic_automata`) and Appendix B.

## Formalization Notes

- Erratum 1 (`lemma_for_basic_automata`(iv)): missing guard `0 < x|_d` fails at
  `(x, y, d) = (0, 0, 1)` in `(ℕ, natStructure k)` for all `k ≥ 2`; formalized with `0 < x|_d`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

private noncomputable abbrev basic2VarBody (k : ℕ) {Q : Type} [Fintype Q]
    (A : DFA (Fin 2 → Fin k) Q) (q0 q1 : Q)
    (φ0 φ1 : L_BA.BoundedFormula Empty 5) : L_BA.BoundedFormula Empty 3 :=
  bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
    (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (3 : Fin 5))) ⊓
      restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (4 : Fin 5))) ⊓
      ((φ0 ⇔ wFormulaApp k (DFA.toFA A) q0
          ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
          (Term.var (.inr (2 : Fin 5)))) ⊓
        (φ1 ⇔ wFormulaApp k (DFA.toFA A) q1
          ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
          (Term.var (.inr (2 : Fin 5)))))))

private lemma hilbertProves_sentence_of_forall_models {T : L_BA.Theory} {σ : L_BA.Sentence}
    (h : ∀ (M : Type) [L_BA.Structure M] [Nonempty M] [M ⊨ T], M ⊨ σ) :
    T.HilbertProves σ := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  exact h M

/-! ### 1. Five Explicit Paper DFAs and Trailing-Zero Invariance -/

section BasicDFAs

/-- Explicit 2-state DFA `A_0` recognizing `x = 0` in base `k` (`0 = q_0`, `1 = q_sink`). -/
def dfaZero (k : ℕ) : DFA (Fin 1 → Fin k) (Fin 2) where
  step q a := match q with | 0 => if (a 0).val = 0 then 0 else 1 | 1 => 1
  start := 0
  accept := {0}

theorem dfaZero_def (k : ℕ) : dfaZero k =
    ⟨fun q a ↦ match q with | 0 => if (a 0).val = 0 then 0 else 1 | 1 => 1, 0, {0}⟩ := rfl
@[simp, grind =] theorem dfaZero_start (k : ℕ) : (dfaZero k).start = 0 := rfl
@[simp, grind =] theorem dfaZero_accept (k : ℕ) : (dfaZero k).accept = {0} := rfl
@[simp, grind =] theorem dfaZero_step_0 (k : ℕ) (a : Fin 1 → Fin k) :
    (dfaZero k).step 0 a = if (a 0).val = 0 then 0 else 1 := rfl
@[simp, grind =] theorem dfaZero_step_1 (k : ℕ) (a : Fin 1 → Fin k) :
    (dfaZero k).step 1 a = 1 := rfl

/-- `dfaZero k` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaZero (k : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k 1 (dfaZero k) := by
  rw [isTrailingZeroInvariant_iff]; intro q; fin_cases q <;> simp

/-- Explicit 3-state DFA `A_S` recognizing `S(x) = y` in base `k`
(`0 = q_0` carry 1, `1 = q_1` carry 0, `2 = q_sink`). -/
def dfaSucc (k : ℕ) : DFA (Fin 2 → Fin k) (Fin 3) where
  step q a := match q with
    | 0 => if (a 0).val + 1 = k ∧ (a 1).val = 0 then 0
      else if (a 0).val + 1 = (a 1).val then 1 else 2
    | 1 => if (a 0).val = (a 1).val then 1 else 2 | 2 => 2
  start := 0
  accept := {1}

theorem dfaSucc_def (k : ℕ) : dfaSucc k = ⟨fun q a ↦ match q with
    | 0 => if (a 0).val + 1 = k ∧ (a 1).val = 0 then 0
      else if (a 0).val + 1 = (a 1).val then 1 else 2
    | 1 => if (a 0).val = (a 1).val then 1 else 2 | 2 => 2, 0, {1}⟩ := rfl
@[simp, grind =] theorem dfaSucc_start (k : ℕ) : (dfaSucc k).start = 0 := rfl
@[simp, grind =] theorem dfaSucc_accept (k : ℕ) : (dfaSucc k).accept = {1} := rfl
@[simp, grind =] theorem dfaSucc_step_0 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaSucc k).step 0 a = if (a 0).val + 1 = k ∧ (a 1).val = 0 then 0
      else if (a 0).val + 1 = (a 1).val then 1 else 2 := rfl
@[simp, grind =] theorem dfaSucc_step_1 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaSucc k).step 1 a = if (a 0).val = (a 1).val then 1 else 2 := rfl
@[simp, grind =] theorem dfaSucc_step_2 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaSucc k).step 2 a = 2 := rfl

/-- `dfaSucc k` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaSucc (k : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k 2 (dfaSucc k) := by
  rw [isTrailingZeroInvariant_iff]; intro q; fin_cases q <;> dsimp [dfaSucc]
  · simp only [Set.mem_singleton_iff]; split_ifs <;> decide
  · simp only [Set.mem_singleton_iff]
  · decide

/-- Explicit 3-state DFA `A_+` recognizing `x + y = z` in base `k`
(`0 = q_0` carry 0, `1 = q_1` carry 1, `2 = q_sink`). -/
def dfaAdd (k : ℕ) : DFA (Fin 3 → Fin k) (Fin 3) where
  step q a := match q with
    | 0 => if (a 0).val + (a 1).val = (a 2).val then 0
      else if (a 0).val + (a 1).val = (a 2).val + k then 1 else 2
    | 1 => if (a 0).val + (a 1).val + 1 = (a 2).val then 0
      else if (a 0).val + (a 1).val + 1 = (a 2).val + k then 1 else 2 | 2 => 2
  start := 0
  accept := {0}

theorem dfaAdd_def (k : ℕ) : dfaAdd k = ⟨fun q a ↦ match q with
    | 0 => if (a 0).val + (a 1).val = (a 2).val then 0
      else if (a 0).val + (a 1).val = (a 2).val + k then 1 else 2
    | 1 => if (a 0).val + (a 1).val + 1 = (a 2).val then 0
      else if (a 0).val + (a 1).val + 1 = (a 2).val + k then 1 else 2 | 2 => 2, 0, {0}⟩ := rfl
@[simp, grind =] theorem dfaAdd_start (k : ℕ) : (dfaAdd k).start = 0 := rfl
@[simp, grind =] theorem dfaAdd_accept (k : ℕ) : (dfaAdd k).accept = {0} := rfl
@[simp, grind =] theorem dfaAdd_step_0 (k : ℕ) (a : Fin 3 → Fin k) :
    (dfaAdd k).step 0 a = if (a 0).val + (a 1).val = (a 2).val then 0
      else if (a 0).val + (a 1).val = (a 2).val + k then 1 else 2 := rfl
@[simp, grind =] theorem dfaAdd_step_1 (k : ℕ) (a : Fin 3 → Fin k) :
    (dfaAdd k).step 1 a = if (a 0).val + (a 1).val + 1 = (a 2).val then 0
      else if (a 0).val + (a 1).val + 1 = (a 2).val + k then 1 else 2 := rfl
@[simp, grind =] theorem dfaAdd_step_2 (k : ℕ) (a : Fin 3 → Fin k) : (dfaAdd k).step 2 a = 2 := rfl

/-- `dfaAdd k` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaAdd (k : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k 3 (dfaAdd k) := by
  rw [isTrailingZeroInvariant_iff]; intro q; fin_cases q <;> dsimp [dfaAdd]
  · rfl
  · simp only [zero_add, one_ne_zero, Set.mem_singleton_iff]; split_ifs <;> decide
  · decide

/-- Explicit 3-state DFA `A_{V_k}` recognizing `V_k(x) = y` in base `k`
(`0 = q_0`, `1 = q_1`, `2 = q_sink`). -/
def dfaVp (k : ℕ) : DFA (Fin 2 → Fin k) (Fin 3) where
  step q a := match q with
    | 0 => if (a 0).val = 0 ∧ (a 1).val = 0 then 0
      else if (a 0).val ≠ 0 ∧ (a 1).val = 1 then 1 else 2
    | 1 => if (a 1).val = 0 then 1 else 2 | 2 => 2
  start := 0
  accept := {0, 1}

theorem dfaVp_def (k : ℕ) : dfaVp k = ⟨fun q a ↦ match q with
    | 0 => if (a 0).val = 0 ∧ (a 1).val = 0 then 0
      else if (a 0).val ≠ 0 ∧ (a 1).val = 1 then 1 else 2
    | 1 => if (a 1).val = 0 then 1 else 2 | 2 => 2, 0, {0, 1}⟩ := rfl
@[simp, grind =] theorem dfaVp_start (k : ℕ) : (dfaVp k).start = 0 := rfl
@[simp, grind =] theorem dfaVp_accept (k : ℕ) : (dfaVp k).accept = {0, 1} := rfl
@[simp, grind =] theorem dfaVp_step_0 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaVp k).step 0 a = if (a 0).val = 0 ∧ (a 1).val = 0 then 0
      else if (a 0).val ≠ 0 ∧ (a 1).val = 1 then 1 else 2 := rfl
@[simp, grind =] theorem dfaVp_step_1 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaVp k).step 1 a = if (a 1).val = 0 then 1 else 2 := rfl
@[simp, grind =] theorem dfaVp_step_2 (k : ℕ) (a : Fin 2 → Fin k) : (dfaVp k).step 2 a = 2 := rfl

/-- `dfaVp k` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaVp (k : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k 2 (dfaVp k) := by
  rw [isTrailingZeroInvariant_iff]; intro q; fin_cases q <;> simp

/-- Explicit 2-state DFA `A_≤` recognizing `x ≤ y` in base `k`
(`0 = q_0` (`≤`), `1 = q_1` (`>`)). -/
def dfaLe (k : ℕ) : DFA (Fin 2 → Fin k) (Fin 2) where
  step q a := match q with
    | 0 => if (a 0).val ≤ (a 1).val then 0 else 1
    | 1 => if (a 1).val ≤ (a 0).val then 1 else 0
  start := 0
  accept := {0}

theorem dfaLe_def (k : ℕ) : dfaLe k = ⟨fun q a ↦ match q with
    | 0 => if (a 0).val ≤ (a 1).val then 0 else 1
    | 1 => if (a 1).val ≤ (a 0).val then 1 else 0, 0, {0}⟩ := rfl
@[simp, grind =] theorem dfaLe_start (k : ℕ) : (dfaLe k).start = 0 := rfl
@[simp, grind =] theorem dfaLe_accept (k : ℕ) : (dfaLe k).accept = {0} := rfl
@[simp, grind =] theorem dfaLe_step_0 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaLe k).step 0 a = if (a 0).val ≤ (a 1).val then 0 else 1 := rfl
@[simp, grind =] theorem dfaLe_step_1 (k : ℕ) (a : Fin 2 → Fin k) :
    (dfaLe k).step 1 a = if (a 1).val ≤ (a 0).val then 1 else 0 := rfl

/-- `dfaLe k` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaLe (k : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k 2 (dfaLe k) := by
  rw [isTrailingZeroInvariant_iff]; intro q; fin_cases q <;> simp

end BasicDFAs

/-! ### 2. Semantic and Syntactic `lemma_for_basic_automata` -/

section BasicAutomataFormulas

private lemma isDelta0_basic2Var {k : ℕ} {Q : Type} [Fintype Q] (A : DFA (Fin 2 → Fin k) Q)
    (q0 q1 : Q) {φ₀ φ₁ : L_BA.BoundedFormula Empty 5} (h0 : IsDelta0 φ₀) (h1 : IsDelta0 φ₁) :
    IsDelta0 (basic2VarBody k A q0 q1 φ₀ φ₁) :=
  isDelta0_bdExLt' _ (isDelta0_bdExLt' _ (isDelta0_inf
    (isDelta0_inf (isDelta0_restrictEq _ _ _) (isDelta0_restrictEq _ _ _)) (isDelta0_inf
      (isDelta0_iff_connective h0 (isDelta0_wFormulaApp _ _ _ _ _))
      (isDelta0_iff_connective h1 (isDelta0_wFormulaApp _ _ _ _ _)))))

/-- Body of `lemma_for_basic_automata`(i): `x|_d = 0 ↔ W_{A_0, q_0}(x, d)`. -/
noncomputable def basicAutoPart1Body (k : ℕ) : L_BA.BoundedFormula Empty 2 :=
  restrictEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) termZero ⇔
    wFormula k 1 (DFA.toFA (dfaZero k)) 0
/-- Guarded `P_k(d)` formula for `lemma_for_basic_automata`(i). -/
noncomputable def basicAutoPart1Formula (k : ℕ) : L_BA.BoundedFormula Empty 2 :=
  pkFormula (Term.var (.inr (1 : Fin 2))) ⟹ basicAutoPart1Body k
/-- Universal sentence for `lemma_for_basic_automata`(i). -/
noncomputable def basicAutoPart1Sentence (k : ℕ) : L_BA.Sentence := (basicAutoPart1Formula k).alls

theorem basicAutoPart1Body_def (k : ℕ) : basicAutoPart1Body k =
    (restrictEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) termZero ⇔
      wFormula k 1 (DFA.toFA (dfaZero k)) 0) := rfl
theorem isDelta0_basicAutoPart1Body (k : ℕ) : IsDelta0 (basicAutoPart1Body k) :=
  isDelta0_iff_connective (isDelta0_restrictEq _ _ _) (isDelta0_wFormula _ _ _ _)
theorem basicAutoPart1Formula_def (k : ℕ) :
    basicAutoPart1Formula k =
      (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹ basicAutoPart1Body k) := rfl
theorem isDelta0_basicAutoPart1Formula (k : ℕ) : IsDelta0 (basicAutoPart1Formula k) :=
  isDelta0_imp (isDelta0_pkFormula _) (isDelta0_basicAutoPart1Body k)
theorem basicAutoPart1Sentence_def (k : ℕ) :
    basicAutoPart1Sentence k = (basicAutoPart1Formula k).alls := rfl

/-- Body of `lemma_for_basic_automata`(ii) for `A_S` using `x|_d, y|_d < d`. -/
noncomputable def basicAutoPart2Body (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
    (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (3 : Fin 5))) ⊓
      restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (4 : Fin 5))) ⊓
      (((termSucc (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (2 : Fin 5)) ⊓
          (Term.var (.inr (4 : Fin 5)) =' termZero)) ⇔
          wFormulaApp k (DFA.toFA (dfaSucc k)) 0
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))) ⊓
        ((termSucc (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (4 : Fin 5))) ⇔
          wFormulaApp k (DFA.toFA (dfaSucc k)) 1
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))))))
/-- Guarded `P_k(d)` formula for `lemma_for_basic_automata`(ii). -/
noncomputable def basicAutoPart2Formula (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart2Body k
/-- Universal sentence for `lemma_for_basic_automata`(ii). -/
noncomputable def basicAutoPart2Sentence (k : ℕ) : L_BA.Sentence := (basicAutoPart2Formula k).alls

theorem basicAutoPart2Body_def (k : ℕ) : basicAutoPart2Body k =
    bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
      (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (3 : Fin 5))) ⊓
        restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (4 : Fin 5))) ⊓
        (((termSucc (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (2 : Fin 5)) ⊓
            (Term.var (.inr (4 : Fin 5)) =' termZero)) ⇔
            wFormulaApp k (DFA.toFA (dfaSucc k)) 0
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5)))) ⊓
          ((termSucc (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (4 : Fin 5))) ⇔
            wFormulaApp k (DFA.toFA (dfaSucc k)) 1
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5))))))) := rfl
theorem isDelta0_basicAutoPart2Body (k : ℕ) : IsDelta0 (basicAutoPart2Body k) :=
  isDelta0_basic2Var (dfaSucc k) 0 1 (isDelta0_inf (isDelta0_equal _ _) (isDelta0_equal _ _))
    (isDelta0_equal _ _)
theorem basicAutoPart2Formula_def (k : ℕ) :
    basicAutoPart2Formula k =
      (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart2Body k) := rfl
theorem isDelta0_basicAutoPart2Formula (k : ℕ) : IsDelta0 (basicAutoPart2Formula k) :=
  isDelta0_imp (isDelta0_pkFormula _) (isDelta0_basicAutoPart2Body k)
theorem basicAutoPart2Sentence_def (k : ℕ) :
    basicAutoPart2Sentence k = (basicAutoPart2Formula k).alls := rfl

/-- Body of `lemma_for_basic_automata`(iii) for `A_+` using `x|_d, y|_d, z|_d < d`. -/
noncomputable def basicAutoPart3Body (k : ℕ) : L_BA.BoundedFormula Empty 4 :=
  bdExLt' (Term.var (.inr (3 : Fin 4)))
    (bdExLt' (Term.var (.inr (3 : Fin 5))) (bdExLt' (Term.var (.inr (3 : Fin 6)))
      (restrictEq (Term.var (.inr (0 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
          (Term.var (.inr (4 : Fin 7))) ⊓
        restrictEq (Term.var (.inr (1 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
          (Term.var (.inr (5 : Fin 7))) ⊓
        restrictEq (Term.var (.inr (2 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
          (Term.var (.inr (6 : Fin 7))) ⊓
        (((termAdd (Term.var (.inr (4 : Fin 7))) (Term.var (.inr (5 : Fin 7))) ='
            Term.var (.inr (6 : Fin 7))) ⇔
            wFormulaApp k (DFA.toFA (dfaAdd k)) 0
              ![Term.var (.inr (0 : Fin 7)), Term.var (.inr (1 : Fin 7)),
                Term.var (.inr (2 : Fin 7))]
              (Term.var (.inr (3 : Fin 7)))) ⊓
          ((termAdd (Term.var (.inr (4 : Fin 7))) (Term.var (.inr (5 : Fin 7))) ='
            termAdd (Term.var (.inr (6 : Fin 7))) (Term.var (.inr (3 : Fin 7)))) ⇔
            wFormulaApp k (DFA.toFA (dfaAdd k)) 1
              ![Term.var (.inr (0 : Fin 7)), Term.var (.inr (1 : Fin 7)),
                Term.var (.inr (2 : Fin 7))]
              (Term.var (.inr (3 : Fin 7))))))))
/-- Guarded `P_k(d)` formula for `lemma_for_basic_automata`(iii). -/
noncomputable def basicAutoPart3Formula (k : ℕ) : L_BA.BoundedFormula Empty 4 :=
  pkFormula (Term.var (.inr (3 : Fin 4))) ⟹ basicAutoPart3Body k
/-- Universal sentence for `lemma_for_basic_automata`(iii). -/
noncomputable def basicAutoPart3Sentence (k : ℕ) : L_BA.Sentence := (basicAutoPart3Formula k).alls

theorem basicAutoPart3Body_def (k : ℕ) : basicAutoPart3Body k =
    bdExLt' (Term.var (.inr (3 : Fin 4)))
      (bdExLt' (Term.var (.inr (3 : Fin 5))) (bdExLt' (Term.var (.inr (3 : Fin 6)))
        (restrictEq (Term.var (.inr (0 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
            (Term.var (.inr (4 : Fin 7))) ⊓
          restrictEq (Term.var (.inr (1 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
            (Term.var (.inr (5 : Fin 7))) ⊓
          restrictEq (Term.var (.inr (2 : Fin 7))) (Term.var (.inr (3 : Fin 7)))
            (Term.var (.inr (6 : Fin 7))) ⊓
          (((termAdd (Term.var (.inr (4 : Fin 7))) (Term.var (.inr (5 : Fin 7))) ='
              Term.var (.inr (6 : Fin 7))) ⇔
              wFormulaApp k (DFA.toFA (dfaAdd k)) 0
                ![Term.var (.inr (0 : Fin 7)), Term.var (.inr (1 : Fin 7)),
                  Term.var (.inr (2 : Fin 7))]
                (Term.var (.inr (3 : Fin 7)))) ⊓
            ((termAdd (Term.var (.inr (4 : Fin 7))) (Term.var (.inr (5 : Fin 7))) ='
              termAdd (Term.var (.inr (6 : Fin 7))) (Term.var (.inr (3 : Fin 7)))) ⇔
              wFormulaApp k (DFA.toFA (dfaAdd k)) 1
                ![Term.var (.inr (0 : Fin 7)), Term.var (.inr (1 : Fin 7)),
                  Term.var (.inr (2 : Fin 7))]
                (Term.var (.inr (3 : Fin 7)))))))) := rfl
theorem isDelta0_basicAutoPart3Body (k : ℕ) : IsDelta0 (basicAutoPart3Body k) :=
  isDelta0_bdExLt' _ (isDelta0_bdExLt' _ (isDelta0_bdExLt' _ (isDelta0_inf
    (isDelta0_inf (isDelta0_inf (isDelta0_restrictEq _ _ _) (isDelta0_restrictEq _ _ _))
      (isDelta0_restrictEq _ _ _))
    (isDelta0_inf (isDelta0_iff_connective (isDelta0_equal _ _) (isDelta0_wFormulaApp _ _ _ _ _))
      (isDelta0_iff_connective (isDelta0_equal _ _) (isDelta0_wFormulaApp _ _ _ _ _))))))
theorem basicAutoPart3Formula_def (k : ℕ) :
    basicAutoPart3Formula k =
      (pkFormula (Term.var (.inr (3 : Fin 4))) ⟹ basicAutoPart3Body k) := rfl
theorem isDelta0_basicAutoPart3Formula (k : ℕ) : IsDelta0 (basicAutoPart3Formula k) :=
  isDelta0_imp (isDelta0_pkFormula _) (isDelta0_basicAutoPart3Body k)
theorem basicAutoPart3Sentence_def (k : ℕ) :
    basicAutoPart3Sentence k = (basicAutoPart3Formula k).alls := rfl

/-- Repaired body of `lemma_for_basic_automata`(iv) for `A_{V_k}` with positivity guard `0 < x|_d`.
-/
noncomputable def basicAutoPart4Body (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
    (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (3 : Fin 5))) ⊓
      restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (4 : Fin 5))) ⊓
      ((((Term.var (.inr (3 : Fin 5)) =' termZero) ⊓
          (Term.var (.inr (4 : Fin 5)) =' termZero)) ⇔
          wFormulaApp k (DFA.toFA (dfaVp k)) 0
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))) ⊓
        ((termZero.lt (Term.var (.inr (3 : Fin 5))) ⊓
          (termVp (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (4 : Fin 5)))) ⇔
          wFormulaApp k (DFA.toFA (dfaVp k)) 1
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))))))
/-- Repaired guarded `P_k(d)` formula for `lemma_for_basic_automata`(iv). -/
noncomputable def basicAutoPart4Formula (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart4Body k
/-- Repaired universal sentence for `lemma_for_basic_automata`(iv). -/
noncomputable def basicAutoPart4Sentence (k : ℕ) : L_BA.Sentence := (basicAutoPart4Formula k).alls

theorem basicAutoPart4Body_def (k : ℕ) : basicAutoPart4Body k =
    bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
      (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (3 : Fin 5))) ⊓
        restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (4 : Fin 5))) ⊓
        ((((Term.var (.inr (3 : Fin 5)) =' termZero) ⊓
            (Term.var (.inr (4 : Fin 5)) =' termZero)) ⇔
            wFormulaApp k (DFA.toFA (dfaVp k)) 0
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5)))) ⊓
          ((termZero.lt (Term.var (.inr (3 : Fin 5))) ⊓
            (termVp (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (4 : Fin 5)))) ⇔
            wFormulaApp k (DFA.toFA (dfaVp k)) 1
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5))))))) := rfl
theorem isDelta0_basicAutoPart4Body (k : ℕ) : IsDelta0 (basicAutoPart4Body k) :=
  isDelta0_basic2Var (dfaVp k) 0 1 (isDelta0_inf (isDelta0_equal _ _) (isDelta0_equal _ _))
    (isDelta0_inf (isDelta0_lt _ _) (isDelta0_equal _ _))
theorem basicAutoPart4Formula_def (k : ℕ) :
    basicAutoPart4Formula k =
      (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart4Body k) := rfl
theorem isDelta0_basicAutoPart4Formula (k : ℕ) : IsDelta0 (basicAutoPart4Formula k) :=
  isDelta0_imp (isDelta0_pkFormula _) (isDelta0_basicAutoPart4Body k)
theorem basicAutoPart4Sentence_def (k : ℕ) :
    basicAutoPart4Sentence k = (basicAutoPart4Formula k).alls := rfl

/-- Body of `lemma_for_basic_automata`(v) for `A_≤` using `x|_d, y|_d < d`. -/
noncomputable def basicAutoPart5Body (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
    (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (3 : Fin 5))) ⊓
      restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
        (Term.var (.inr (4 : Fin 5))) ⊓
      ((((Term.var (.inr (3 : Fin 5))).le (Term.var (.inr (4 : Fin 5)))) ⇔
          wFormulaApp k (DFA.toFA (dfaLe k)) 0
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))) ⊓
        (((Term.var (.inr (4 : Fin 5))).lt (Term.var (.inr (3 : Fin 5)))) ⇔
          wFormulaApp k (DFA.toFA (dfaLe k)) 1
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5)))))))
/-- Guarded `P_k(d)` formula for `lemma_for_basic_automata`(v). -/
noncomputable def basicAutoPart5Formula (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart5Body k
/-- Universal sentence for `lemma_for_basic_automata`(v). -/
noncomputable def basicAutoPart5Sentence (k : ℕ) : L_BA.Sentence := (basicAutoPart5Formula k).alls

theorem basicAutoPart5Body_def (k : ℕ) : basicAutoPart5Body k =
    bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
      (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (3 : Fin 5))) ⊓
        restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (4 : Fin 5))) ⊓
        ((((Term.var (.inr (3 : Fin 5))).le (Term.var (.inr (4 : Fin 5)))) ⇔
            wFormulaApp k (DFA.toFA (dfaLe k)) 0
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5)))) ⊓
          (((Term.var (.inr (4 : Fin 5))).lt (Term.var (.inr (3 : Fin 5)))) ⇔
            wFormulaApp k (DFA.toFA (dfaLe k)) 1
              ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
              (Term.var (.inr (2 : Fin 5))))))) := rfl
theorem isDelta0_basicAutoPart5Body (k : ℕ) : IsDelta0 (basicAutoPart5Body k) :=
  isDelta0_basic2Var (dfaLe k) 0 1 (isDelta0_le _ _) (isDelta0_lt _ _)
theorem basicAutoPart5Formula_def (k : ℕ) :
    basicAutoPart5Formula k =
      (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ basicAutoPart5Body k) := rfl
theorem isDelta0_basicAutoPart5Formula (k : ℕ) : IsDelta0 (basicAutoPart5Formula k) :=
  isDelta0_imp (isDelta0_pkFormula _) (isDelta0_basicAutoPart5Body k)
theorem basicAutoPart5Sentence_def (k : ℕ) :
    basicAutoPart5Sentence k = (basicAutoPart5Formula k).alls := rfl

/-- Conjunction of all five repaired statements of `lemma_for_basic_automata`. -/
noncomputable def basicAutomataSentence (k : ℕ) : L_BA.Sentence :=
  basicAutoPart1Sentence k ⊓ basicAutoPart2Sentence k ⊓ basicAutoPart3Sentence k ⊓
    basicAutoPart4Sentence k ⊓ basicAutoPart5Sentence k
theorem basicAutomataSentence_def (k : ℕ) : basicAutomataSentence k = (basicAutoPart1Sentence k ⊓
    basicAutoPart2Sentence k ⊓ basicAutoPart3Sentence k ⊓
    basicAutoPart4Sentence k ⊓ basicAutoPart5Sentence k) := rfl

end BasicAutomataFormulas

section BasicAutomataSemantic

private lemma exists_fin3 {P : Fin 3 → Prop} : (∃ q : Fin 3, P q) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨q, h⟩ ↦ by
    fin_cases q <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h),
    fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

private lemma mAdd_d_mulNat (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
    (c : ℕ) (d : M) : mAdd M d (mMulNat M c d) = mMulNat M (c + 1) d := by
  rw [mAdd_comm k M, Nat.add_comm c 1, mMulNat_add k M, mMulNat_one k M, mAdd_comm k M]

/-- One-step `mWRun` expansion from `d` to `k * d` specialized to deterministic automata
`DFA.toFA A` when the digit tuple at `d` equals `a`. -/
theorem mWRun_dfa_step_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} (A : DFA (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M)
    {d : M} (hd : mPk M d) {a : Fin m → Fin k}
    (ha : ∀ i : Fin m, mDigitEq M (xs i) d (a i).1) :
    mWRun k M (DFA.toFA A) q₁ xs (mMulNat M k d) ↔
      ∃ q : Q, mWRun k M (DFA.toFA A) q xs d ∧ A.step q a = q₁ := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rw [mWRun_mul_k_iff hk M (DFA.toFA A) q₁ xs hd]
  constructor
  · rintro ⟨q, b, hrun, hstep, hb⟩
    have hba : b = a := funext fun i ↦ by
      by_contra hne; exact mDigitEq_unique_of_fin k M hne (hb i) (ha i)
    subst hba; rw [dfa_toFA_def, Set.mem_singleton_iff] at hstep; exact ⟨q, hrun, hstep.symm⟩
  · rintro ⟨q, hrun, hstep⟩
    refine ⟨q, a, hrun, ?_, ha⟩
    rw [dfa_toFA_def, Set.mem_singleton_iff]; exact hstep.symm

private lemma step_setup_2 {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (x y d0 : M) (hd0 : mPk M d0) {x₀ y₀ : M}
    (hx₀ : mRestrictEq M x d0 x₀) (hy₀ : mRestrictEq M y d0 y₀) :
    ∃ a b : Fin k, mRestrictEq M x (mMulNat M k d0) (mAdd M x₀ (mMulNat M a.1 d0)) ∧
      mRestrictEq M y (mMulNat M k d0) (mAdd M y₀ (mMulNat M b.1 d0)) ∧
      (∀ i : Fin 2, mDigitEq M (![x, y] i) d0 ((![a, b]) i).1) := by
  obtain ⟨a, ha⟩ := exists_mDigitEq k M hk hd0 (x := x)
  obtain ⟨b, hb⟩ := exists_mDigitEq k M hk hd0 (x := y)
  exact ⟨a, b, (mRestrictEq_mul_k_iff k M hk hd0).mpr ⟨x₀, a, hx₀, ha, rfl⟩,
    (mRestrictEq_mul_k_iff k M hk hd0).mpr ⟨y₀, b, hy₀, hb, rfl⟩,
    fun i ↦ by fin_cases i <;> assumption⟩

private lemma step_setup_3 {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (x y z d0 : M) (hd0 : mPk M d0) {x₀ y₀ z₀ : M}
    (hx₀ : mRestrictEq M x d0 x₀) (hy₀ : mRestrictEq M y d0 y₀) (hz₀ : mRestrictEq M z d0 z₀) :
    ∃ a b c : Fin k, mRestrictEq M x (mMulNat M k d0) (mAdd M x₀ (mMulNat M a.1 d0)) ∧
      mRestrictEq M y (mMulNat M k d0) (mAdd M y₀ (mMulNat M b.1 d0)) ∧
      mRestrictEq M z (mMulNat M k d0) (mAdd M z₀ (mMulNat M c.1 d0)) ∧
      (∀ i : Fin 3, mDigitEq M (![x, y, z] i) d0 ((![a, b, c]) i).1) := by
  obtain ⟨a, ha⟩ := exists_mDigitEq k M hk hd0 (x := x)
  obtain ⟨b, hb⟩ := exists_mDigitEq k M hk hd0 (x := y)
  obtain ⟨c, hc⟩ := exists_mDigitEq k M hk hd0 (x := z)
  exact ⟨a, b, c, (mRestrictEq_mul_k_iff k M hk hd0).mpr ⟨x₀, a, hx₀, ha, rfl⟩,
    (mRestrictEq_mul_k_iff k M hk hd0).mpr ⟨y₀, b, hy₀, hb, rfl⟩,
    (mRestrictEq_mul_k_iff k M hk hd0).mpr ⟨z₀, c, hz₀, hc, rfl⟩,
    fun i ↦ by fin_cases i <;> assumption⟩

private lemma mLt_add_mulNat_lt (k : ℕ) {M : Type*} [L_BA.Structure M] [M ⊨ T_k_base k]
    {d u₁ u₂ : M} {c₁ c₂ : ℕ} (hu : mLt M u₁ d) (hc : c₁ < c₂) :
    mLt M (mAdd M u₁ (mMulNat M c₁ d)) (mAdd M u₂ (mMulNat M c₂ d)) :=
  mLt_of_mLt_of_mLe k M ((mAdd_d_mulNat k M c₁ d) ▸ mAdd_lt_add_right k M hu _)
    (mLe_trans k M (mMulNat_le_mulNat k M hc d) (mLe_add_left k M u₂ _))

private lemma mAdd_mulNat_eq_add_mulNat_iff (k : ℕ) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_base k] {d u₁ u₂ : M} (hu₁ : mLt M u₁ d) (hu₂ : mLt M u₂ d) (c₁ c₂ : ℕ) :
    mAdd M u₁ (mMulNat M c₁ d) = mAdd M u₂ (mMulNat M c₂ d) ↔ u₁ = u₂ ∧ c₁ = c₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hc : c₁ = c₂ := by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · exact absurd (heq ▸ mLt_add_mulNat_lt k hu₁ hlt) (mLt_irrefl M _)
    · rfl
    · exact absurd (heq.symm ▸ mLt_add_mulNat_lt k hu₂ hgt) (mLt_irrefl M _)
  subst hc; exact ⟨mAdd_right_cancel k M heq, rfl⟩

private lemma mAdd_mulNat_eq_zero_iff (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
    {d u : M} (hu : mLt M u d) (hd : mLt M (mZero M) d) (c : ℕ) :
    mAdd M u (mMulNat M c d) = mZero M ↔ u = mZero M ∧ c = 0 := by
  have hz : mZero M = mAdd M (mZero M) (mMulNat M 0 d) := by rw [mMulNat_zero, mAdd_zero k M]
  conv_lhs => rw [hz]
  exact mAdd_mulNat_eq_add_mulNat_iff k M hu hd c 0

private lemma mAdd_mulNat_le_add_mulNat_iff (k : ℕ) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_base k] {d u₁ u₂ : M} (hu₁ : mLt M u₁ d) (hu₂ : mLt M u₂ d) (c₁ c₂ : ℕ) :
    mLe M (mAdd M u₁ (mMulNat M c₁ d)) (mAdd M u₂ (mMulNat M c₂ d)) ↔
      c₁ < c₂ ∨ (c₁ = c₂ ∧ mLe M u₁ u₂) := by
  constructor
  · intro hle
    have hcle : c₁ ≤ c₂ := by_contra fun hnot ↦
      mLt_irrefl M _ (mLt_of_mLt_of_mLe k M (mLt_add_mulNat_lt k hu₂ (Nat.lt_of_not_le hnot)) hle)
    rcases lt_or_eq_of_le hcle with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, (mAdd_le_add_right_iff k M).mp hle⟩
  · rintro (hlt | ⟨rfl, hle⟩)
    · exact (mLt_add_mulNat_lt k hu₁ hlt).1
    · exact mAdd_le_add_right k M hle _

private lemma mAdd_add_mulNat_eq_add_mulNat (k : ℕ) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_base k] {d x₀ y₀ z₀ : M} (hx₀ : mLt M x₀ d) (hy₀ : mLt M y₀ d) (hz₀ : mLt M z₀ d)
    {c₁ c₂ : ℕ} (heq : mAdd M (mAdd M x₀ y₀) (mMulNat M c₁ d) = mAdd M z₀ (mMulNat M c₂ d)) :
    c₂ = c₁ ∨ c₂ = c₁ + 1 := by
  by_contra hnot
  rcases (by omega : c₂ + 1 ≤ c₁ ∨ c₁ + 2 ≤ c₂) with hle1 | hle2
  · exact mLt_irrefl M _ (heq ▸ mLt_add_mulNat_lt k hz₀ hle1)
  · have hxy := mLt_trans k M (mAdd_lt_add_right k M hx₀ y₀) (mAdd_lt_add_left k M hy₀ d)
    have h2 : mAdd M (mAdd M d d) (mMulNat M c₁ d) = mMulNat M (c₁ + 2) d := by
      rw [mAdd_assoc k M, mAdd_d_mulNat k M c₁ d, mAdd_d_mulNat k M (c₁ + 1) d]
    exact mLt_irrefl M _ (heq ▸ mLt_of_mLt_of_mLe k M (h2 ▸ mAdd_lt_add_right k M hxy _)
      (mLe_trans k M (mMulNat_le_mulNat k M hle2 d) (mLe_add_left k M z₀ _)))

/-- Part (i) of `lemma_for_basic_automata` in any model of `T_k_ind k` (`2 ≤ k`). -/
theorem mWRun_dfaZero_q0_iff {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (x : M) {d : M} (hd : mPk M d) :
    mRestrictEq M x d (mZero M) ↔ mWRun k M (DFA.toFA (dfaZero k)) 0 ![x] d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hreal : ∀ d' : M, (basicAutoPart1Body k).Realize Empty.elim (Fin.snoc ![x] d') ↔
      (mRestrictEq M x d' (mZero M) ↔ mWRun k M (DFA.toFA (dfaZero k)) 0 ![x] d') := fun d' ↦ by
    rw [basicAutoPart1Body_def]; simp only [realize_iff, realize_restrictEq, realize_termZero,
      realize_wFormula, Term.realize_var, Sum.elim_inr]; rfl
  have hind := mIndSchema k M (basicAutoPart1Body k) (isDelta0_basicAutoPart1Body k) ![x] ?_ ?_
  · exact (hreal d).mp (hind d hd)
  · rw [hreal, mWRun_one_iff hk M, dfa_toFA_def]
    exact ⟨fun _ ↦ rfl, fun _ ↦ mRestrictEq_one_zero k M x⟩
  · intro d0 hd0 ih; rw [hreal] at ih ⊢
    obtain ⟨a, ha⟩ := exists_mDigitEq k M hk hd0 (x := x)
    have ha_vec : ∀ i : Fin 1, mDigitEq M (![x] i) d0 ((fun _ ↦ a) i).1 := fun i ↦ by
      fin_cases i; exact ha
    rw [mRestrictEq_mul_k_iff k M hk hd0, mWRun_dfa_step_iff hk M (dfaZero k) 0 ![x] hd0 ha_vec,
      Fin.exists_fin_two]
    simp only [dfaZero_step_1, Fin.isValue]
    constructor
    · rintro ⟨y, b, hy, hbx, hy0⟩
      obtain ⟨rfl, hb0⟩ := (mAdd_eq_zero_iff k M).mp hy0.symm
      have hb_eq0 : b.1 = 0 := by
        by_contra hne; exact mLt_irrefl M _ (hb0 ▸ mMulNat_pos k M (Nat.pos_of_ne_zero hne) hd0.1)
      have hba : b = a := by by_contra hne; exact mDigitEq_unique_of_fin k M hne hbx ha
      subst hba; exact Or.inl ⟨ih.mp hy, by simp [hb_eq0]⟩
    · rintro (⟨hrun, hstep⟩ | ⟨_, hne⟩)
      · have ha0 : a.1 = 0 := by
          simp only [dfaZero_step_0] at hstep; split_ifs at hstep <;> simp_all
        exact ⟨mZero M, a, ih.mpr hrun, ha, by rw [ha0, mMulNat_zero, mAdd_zero k M]⟩
      · exact absurd hne (by decide)

private lemma realize_basic2Var {M : Type*} [L_BA.Structure M] {k : ℕ} {Q : Type} [Fintype Q]
    (A : DFA (Fin 2 → Fin k) Q) (q0 q1 : Q) (φ0 φ1 : L_BA.BoundedFormula Empty 5)
    (P0 P1 : M → M → M → Prop)
    (h0 : ∀ w : Fin 5 → M, φ0.Realize Empty.elim w ↔ P0 (w 2) (w 3) (w 4))
    (h1 : ∀ w : Fin 5 → M, φ1.Realize Empty.elim w ↔ P1 (w 2) (w 3) (w 4)) (x y d : M) :
    (basic2VarBody k A q0 q1 φ0 φ1).Realize Empty.elim (Fin.snoc ![x, y] d) ↔
      ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
        mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧
        ((P0 d x_res y_res ↔ mWRun k M (DFA.toFA A) q0 ![x, y] d) ∧
          (P1 d x_res y_res ↔ mWRun k M (DFA.toFA A) q1 ![x, y] d)) := by
  dsimp only [basic2VarBody]
  simp only [realize_bdExLt'_mLt, realize_inf, realize_restrictEq, realize_iff, realize_wFormulaApp,
    Term.realize_var, Sum.elim_inr]
  refine exists_congr fun x_res ↦ and_congr Iff.rfl (exists_congr fun y_res ↦ and_congr Iff.rfl ?_)
  let w : Fin 5 → M := Fin.snoc (Fin.snoc (Fin.snoc (![x, y] : Fin 2 → M) d) x_res) y_res
  have hv : (fun i : Fin 2 ↦
      ((![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))] :
        Fin 2 → L_BA.Term (Empty ⊕ Fin 5)) i).realize (Sum.elim Empty.elim w)) =
      ![x, y] := by funext i; fin_cases i <;> rfl
  rw [h0 w, h1 w]
  change ((mRestrictEq M (w 0) (w 2) (w 3) ∧ mRestrictEq M (w 1) (w 2) (w 4)) ∧
    ((P0 (w 2) (w 3) (w 4) ↔ mWRun k M (DFA.toFA A) q0 _ (w 2)) ∧
     (P1 (w 2) (w 3) (w 4) ↔ mWRun k M (DFA.toFA A) q1 _ (w 2)))) ↔ _
  rw [hv]; simp only [and_assoc]; rfl

private lemma mInd_basic2Var {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    (body : L_BA.BoundedFormula Empty 3) (hdel : IsDelta0 body) (P : M → M → M → Prop)
    {x y d x_res y_res : M} (hd : mPk M d)
    (hx : mRestrictEq M x d x_res) (hy : mRestrictEq M y d y_res)
    (hreal : ∀ d' : M, body.Realize Empty.elim (Fin.snoc ![x, y] d') ↔
      ∃ xr : M, mLt M xr d' ∧ ∃ yr : M, mLt M yr d' ∧
        mRestrictEq M x d' xr ∧ mRestrictEq M y d' yr ∧ P d' xr yr)
    (hbase : P (mOne M) (mZero M) (mZero M))
    (hstep : ∀ d0, mPk M d0 → ∀ x₀ y₀, mLt M x₀ d0 → mLt M y₀ d0 →
      mRestrictEq M x d0 x₀ → mRestrictEq M y d0 y₀ → P d0 x₀ y₀ →
      ∀ a b : Fin k, mRestrictEq M x (mMulNat M k d0) (mAdd M x₀ (mMulNat M a.1 d0)) →
        mRestrictEq M y (mMulNat M k d0) (mAdd M y₀ (mMulNat M b.1 d0)) →
        (∀ i : Fin 2, mDigitEq M (![x, y] i) d0 ((![a, b]) i).1) →
        P (mMulNat M k d0) (mAdd M x₀ (mMulNat M a.1 d0)) (mAdd M y₀ (mMulNat M b.1 d0))) :
    P d x_res y_res := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hind := mIndSchema k M body hdel ![x, y]
    (by rw [hreal]; exact ⟨mZero M, mZero_lt_mOne k M, mZero M, mZero_lt_mOne k M,
      mRestrictEq_one_zero k M x, mRestrictEq_one_zero k M y, hbase⟩)
    (by intro d0 hd0 ih; rw [hreal] at ih ⊢
        obtain ⟨x₀, hx₀lt, y₀, hy₀lt, hx₀, hy₀, hih⟩ := ih
        obtain ⟨a, b, hx₁, hy₁, hab_vec⟩ := step_setup_2 hk M x y d0 hd0 hx₀ hy₀
        exact ⟨_, hx₁.2.1, _, hy₁.2.1, hx₁, hy₁,
          hstep d0 hd0 x₀ y₀ hx₀lt hy₀lt hx₀ hy₀ hih a b hx₁ hy₁ hab_vec⟩)
  obtain ⟨x', _, y', _, hx', hy', hres⟩ := (hreal d).mp (hind d hd)
  obtain rfl := mRestrictEq_unique k M hx hx'; obtain rfl := mRestrictEq_unique k M hy hy'
  exact hres

private lemma realize_basicAutoPart2Body {M : Type*} [L_BA.Structure M] (k : ℕ) (x y d : M) :
    (basicAutoPart2Body k).Realize Empty.elim (Fin.snoc ![x, y] d) ↔
      ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
        mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧
        ((mSucc M x_res = d ∧ y_res = mZero M ↔ mWRun k M (DFA.toFA (dfaSucc k)) 0 ![x, y] d) ∧
          (mSucc M x_res = y_res ↔ mWRun k M (DFA.toFA (dfaSucc k)) 1 ![x, y] d)) :=
  realize_basic2Var (dfaSucc k) 0 1 _ _ (fun d xr yr ↦ mSucc M xr = d ∧ yr = mZero M)
    (fun _ xr yr ↦ mSucc M xr = yr) (fun w ↦ by simp [realize_termSucc, realize_termZero])
    (fun w ↦ by simp [realize_termSucc]) x y d

/-- Part (ii) of `lemma_for_basic_automata` in any model of `T_k_ind k` (`2 ≤ k`). -/
theorem mWRun_dfaSucc_iff {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {x y d x_res y_res : M} (hd : mPk M d)
    (hx : mRestrictEq M x d x_res) (hy : mRestrictEq M y d y_res) :
    (mSucc M x_res = d ∧ y_res = mZero M ↔ mWRun k M (DFA.toFA (dfaSucc k)) 0 ![x, y] d) ∧
      (mSucc M x_res = y_res ↔ mWRun k M (DFA.toFA (dfaSucc k)) 1 ![x, y] d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine mInd_basic2Var hk M (basicAutoPart2Body k) (isDelta0_basicAutoPart2Body k)
    (fun d xr yr ↦ (mSucc M xr = d ∧ yr = mZero M ↔ mWRun k M (DFA.toFA (dfaSucc k)) 0 ![x, y] d)
      ∧ (mSucc M xr = yr ↔ mWRun k M (DFA.toFA (dfaSucc k)) 1 ![x, y] d))
    hd hx hy (realize_basicAutoPart2Body k x y) ⟨?_, ?_⟩ ?_
  · rw [mWRun_one_iff hk M, dfa_toFA_def, ← mOne_def]; exact iff_of_true ⟨rfl, rfl⟩ rfl
  · rw [mWRun_one_iff hk M, dfa_toFA_def, ← mOne_def]; dsimp
    exact iff_of_false (fun h ↦ absurd (h ▸ mLe_refl k M _) (mZero_lt_mOne k M).2) (by decide)
  · intro d0 hd0 x₀ y₀ hx₀lt hy₀lt _ _ ⟨ih0, ih1⟩ a b _ _ hab_vec
    let x₁ := mAdd M x₀ (mMulNat M a.1 d0); let y₁ := mAdd M y₀ (mMulNat M b.1 d0)
    have hsx₁ : mSucc M x₁ = mAdd M (mSucc M x₀) (mMulNat M a.1 d0) := by
      rw [mSucc_eq_add_one k M, mSucc_eq_add_one k M, mAdd_assoc k M,
        mAdd_comm k M (mMulNat M a.1 d0) (mOne M), ← mAdd_assoc k M]
    refine ⟨?_, ?_⟩
    · rw [mWRun_dfa_step_iff hk M (dfaSucc k) 0 ![x, y] hd0 hab_vec, exists_fin3]
      simp only [dfaSucc_step_0, dfaSucc_step_1, dfaSucc_step_2, Fin.isValue]
      have heq_kd0 : mSucc M x₁ = mMulNat M k d0 ↔ mSucc M x₀ = d0 ∧ a.1 + 1 = k := by
        rw [hsx₁]
        rcases mLt_or_eq_of_mLe k M ((mLt_iff_mSucc_le k M x₀ d0).mp hx₀lt) with hlt | heq
        · exact ⟨fun h ↦ by
            have hc := ((mAdd_mulNat_eq_add_mulNat_iff k M hlt hd0.1 a.1 k).mp
              ((mZero_add k M _).symm ▸ h)).2; omega,
            fun ⟨h1, _⟩ ↦ absurd h1 (mLt_irrefl M d0 ∘ (· ▸ hlt))⟩
        · have hkd : mAdd M (mSucc M x₀) (mMulNat M a.1 d0) =
              mAdd M (mZero M) (mMulNat M (a.1 + 1) d0) := by
            rw [heq, mZero_add k M, mAdd_d_mulNat k M a.1 d0]
          rw [hkd]; conv_lhs => rhs; rw [← mZero_add k M (mMulNat M k d0)]
          rw [mAdd_mulNat_eq_add_mulNat_iff k M hd0.1 hd0.1 (a.1 + 1) k]
          exact ⟨fun ⟨_, hc⟩ ↦ ⟨heq, hc⟩, fun ⟨_, hc⟩ ↦ ⟨rfl, hc⟩⟩
      rw [heq_kd0, mAdd_mulNat_eq_zero_iff k M hy₀lt hd0.1 b.1]
      refine ⟨fun ⟨⟨hx_eq, ha_eq⟩, hy_eq, hb_eq⟩ ↦
          Or.inl ⟨ih0.mp ⟨hx_eq, hy_eq⟩, by simp [ha_eq, hb_eq]⟩, ?_⟩
      rintro (⟨hrun, hstep⟩ | ⟨_, hstep⟩ | ⟨_, hne⟩)
      · split_ifs at hstep with h1 <;> [exact ⟨⟨(ih0.mpr hrun).1, h1.1⟩, (ih0.mpr hrun).2, h1.2⟩;
          exact absurd hstep (by decide); exact absurd hstep (by decide)]
      · split_ifs at hstep <;> exact absurd hstep (by decide)
      · exact absurd hne (by decide)
    · rw [mWRun_dfa_step_iff hk M (dfaSucc k) 1 ![x, y] hd0 hab_vec, exists_fin3, hsx₁]
      simp only [dfaSucc_step_0, dfaSucc_step_1, dfaSucc_step_2, Fin.isValue]
      rcases mLt_or_eq_of_mLe k M ((mLt_iff_mSucc_le k M x₀ d0).mp hx₀lt) with hlt | heq
      · rw [mAdd_mulNat_eq_add_mulNat_iff k M hlt hy₀lt a.1 b.1]
        refine ⟨fun ⟨hs, hab⟩ ↦ Or.inr (Or.inl ⟨ih1.mp hs, by simp [hab]⟩), ?_⟩
        rintro (⟨hrun, _⟩ | ⟨hrun, hstep⟩ | ⟨_, hne⟩)
        · exact absurd ((ih0.mpr hrun).1 ▸ hlt) (mLt_irrefl M d0)
        · split_ifs at hstep with h <;> [exact ⟨ih1.mpr hrun, h⟩; exact absurd hstep (by decide)]
        · exact absurd hne (by decide)
      · have hlhs' : mAdd M (mSucc M x₀) (mMulNat M a.1 d0) =
            mAdd M (mZero M) (mMulNat M (a.1 + 1) d0) := by
          rw [heq, mZero_add k M, mAdd_d_mulNat k M a.1 d0]
        rw [hlhs', mAdd_mulNat_eq_add_mulNat_iff k M hd0.1 hy₀lt (a.1 + 1) b.1]
        refine ⟨fun ⟨hy0, hab⟩ ↦
            Or.inl ⟨ih0.mp ⟨heq, hy0.symm⟩, by simp [hab, Nat.ne_of_lt b.2]⟩, ?_⟩
        rintro (⟨hrun, hstep⟩ | ⟨hrun, _⟩ | ⟨_, hne⟩)
        · split_ifs at hstep with h1 h2 <;> [exact absurd hstep (by decide);
            exact ⟨(ih0.mpr hrun).2.symm, h2⟩; exact absurd hstep (by decide)]
        · exact absurd ((ih1.mpr hrun).symm.trans heq ▸ hy₀lt) (mLt_irrefl M _)
        · exact absurd hne (by decide)

private lemma realize_basicAutoPart3Body {M : Type*} [L_BA.Structure M] (k : ℕ) (x y z d : M) :
    (basicAutoPart3Body k).Realize Empty.elim (Fin.snoc ![x, y, z] d) ↔
      ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
        ∃ z_res : M, mLt M z_res d ∧
          mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧ mRestrictEq M z d z_res ∧
          ((mAdd M x_res y_res = z_res ↔ mWRun k M (DFA.toFA (dfaAdd k)) 0 ![x, y, z] d) ∧
            (mAdd M x_res y_res = mAdd M z_res d ↔
              mWRun k M (DFA.toFA (dfaAdd k)) 1 ![x, y, z] d)) := by
  rw [basicAutoPart3Body_def]; simp only [realize_bdExLt'_mLt, realize_inf, realize_restrictEq,
    realize_iff, realize_bdEqual, realize_termAdd, realize_wFormulaApp, Term.realize_var,
    Sum.elim_inr]
  refine exists_congr fun x_res ↦ and_congr Iff.rfl
    (exists_congr fun y_res ↦ and_congr Iff.rfl (exists_congr fun z_res ↦ and_congr Iff.rfl ?_))
  let w : Fin 7 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![x, y, z] : Fin 3 → M) d) x_res) y_res) z_res
  have hv : (fun i : Fin 3 ↦
      ((![Term.var (.inr (0 : Fin 7)), Term.var (.inr (1 : Fin 7)),
          Term.var (.inr (2 : Fin 7))] : Fin 3 → L_BA.Term (Empty ⊕ Fin 7)) i).realize
        (Sum.elim Empty.elim w)) =
      ![x, y, z] := by funext i; fin_cases i <;> rfl
  change (((mRestrictEq M (w 0) (w 3) (w 4) ∧ mRestrictEq M (w 1) (w 3) (w 5)) ∧
    mRestrictEq M (w 2) (w 3) (w 6)) ∧ ((mAdd M (w 4) (w 5) = w 6 ↔
      mWRun k M (DFA.toFA (dfaAdd k)) 0 _ (w 3)) ∧ (mAdd M (w 4) (w 5) = mAdd M (w 6) (w 3) ↔
        mWRun k M (DFA.toFA (dfaAdd k)) 1 _ (w 3)))) ↔ _
  rw [hv]; simp only [and_assoc]; rfl

/-- Part (iii) of `lemma_for_basic_automata` (Appendix B of Kovalyov) in any model of
`T_k_ind k` (`2 ≤ k`). -/
theorem mWRun_dfaAdd_iff {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {x y z d x_res y_res z_res : M} (hd : mPk M d) (hx : mRestrictEq M x d x_res)
    (hy : mRestrictEq M y d y_res) (hz : mRestrictEq M z d z_res) :
    (mAdd M x_res y_res = z_res ↔ mWRun k M (DFA.toFA (dfaAdd k)) 0 ![x, y, z] d) ∧
      (mAdd M x_res y_res = mAdd M z_res d ↔
        mWRun k M (DFA.toFA (dfaAdd k)) 1 ![x, y, z] d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hind := mIndSchema k M (basicAutoPart3Body k) (isDelta0_basicAutoPart3Body k)
    ![x, y, z] ?_ ?_
  · obtain ⟨x', _, y', _, z', _, hx', hy', hz', hres⟩ :=
      (realize_basicAutoPart3Body k x y z d).mp (hind d hd)
    obtain rfl := mRestrictEq_unique k M hx hx'; obtain rfl := mRestrictEq_unique k M hy hy'
    obtain rfl := mRestrictEq_unique k M hz hz'; exact hres
  · rw [realize_basicAutoPart3Body]
    refine ⟨mZero M, mZero_lt_mOne k M, mZero M, mZero_lt_mOne k M, mZero M, mZero_lt_mOne k M,
      mRestrictEq_one_zero k M x, mRestrictEq_one_zero k M y, mRestrictEq_one_zero k M z, ?_, ?_⟩
    · rw [mWRun_one_iff hk M, dfa_toFA_def]; exact iff_of_true (mAdd_zero k M _) rfl
    · rw [mWRun_one_iff hk M, dfa_toFA_def, mAdd_zero k M, mZero_add k M]; dsimp
      exact iff_of_false
        (fun h ↦ absurd (h.symm ▸ mLe_refl k M _) (mZero_lt_mOne k M).2) (by decide)
  · intro d0 hd0 ih; rw [realize_basicAutoPart3Body] at ih ⊢
    obtain ⟨x₀, hx₀lt, y₀, hy₀lt, z₀, hz₀lt, hx₀, hy₀, hz₀, ih0, ih1⟩ := ih
    obtain ⟨a, b, c, hx₁, hy₁, hz₁, habc_vec⟩ := step_setup_3 hk M x y z d0 hd0 hx₀ hy₀ hz₀
    let x₁ := mAdd M x₀ (mMulNat M a.1 d0); let y₁ := mAdd M y₀ (mMulNat M b.1 d0)
    let z₁ := mAdd M z₀ (mMulNat M c.1 d0)
    have hxy₁ : mAdd M x₁ y₁ = mAdd M (mAdd M x₀ y₀) (mMulNat M (a.1 + b.1) d0) := by
      dsimp only [x₁, y₁]; rw [mMulNat_add k M, mAdd_assoc k M,
        ← mAdd_assoc k M (mMulNat M a.1 d0) y₀, mAdd_comm k M (mMulNat M a.1 d0) y₀,
        mAdd_assoc k M y₀ (mMulNat M a.1 d0), ← mAdd_assoc k M x₀ y₀]
    refine ⟨x₁, hx₁.2.1, y₁, hy₁.2.1, z₁, hz₁.2.1, hx₁, hy₁, hz₁, ?_, ?_⟩
    · rw [mWRun_dfa_step_iff hk M (dfaAdd k) 0 ![x, y, z] hd0 habc_vec, exists_fin3, hxy₁]
      simp only [dfaAdd_step_0, dfaAdd_step_1, dfaAdd_step_2, Fin.isValue]
      refine ⟨fun heq ↦ ?_, ?_⟩
      · rcases mAdd_add_mulNat_eq_add_mulNat k M hx₀lt hy₀lt hz₀lt heq with hc_eq | hc_eq
        · exact Or.inl ⟨ih0.mp (mAdd_right_cancel k M (hc_eq ▸ heq)), by simp [hc_eq]⟩
        · have hsplit : z₁ = mAdd M (mAdd M z₀ d0) (mMulNat M (a.1 + b.1) d0) := by
            dsimp only [z₁]
            rw [hc_eq, Nat.add_comm _ 1, mMulNat_add k M, mMulNat_one k M, ← mAdd_assoc k M]
          exact Or.inr (Or.inl ⟨ih1.mp (mAdd_right_cancel k M (hsplit ▸ heq)), by simp [hc_eq]⟩)
      · rintro (⟨hrun, hstep⟩ | ⟨hrun, hstep⟩ | ⟨_, hne⟩)
        · split_ifs at hstep with h1 <;> [exact congrArg₂ (mAdd M) (ih0.mpr hrun)
            (congrArg (fun n ↦ mMulNat M n d0) h1);
            exact absurd hstep (by decide); exact absurd hstep (by decide)]
        · split_ifs at hstep with h1 <;> [exact (by
            { change a.1 + b.1 + 1 = c.1 at h1; dsimp only [z₁]
              rw [ih1.mpr hrun, mAdd_assoc k M, mAdd_d_mulNat k M (a.1 + b.1) d0, h1] });
            exact absurd hstep (by decide); exact absurd hstep (by decide)]
        · exact absurd hne (by decide)
    · have hzkd : mAdd M z₁ (mMulNat M k d0) = mAdd M z₀ (mMulNat M (c.1 + k) d0) := by
        dsimp only [z₁]; rw [mAdd_assoc k M, ← mMulNat_add k M]
      rw [mWRun_dfa_step_iff hk M (dfaAdd k) 1 ![x, y, z] hd0 habc_vec, exists_fin3, hxy₁, hzkd]
      simp only [dfaAdd_step_0, dfaAdd_step_1, dfaAdd_step_2, Fin.isValue]
      refine ⟨fun heq ↦ ?_, ?_⟩
      · rcases mAdd_add_mulNat_eq_add_mulNat k M hx₀lt hy₀lt hz₀lt heq with hc_eq | hc_eq
        · have hne : a.1 + b.1 ≠ c.1 := by omega
          exact Or.inl ⟨ih0.mp (mAdd_right_cancel k M (hc_eq ▸ heq)), by simp [hne, hc_eq]⟩
        · have hsplit : mAdd M z₀ (mMulNat M (c.1 + k) d0) =
              mAdd M (mAdd M z₀ d0) (mMulNat M (a.1 + b.1) d0) := by
            rw [hc_eq, Nat.add_comm _ 1, mMulNat_add k M, mMulNat_one k M, ← mAdd_assoc k M]
          have hne : a.1 + b.1 + 1 ≠ c.1 := by omega
          exact Or.inr (Or.inl
            ⟨ih1.mp (mAdd_right_cancel k M (hsplit ▸ heq)), by simp [hne, hc_eq]⟩)
      · rintro (⟨hrun, hstep⟩ | ⟨hrun, hstep⟩ | ⟨_, hne⟩)
        · split_ifs at hstep with h1 h2
          · exact absurd hstep (by decide)
          · change a.1 + b.1 = c.1 + k at h2; rw [ih0.mpr hrun, h2]
          · exact absurd hstep (by decide)
        · split_ifs at hstep with h1 h2
          · exact absurd hstep (by decide)
          · change a.1 + b.1 + 1 = c.1 + k at h2
            rw [ih1.mpr hrun, mAdd_assoc k M, mAdd_d_mulNat k M (a.1 + b.1) d0, h2]
          · exact absurd hstep (by decide)
        · exact absurd hne (by decide)

private lemma realize_basicAutoPart4Body {M : Type*} [L_BA.Structure M] (k : ℕ) (x y d : M) :
    (basicAutoPart4Body k).Realize Empty.elim (Fin.snoc ![x, y] d) ↔
      ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
        mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧
        (((x_res = mZero M ∧ y_res = mZero M) ↔ mWRun k M (DFA.toFA (dfaVp k)) 0 ![x, y] d) ∧
          ((mLt M (mZero M) x_res ∧ mVp M x_res = y_res) ↔
            mWRun k M (DFA.toFA (dfaVp k)) 1 ![x, y] d)) :=
  realize_basic2Var (dfaVp k) 0 1 _ _ (fun _ xr yr ↦ xr = mZero M ∧ yr = mZero M)
    (fun _ xr yr ↦ mLt M (mZero M) xr ∧ mVp M xr = yr)
    (fun w ↦ by simp [realize_termZero]) (fun w ↦ by simp [realize_termVp, realize_termZero]) x y d

/-- Repaired Part (iv) of `lemma_for_basic_automata` in any model of `T_k_ind k` (`2 ≤ k`). -/
theorem mWRun_dfaVp_iff {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {x y d x_res y_res : M} (hd : mPk M d)
    (hx : mRestrictEq M x d x_res) (hy : mRestrictEq M y d y_res) :
    (x_res = mZero M ∧ y_res = mZero M ↔ mWRun k M (DFA.toFA (dfaVp k)) 0 ![x, y] d) ∧
      ((mLt M (mZero M) x_res ∧ mVp M x_res = y_res) ↔
        mWRun k M (DFA.toFA (dfaVp k)) 1 ![x, y] d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine mInd_basic2Var hk M (basicAutoPart4Body k) (isDelta0_basicAutoPart4Body k)
    (fun d xr yr ↦ (xr = mZero M ∧ yr = mZero M ↔ mWRun k M (DFA.toFA (dfaVp k)) 0 ![x, y] d) ∧
      ((mLt M (mZero M) xr ∧ mVp M xr = yr) ↔ mWRun k M (DFA.toFA (dfaVp k)) 1 ![x, y] d))
    hd hx hy (realize_basicAutoPart4Body k x y) ⟨?_, ?_⟩ ?_
  · rw [mWRun_one_iff hk M, dfa_toFA_def]; exact iff_of_true ⟨rfl, rfl⟩ rfl
  · rw [mWRun_one_iff hk M, dfa_toFA_def]; dsimp
    exact iff_of_false (fun ⟨hlt, _⟩ ↦ absurd hlt (mLt_irrefl M _)) (by decide)
  · intro d0 hd0 x₀ y₀ hx₀lt hy₀lt _ _ ⟨ih0, ih1⟩ a b _ _ hab_vec
    let x₁ := mAdd M x₀ (mMulNat M a.1 d0); let y₁ := mAdd M y₀ (mMulNat M b.1 d0)
    refine ⟨?_, ?_⟩
    · rw [mWRun_dfa_step_iff hk M (dfaVp k) 0 ![x, y] hd0 hab_vec, exists_fin3,
        mAdd_mulNat_eq_zero_iff k M hx₀lt hd0.1 a.1, mAdd_mulNat_eq_zero_iff k M hy₀lt hd0.1 b.1]
      simp only [dfaVp_step_0, dfaVp_step_1, dfaVp_step_2, Fin.isValue]
      refine ⟨fun ⟨⟨hx_eq, ha_eq⟩, hy_eq, hb_eq⟩ ↦
          Or.inl ⟨ih0.mp ⟨hx_eq, hy_eq⟩, by simp [ha_eq, hb_eq]⟩, ?_⟩
      rintro (⟨hrun, hstep⟩ | ⟨_, hstep⟩ | ⟨_, hne⟩)
      · split_ifs at hstep with h1 <;> [exact ⟨⟨(ih0.mpr hrun).1, h1.1⟩, (ih0.mpr hrun).2, h1.2⟩;
          exact absurd hstep (by decide); exact absurd hstep (by decide)]
      · split_ifs at hstep <;> exact absurd hstep (by decide)
      · exact absurd hne (by decide)
    · rw [mWRun_dfa_step_iff hk M (dfaVp k) 1 ![x, y] hd0 hab_vec, exists_fin3]
      simp only [dfaVp_step_0, dfaVp_step_1, dfaVp_step_2, Fin.isValue]
      by_cases hx₀0 : x₀ = mZero M
      · have hx₁_eq : x₁ = mMulNat M a.1 d0 := by simp [x₁, hx₀0, mZero_add k M]
        have hlhs : mLt M (mZero M) x₁ ∧ mVp M x₁ = y₁ ↔ a.1 ≠ 0 ∧ y₀ = mZero M ∧ b.1 = 1 := by
          rw [hx₁_eq]; refine ⟨fun ⟨hx₁_pos, hvp⟩ ↦ ?_, fun ⟨ha_ne, hy_eq, hb_eq⟩ ↦
              ⟨mMulNat_pos k M (Nat.pos_of_ne_zero ha_ne) hd0.1, by
                rw [mVp_mul_digit k M hd0 (Nat.pos_of_ne_zero ha_ne) a.2]
                simp [y₁, hy_eq, hb_eq, mZero_add k M, mAdd_zero k M]⟩⟩
          have ha_ne : a.1 ≠ 0 := fun ha0 ↦ by
            rw [ha0, mMulNat_zero] at hx₁_pos; exact mLt_irrefl M _ hx₁_pos
          rw [mVp_mul_digit k M hd0 (Nat.pos_of_ne_zero ha_ne) a.2] at hvp
          have hm := (mAdd_mulNat_eq_add_mulNat_iff k M hd0.1 hy₀lt 1 b.1).mp
            (by rwa [mZero_add k M, mMulNat_one k M])
          exact ⟨ha_ne, hm.1.symm, hm.2.symm⟩
        rw [hlhs]; refine ⟨fun ⟨ha_ne, hy_eq, hb_eq⟩ ↦
            Or.inl ⟨ih0.mp ⟨hx₀0, hy_eq⟩, by simp [ha_ne, hb_eq]⟩, ?_⟩
        rintro (⟨hrun, hstep⟩ | ⟨hrun, _⟩ | ⟨_, hne⟩)
        · split_ifs at hstep with h1 h2 <;> [exact absurd hstep (by decide);
            exact ⟨h2.1, (ih0.mpr hrun).2, h2.2⟩; exact absurd hstep (by decide)]
        · exact absurd (hx₀0 ▸ (ih1.mpr hrun).1) (mLt_irrefl M _)
        · exact absurd hne (by decide)
      · have hx₀_pos := (mZero_lt_iff_ne_zero k M x₀).mpr hx₀0
        have hx₁_pos := mLt_of_mLt_of_mLe k M hx₀_pos (mLe_add_right k M x₀ (mMulNat M a.1 d0))
        have hvpx₀_lt := mLt_of_mLe_of_mLt k M (mVp_le k M x₀) hx₀lt
        have hvpx₁ : mVp M x₁ = mVp M x₀ := by
          by_cases ha0 : a.1 = 0
          · simp [x₁, ha0, mMulNat_zero, mAdd_zero k M]
          · exact mVp_add_of_lt k M hx₀_pos (mMulNat_pos k M (Nat.pos_of_ne_zero ha0) hd0.1)
              ((mVp_mul_digit k M hd0 (Nat.pos_of_ne_zero ha0) a.2).symm ▸ hvpx₀_lt)
        have hlhs : mLt M (mZero M) x₁ ∧ mVp M x₁ = y₁ ↔ mVp M x₀ = y₀ ∧ b.1 = 0 := by
          rw [hvpx₁]; refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun ⟨heq, hb0⟩ ↦ ⟨hx₁_pos, by
            simp [y₁, heq, hb0, mMulNat_zero, mAdd_zero k M]⟩⟩
          have hm := (mAdd_mulNat_eq_add_mulNat_iff k M hvpx₀_lt hy₀lt 0 b.1).mp
            (by rwa [mMulNat_zero, mAdd_zero k M])
          exact ⟨hm.1, hm.2.symm⟩
        rw [hlhs]; refine ⟨fun ⟨hvp_eq, hb_eq⟩ ↦
            Or.inr (Or.inl ⟨ih1.mp ⟨hx₀_pos, hvp_eq⟩, by simp [hb_eq]⟩), ?_⟩
        rintro (⟨hrun, _⟩ | ⟨hrun, hstep⟩ | ⟨_, hne⟩)
        · exact absurd (ih0.mpr hrun).1 hx₀0
        · split_ifs at hstep with h <;>
            [exact ⟨(ih1.mpr hrun).2, h⟩; exact absurd hstep (by decide)]
        · exact absurd hne (by decide)

private lemma realize_basicAutoPart5Body {M : Type*} [L_BA.Structure M] (k : ℕ) (x y d : M) :
    (basicAutoPart5Body k).Realize Empty.elim (Fin.snoc ![x, y] d) ↔
      ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
        mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧
        ((mLe M x_res y_res ↔ mWRun k M (DFA.toFA (dfaLe k)) 0 ![x, y] d) ∧
          (mLt M y_res x_res ↔ mWRun k M (DFA.toFA (dfaLe k)) 1 ![x, y] d)) :=
  realize_basic2Var (dfaLe k) 0 1 _ _ (fun _ xr yr ↦ mLe M xr yr) (fun _ xr yr ↦ mLt M yr xr)
    (fun w ↦ by simp) (fun w ↦ by simp) x y d

/-- Part (v) of `lemma_for_basic_automata` in any model of `T_k_ind k` (`2 ≤ k`). -/
theorem mWRun_dfaLe_iff {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {x y d x_res y_res : M} (hd : mPk M d)
    (hx : mRestrictEq M x d x_res) (hy : mRestrictEq M y d y_res) :
    (mLe M x_res y_res ↔ mWRun k M (DFA.toFA (dfaLe k)) 0 ![x, y] d) ∧
      (mLt M y_res x_res ↔ mWRun k M (DFA.toFA (dfaLe k)) 1 ![x, y] d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine mInd_basic2Var hk M (basicAutoPart5Body k) (isDelta0_basicAutoPart5Body k)
    (fun d xr yr ↦ (mLe M xr yr ↔ mWRun k M (DFA.toFA (dfaLe k)) 0 ![x, y] d) ∧
      (mLt M yr xr ↔ mWRun k M (DFA.toFA (dfaLe k)) 1 ![x, y] d))
    hd hx hy (realize_basicAutoPart5Body k x y) ⟨?_, ?_⟩ ?_
  · rw [mWRun_one_iff hk M, dfa_toFA_def]; exact iff_of_true (mLe_refl k M _) rfl
  · rw [mWRun_one_iff hk M, dfa_toFA_def]; dsimp; exact iff_of_false (mLt_irrefl M _) (by decide)
  · intro d0 hd0 x₀ y₀ hx₀lt hy₀lt _ _ ⟨ih0, ih1⟩ a b _ _ hab_vec
    refine ⟨?_, ?_⟩
    · rw [mWRun_dfa_step_iff hk M (dfaLe k) 0 ![x, y] hd0 hab_vec, Fin.exists_fin_two,
        mAdd_mulNat_le_add_mulNat_iff k M hx₀lt hy₀lt a.1 b.1]
      simp only [dfaLe_step_0, dfaLe_step_1, Fin.isValue]
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl hlt⟩
        rcases mLt_or_mGe k M y₀ x₀ with hyx | hxy <;>
          [exact Or.inr ⟨ih1.mp hyx, by simp [Nat.not_le_of_lt hlt]⟩;
           exact Or.inl ⟨ih0.mp hxy, by simp [hlt.le]⟩]
      · obtain rfl : a = b := Fin.ext heq
        exact ⟨fun h ↦ h.elim (fun h ↦ absurd h (lt_irrefl _))
            fun ⟨_, h⟩ ↦ Or.inl ⟨ih0.mp h, by simp⟩,
          fun h ↦ h.elim (fun ⟨hrun, _⟩ ↦ Or.inr ⟨rfl, ih0.mpr hrun⟩) fun ⟨_, h⟩ ↦ by simp at h⟩
      · exact ⟨fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega, fun h ↦ by
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;>
            [simp [Nat.not_le_of_lt hgt] at h; simp [hgt.le] at h]⟩
    · rw [mWRun_dfa_step_iff hk M (dfaLe k) 1 ![x, y] hd0 hab_vec, Fin.exists_fin_two,
        ← not_mLe_iff_mLt k M, mAdd_mulNat_le_add_mulNat_iff k M hx₀lt hy₀lt a.1 b.1]
      simp only [dfaLe_step_0, dfaLe_step_1, Fin.isValue]
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact ⟨fun hnot ↦ absurd (Or.inl hlt) hnot, fun h ↦ by
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;>
            [simp [hlt.le] at h; simp [Nat.not_le_of_lt hlt] at h]⟩
      · obtain rfl : a = b := Fin.ext heq
        simp only [lt_self_iff_false, true_and, false_or, not_mLe_iff_mLt k M]
        exact ⟨fun hlt ↦ Or.inr ⟨ih1.mp hlt, by simp⟩,
          fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by simp at h) fun ⟨hrun, _⟩ ↦ ih1.mpr hrun⟩
      · refine ⟨fun _ ↦ ?_, fun _ h ↦ by rcases h with h | ⟨h, _⟩ <;> omega⟩
        rcases mLt_or_mGe k M y₀ x₀ with hyx | hxy <;>
          [exact Or.inr ⟨ih1.mp hyx, by simp [hgt.le]⟩;
           exact Or.inl ⟨ih0.mp hxy, by simp [Nat.not_le_of_lt hgt]⟩]

end BasicAutomataSemantic

section BasicAutomataSyntactic

private lemma basicAuto_2var_of_sem {k : ℕ} (hk : 2 ≤ k) (body : L_BA.BoundedFormula Empty 3)
    {P : ∀ (M : Type) [L_BA.Structure M], M → M → M → M → M → Prop}
    (hsem : ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] {x y d x_res y_res : M},
      mPk M d → mRestrictEq M x d x_res → mRestrictEq M y d y_res → P M x y d x_res y_res)
    (hreal : ∀ (M : Type) [L_BA.Structure M] (x y d : M),
      body.Realize Empty.elim (Fin.snoc ![x, y] d) ↔
        ∃ x_res : M, mLt M x_res d ∧ ∃ y_res : M, mLt M y_res d ∧
          mRestrictEq M x d x_res ∧ mRestrictEq M y d y_res ∧ P M x y d x_res y_res) :
    (T_k_ind k).HilbertProves (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹ body).alls := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [Sentence.realize_alls]; intro v
  rw [realize_imp, realize_pkFormula, Term.realize_var, Sum.elim_inr]; intro hd
  have hv : v = Fin.snoc ![v 0, v 1] (v 2) := by funext i; fin_cases i <;> rfl
  rw [hv, hreal]; obtain ⟨x_res, _, hx⟩ := exists_mRestrictEq k M hk hd (x := v 0)
  obtain ⟨y_res, _, hy⟩ := exists_mRestrictEq k M hk hd (x := v 1)
  exact ⟨x_res, hx.2.1, y_res, hy.2.1, hx, hy, hsem M hd hx hy⟩

/-- Provability in `T_k_ind k` of `lemma_for_basic_automata`(i). -/
theorem hilbertProves_basicAutoPart1_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutoPart1Sentence k) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [basicAutoPart1Sentence_def, Sentence.realize_alls]; intro v
  rw [basicAutoPart1Formula_def, realize_imp, realize_pkFormula, Term.realize_var, Sum.elim_inr]
  intro hd; have hv : v = Fin.snoc ![v 0] (v 1) := by funext i; fin_cases i <;> rfl
  rw [hv, basicAutoPart1Body_def]; simp only [realize_iff, realize_restrictEq, realize_termZero,
    realize_wFormula, Term.realize_var, Sum.elim_inr]
  exact mWRun_dfaZero_q0_iff hk M (v 0) hd

/-- Provability in `T_k_ind k` of `lemma_for_basic_automata`(ii). -/
theorem hilbertProves_basicAutoPart2_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutoPart2Sentence k) :=
  basicAuto_2var_of_sem hk (basicAutoPart2Body k)
    (fun M _ _ _ _ _ _ _ hd hx hy ↦ mWRun_dfaSucc_iff hk M hd hx hy)
    (fun _ _ x y d ↦ realize_basicAutoPart2Body k x y d)

/-- Provability in `T_k_ind k` of `lemma_for_basic_automata`(iii). -/
theorem hilbertProves_basicAutoPart3_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutoPart3Sentence k) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [basicAutoPart3Sentence_def, Sentence.realize_alls]; intro v
  rw [basicAutoPart3Formula_def, realize_imp, realize_pkFormula, Term.realize_var, Sum.elim_inr]
  intro hd; have hv : v = Fin.snoc ![v 0, v 1, v 2] (v 3) := by funext i; fin_cases i <;> rfl
  rw [hv, realize_basicAutoPart3Body]
  obtain ⟨x_res, _, hx⟩ := exists_mRestrictEq k M hk hd (x := v 0)
  obtain ⟨y_res, _, hy⟩ := exists_mRestrictEq k M hk hd (x := v 1)
  obtain ⟨z_res, _, hz⟩ := exists_mRestrictEq k M hk hd (x := v 2)
  exact ⟨x_res, hx.2.1, y_res, hy.2.1, z_res, hz.2.1, hx, hy, hz, mWRun_dfaAdd_iff hk M hd hx hy hz⟩

/-- Provability in `T_k_ind k` of repaired `lemma_for_basic_automata`(iv). -/
theorem hilbertProves_basicAutoPart4_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutoPart4Sentence k) :=
  basicAuto_2var_of_sem hk (basicAutoPart4Body k)
    (fun M _ _ _ _ _ _ _ hd hx hy ↦ mWRun_dfaVp_iff hk M hd hx hy)
    (fun _ _ x y d ↦ realize_basicAutoPart4Body k x y d)

/-- Provability in `T_k_ind k` of `lemma_for_basic_automata`(v). -/
theorem hilbertProves_basicAutoPart5_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutoPart5Sentence k) :=
  basicAuto_2var_of_sem hk (basicAutoPart5Body k)
    (fun M _ _ _ _ _ _ _ hd hx hy ↦ mWRun_dfaLe_iff hk M hd hx hy)
    (fun _ _ x y d ↦ realize_basicAutoPart5Body k x y d)

theorem hilbertProves_basicAutoPart1 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutoPart1Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_basicAutoPart1_ind hk)
theorem hilbertProves_basicAutoPart2 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutoPart2Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_basicAutoPart2_ind hk)
theorem hilbertProves_basicAutoPart3 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutoPart3Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_basicAutoPart3_ind hk)
theorem hilbertProves_basicAutoPart4 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutoPart4Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_basicAutoPart4_ind hk)
theorem hilbertProves_basicAutoPart5 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutoPart5Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_basicAutoPart5_ind hk)

/-- Full 5-part `lemma_for_basic_automata` (with repaired part (iv)) proved syntactically in
`T_k_ind k` (`2 ≤ k`). -/
theorem lemma_for_basic_automata_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (basicAutomataSentence k) := by
  rw [basicAutomataSentence_def]
  exact .and_intro (.and_intro (.and_intro (.and_intro (hilbertProves_basicAutoPart1_ind hk)
    (hilbertProves_basicAutoPart2_ind hk)) (hilbertProves_basicAutoPart3_ind hk))
    (hilbertProves_basicAutoPart4_ind hk)) (hilbertProves_basicAutoPart5_ind hk)

/-- Full 5-part `lemma_for_basic_automata` (with repaired part (iv)) lifted syntactically to
`T_k k` (`2 ≤ k`). -/
theorem lemma_for_basic_automata {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (basicAutomataSentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (lemma_for_basic_automata_ind hk)

end BasicAutomataSyntactic

end Papers.arxiv_2605_28408
