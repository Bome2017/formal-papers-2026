module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import Mathlib.Order.PiLex
public import Papers.arxiv_2609_10551.Algorithms

/-!
# NSGA-II Multi-Objective Optimization Framework and Post-Processing Selection for EVTradeMatch

Formalization of Section 4.7 (Section 4.7.1) Algorithm 1 (`\label{alg:pg-nsga2-main}`), dominance
and tie-breaking criteria, Pareto-front output `\mathcal{F}^\star`, and post-processing balanced
and single-objective selection (`\label{pareto-analysis}`) in Rahman--Barros--Jurdak--Koggalahewa
(*EVTradeMatch: A Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading*,
arXiv:2609.10551):

1. **Four-objective minimization vector, Pareto dominance & lexicographic tie-breaking**:
   `evObjectiveVec`, `evDominates`, `evDominates_iff_lt_evObjectiveVec`, `evTieBreak`,
   `evTieBreak_iff_piLex`, and strict partial order / transitivity properties.
2. **Deterministic preference order & Algorithm 1 (`\label{alg:pg-nsga2-main}`)**:
   `sessionLinearOrder`, `sessionSetFinsetOrder`, `evPrefOrder`, `evPrefOrder_lt_of_evTieBreak`,
   `nsga2InitPop`, `evTournamentWinner`, `nsga2GenerationStep`, `nsga2Run`, and `nsga2FinalFront`,
   with unconditional feasibility (`IsSessionSetFeasible`, `IsMilpFeasible`,
   `totalViolation = 0`), lexicographic tie-breaking (`nsga2GenerationStep_tieBreak`), Pareto-front
   characterization, non-emptiness, antichain property, elitist front preservation, and cardinality
   bounds.
3. **Post-processing selection (`\label{pareto-analysis}`)**: `balancedCompositeScore`,
   `IsBalancedWeights`, `balancedSelection_isEfficient_and_mem_front`,
   `balancedSelection_isEfficient_of_isBalancedWeights`, objective-specific Pareto representative
   theorems (`bestF1OnFront_isEfficient`--`bestF4OnFront_isEfficient`), and a concrete sharpness
   witness showing single-objective whole-population optimization yields only `IsWeaklyEfficient`.
4. **Multi-generation concrete witness**: `nsga2WitnessInstance`, `exampleBalancedWeights`, and
   `nsga2MultiGen_witness` exercising an infeasible `offspringGen`, repair, elitism across
   generations, a 2-point Pareto front trade-off, zero violations, and balanced compromise
   selection.

## Main declarations

- `Papers.arxiv_2609_10551.evObjectiveVec`, `Papers.arxiv_2609_10551.evDominates`,
  `Papers.arxiv_2609_10551.evDominates_iff_lt_evObjectiveVec`,
  `Papers.arxiv_2609_10551.evTieBreak`, `Papers.arxiv_2609_10551.evTieBreak_iff_piLex`.
- `Papers.arxiv_2609_10551.sessionLinearOrder`,
  `Papers.arxiv_2609_10551.sessionSetFinsetOrder`, `Papers.arxiv_2609_10551.evPrefKey`,
  `Papers.arxiv_2609_10551.evPrefOrder`, `Papers.arxiv_2609_10551.evPrefOrder_le_iff`,
  `Papers.arxiv_2609_10551.evPrefOrder_lt_of_evTieBreak`,
  `Papers.arxiv_2609_10551.evTournamentWinner`, `Papers.arxiv_2609_10551.nsga2InitPop`,
  `Papers.arxiv_2609_10551.nsga2GenerationStep`, `Papers.arxiv_2609_10551.nsga2Run`,
  `Papers.arxiv_2609_10551.nsga2FinalFront`.
- `Papers.arxiv_2609_10551.nsga2InitPop_feasible`,
  `Papers.arxiv_2609_10551.nsga2GenerationStep_feasible`,
  `Papers.arxiv_2609_10551.nsga2GenerationStep_tieBreak`,
  `Papers.arxiv_2609_10551.nsga2Run_feasible`,
  `Papers.arxiv_2609_10551.nsga2FinalFront_feasible`,
  `Papers.arxiv_2609_10551.mem_nsga2FinalFront_iff_isEfficient`,
  `Papers.arxiv_2609_10551.nsga2FinalFront_nonempty`,
  `Papers.arxiv_2609_10551.nsga2FinalFront_antichain`,
  `Papers.arxiv_2609_10551.nsga2GenerationStep_elitism`,
  `Papers.arxiv_2609_10551.card_nsga2Run_le`.
- `Papers.arxiv_2609_10551.balancedCompositeScore`,
  `Papers.arxiv_2609_10551.IsBalancedWeights`,
  `Papers.arxiv_2609_10551.balancedSelection_isEfficient_and_mem_front`,
  `Papers.arxiv_2609_10551.balancedSelection_isEfficient_of_isBalancedWeights`,
  `Papers.arxiv_2609_10551.bestF1OnFront_isEfficient`,
  `Papers.arxiv_2609_10551.bestF2OnFront_isEfficient`,
  `Papers.arxiv_2609_10551.bestF3OnFront_isEfficient`,
  `Papers.arxiv_2609_10551.bestF4OnFront_isEfficient`,
  `Papers.arxiv_2609_10551.singleObjWholePop_weaklyEfficient_not_efficient_witness`.
- `Papers.arxiv_2609_10551.nsga2WitnessInstance`,
  `Papers.arxiv_2609_10551.exampleBalancedWeights`,
  `Papers.arxiv_2609_10551.exampleBalancedWeights_isBalanced`,
  `Papers.arxiv_2609_10551.nsga2MultiGen_witness`,
  `Papers.arxiv_2609_10551.nsga2TieBreakAndTournament_witness`.

## Source correspondence

* Section 4.7 (PG-NSGA-II, Section 4.7.1): Algorithm 1 (main PG-NSGA-II loop),
  Dominance and Tie-Breaking, and Final Pareto-Front Output (Pareto-front analysis).
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2609_10551

/-! ### 1. Four-objective minimization vector, Pareto dominance, and tie-breaking -/

section DominanceAndTieBreaking
variable {C S K : Type*} {T : ℕ}

/-- Four-objective minimization vector `(-f₁(M), -f₂(M), f₃(M), -f₄(M)) : Fin 4 → ℝ` converting
`(max f₁, max f₂, min f₃, max f₄)` to minimization form. -/
noncomputable def evObjectiveVec (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : Fin 4 → ℝ :=
  ![-(sessionSetMatchCount M), -(sessionSetTransferredEnergy inst M),
    sessionSetMobilityCost inst M, -(sessionSetSuitability inst M)]

lemma evObjectiveVec_def (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    evObjectiveVec inst M = ![-(sessionSetMatchCount M), -(sessionSetTransferredEnergy inst M),
      sessionSetMobilityCost inst M, -(sessionSetSuitability inst M)] := rfl
@[simp, grind =] lemma evObjectiveVec_zero (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : evObjectiveVec inst M 0 = -(sessionSetMatchCount M) := rfl
@[simp, grind =] lemma evObjectiveVec_one (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    evObjectiveVec inst M 1 = -(sessionSetTransferredEnergy inst M) := rfl
@[simp, grind =] lemma evObjectiveVec_two (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    evObjectiveVec inst M 2 = sessionSetMobilityCost inst M := rfl
@[simp, grind =] lemma evObjectiveVec_three (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    evObjectiveVec inst M 3 = -(sessionSetSuitability inst M) := rfl

/-- Four-objective Pareto dominance criterion: `M₁` dominates `M₂` iff `M₁` is no worse than `M₂`
in `(f₁, f₂, f₃, f₄)` (higher `f₁, f₂, f₄`, lower `f₃`) and strictly better in at least one. -/
def evDominates (inst : TradingInstance C S K T) (M₁ M₂ : Finset (Session C S K T)) : Prop :=
  sessionSetMatchCount M₂ ≤ sessionSetMatchCount M₁ ∧
    sessionSetTransferredEnergy inst M₂ ≤ sessionSetTransferredEnergy inst M₁ ∧
    sessionSetMobilityCost inst M₁ ≤ sessionSetMobilityCost inst M₂ ∧
    sessionSetSuitability inst M₂ ≤ sessionSetSuitability inst M₁ ∧
    (sessionSetMatchCount M₂ < sessionSetMatchCount M₁ ∨
      sessionSetTransferredEnergy inst M₂ < sessionSetTransferredEnergy inst M₁ ∨
      sessionSetMobilityCost inst M₁ < sessionSetMobilityCost inst M₂ ∨
      sessionSetSuitability inst M₂ < sessionSetSuitability inst M₁)

lemma evDominates_def (inst : TradingInstance C S K T) (M₁ M₂ : Finset (Session C S K T)) :
    evDominates inst M₁ M₂ = (sessionSetMatchCount M₂ ≤ sessionSetMatchCount M₁ ∧
      sessionSetTransferredEnergy inst M₂ ≤ sessionSetTransferredEnergy inst M₁ ∧
      sessionSetMobilityCost inst M₁ ≤ sessionSetMobilityCost inst M₂ ∧
      sessionSetSuitability inst M₂ ≤ sessionSetSuitability inst M₁ ∧
      (sessionSetMatchCount M₂ < sessionSetMatchCount M₁ ∨
        sessionSetTransferredEnergy inst M₂ < sessionSetTransferredEnergy inst M₁ ∨
        sessionSetMobilityCost inst M₁ < sessionSetMobilityCost inst M₂ ∨
        sessionSetSuitability inst M₂ < sessionSetSuitability inst M₁)) := rfl

/-- Exact equivalence between paper Pareto dominance `evDominates` and strict product order
`evObjectiveVec inst M₁ < evObjectiveVec inst M₂` in `Pi.preorder`. -/
@[simp, grind =] theorem evDominates_iff_lt_evObjectiveVec (inst : TradingInstance C S K T)
    (M₁ M₂ : Finset (Session C S K T)) :
    evDominates inst M₁ M₂ ↔ evObjectiveVec inst M₁ < evObjectiveVec inst M₂ := by
  rw [evDominates_def, Pi.lt_def, Pi.le_def]; constructor
  · rintro ⟨h1, h2, h3, h4, hlt⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      exacts [neg_le_neg h1, neg_le_neg h2, h3, neg_le_neg h4]
    · rcases hlt with h | h | h | h
      exacts [⟨0, neg_lt_neg h⟩, ⟨1, neg_lt_neg h⟩, ⟨2, h⟩, ⟨3, neg_lt_neg h⟩]
  · rintro ⟨hle, i, hi⟩
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    simp only [evObjectiveVec_zero, evObjectiveVec_one, evObjectiveVec_two, evObjectiveVec_three,
      neg_le_neg_iff] at h0 h1 h2 h3
    refine ⟨h0, h1, h2, h3, ?_⟩; fin_cases i
    exacts [Or.inl (neg_lt_neg_iff.mp hi), Or.inr (Or.inl (neg_lt_neg_iff.mp hi)),
      Or.inr (Or.inr (Or.inl hi)), Or.inr (Or.inr (Or.inr (neg_lt_neg_iff.mp hi)))]

/-- Irreflexivity of `evDominates`. -/
theorem evDominates_irrefl (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    ¬ evDominates inst M M := by rw [evDominates_iff_lt_evObjectiveVec]; exact lt_irrefl _
/-- Asymmetry of `evDominates`. -/
theorem evDominates_asymm {inst : TradingInstance C S K T} {M₁ M₂ : Finset (Session C S K T)}
    (h : evDominates inst M₁ M₂) : ¬ evDominates inst M₂ M₁ := by
  rw [evDominates_iff_lt_evObjectiveVec] at h ⊢; exact lt_asymm h
/-- Transitivity of `evDominates`. -/
theorem evDominates_trans {inst : TradingInstance C S K T} {M₁ M₂ M₃ : Finset (Session C S K T)}
    (h₁₂ : evDominates inst M₁ M₂) (h₂₃ : evDominates inst M₂ M₃) : evDominates inst M₁ M₃ := by
  rw [evDominates_iff_lt_evObjectiveVec] at h₁₂ h₂₃ ⊢; exact h₁₂.trans h₂₃

/-- Lexicographic tie-breaking preference `higher f₁ ≻ higher f₂ ≻ lower f₃ ≻ higher f₄` used when
two solutions share both non-dominated rank and crowding distance. -/
def evTieBreak (inst : TradingInstance C S K T) (M₁ M₂ : Finset (Session C S K T)) : Prop :=
  sessionSetMatchCount M₂ < sessionSetMatchCount M₁ ∨
    (sessionSetMatchCount M₂ = sessionSetMatchCount M₁ ∧
      (sessionSetTransferredEnergy inst M₂ < sessionSetTransferredEnergy inst M₁ ∨
        (sessionSetTransferredEnergy inst M₂ = sessionSetTransferredEnergy inst M₁ ∧
          (sessionSetMobilityCost inst M₁ < sessionSetMobilityCost inst M₂ ∨
            (sessionSetMobilityCost inst M₁ = sessionSetMobilityCost inst M₂ ∧
              sessionSetSuitability inst M₂ < sessionSetSuitability inst M₁)))))

lemma evTieBreak_def (inst : TradingInstance C S K T) (M₁ M₂ : Finset (Session C S K T)) :
    evTieBreak inst M₁ M₂ = (sessionSetMatchCount M₂ < sessionSetMatchCount M₁ ∨
      (sessionSetMatchCount M₂ = sessionSetMatchCount M₁ ∧
        (sessionSetTransferredEnergy inst M₂ < sessionSetTransferredEnergy inst M₁ ∨
          (sessionSetTransferredEnergy inst M₂ = sessionSetTransferredEnergy inst M₁ ∧
            (sessionSetMobilityCost inst M₁ < sessionSetMobilityCost inst M₂ ∨
              (sessionSetMobilityCost inst M₁ = sessionSetMobilityCost inst M₂ ∧
                sessionSetSuitability inst M₂ < sessionSetSuitability inst M₁)))))) := rfl

/-- Exact equivalence between `evTieBreak` and the standard lexicographic order `Pi.Lex` on
`evObjectiveVec`. -/
@[simp, grind =] theorem evTieBreak_iff_piLex (inst : TradingInstance C S K T)
    (M₁ M₂ : Finset (Session C S K T)) :
    evTieBreak inst M₁ M₂ ↔
      Pi.Lex (· < ·) (· < ·) (evObjectiveVec inst M₁) (evObjectiveVec inst M₂) := by
  rw [evTieBreak_def, Pi.Lex]; constructor
  · rintro (h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4⟩⟩⟩)
    · exact ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1), neg_lt_neg h1⟩
    · refine ⟨1, fun j hj ↦ ?_, neg_lt_neg h2⟩
      fin_cases j
      · exact congrArg Neg.neg e1.symm
      all_goals exact absurd hj (by decide)
    · refine ⟨2, fun j hj ↦ ?_, h3⟩
      fin_cases j
      · exact congrArg Neg.neg e1.symm
      · exact congrArg Neg.neg e2.symm
      all_goals exact absurd hj (by decide)
    · refine ⟨3, fun j hj ↦ ?_, neg_lt_neg h4⟩
      fin_cases j
      exacts [congrArg Neg.neg e1.symm, congrArg Neg.neg e2.symm, e3, absurd hj (by decide)]
  · rintro ⟨i, heq, hlt⟩; fin_cases i
    · exact Or.inl (neg_lt_neg_iff.mp hlt)
    · exact Or.inr ⟨(neg_inj.mp (heq 0 (by decide))).symm, Or.inl (neg_lt_neg_iff.mp hlt)⟩
    · exact Or.inr ⟨(neg_inj.mp (heq 0 (by decide))).symm,
        Or.inr ⟨(neg_inj.mp (heq 1 (by decide))).symm, Or.inl hlt⟩⟩
    · exact Or.inr ⟨(neg_inj.mp (heq 0 (by decide))).symm,
        Or.inr ⟨(neg_inj.mp (heq 1 (by decide))).symm,
          Or.inr ⟨heq 2 (by decide), neg_lt_neg_iff.mp hlt⟩⟩⟩

/-- Strict Pareto dominance implies lexicographic preference `evTieBreak`. -/
theorem evTieBreak_of_evDominates {inst : TradingInstance C S K T}
    {M₁ M₂ : Finset (Session C S K T)} (h : evDominates inst M₁ M₂) : evTieBreak inst M₁ M₂ := by
  rw [evTieBreak_iff_piLex]
  exact Pi.lex_lt_of_lt wellFounded_lt ((evDominates_iff_lt_evObjectiveVec inst M₁ M₂).mp h)
/-- Irreflexivity of `evTieBreak`. -/
theorem evTieBreak_irrefl (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    ¬ evTieBreak inst M M := by
  rw [evTieBreak_iff_piLex]; rintro ⟨i, _, hi⟩; exact lt_irrefl _ hi
/-- Transitivity of `evTieBreak`. -/
theorem evTieBreak_trans {inst : TradingInstance C S K T} {M₁ M₂ M₃ : Finset (Session C S K T)}
    (h₁₂ : evTieBreak inst M₁ M₂) (h₂₃ : evTieBreak inst M₂ M₃) : evTieBreak inst M₁ M₃ := by
  rw [evTieBreak_iff_piLex] at h₁₂ h₂₃ ⊢
  obtain ⟨i, hi_eq, hi_lt⟩ := h₁₂; obtain ⟨j, hj_eq, hj_lt⟩ := h₂₃
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k (hk.trans hij)),
      by rw [← hj_eq i hij]; exact hi_lt⟩
  · exact ⟨i, fun k hk ↦ (hi_eq k hk).trans (hj_eq k hk), hi_lt.trans hj_lt⟩
  · exact ⟨j, fun k hk ↦ (hi_eq k (hk.trans hji)).trans (hj_eq k hk),
      by rw [hi_eq j hji]; exact hj_lt⟩

end DominanceAndTieBreaking

/-! ### 2. Deterministic linear order on session sets and Algorithm 1 -/

section Algorithm1Nsga2

section SessionSetOrder
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Deterministic `LinearOrder` on `Session C S K T` matching `sessionTieLe` (lexicographic order
on `(consumer, provider, wcp, slot)`). -/
@[instance_reducible] noncomputable def sessionLinearOrder : LinearOrder (Session C S K T) := by
  classical
  refine LinearOrder.lift' (β := C ×ₗ S ×ₗ K ×ₗ Fin T)
    (fun s ↦ toLex (s.consumer, toLex (s.provider, toLex (s.wcp, s.slot)))) fun s₁ s₂ h ↦ ?_
  exact Session.ext (congrArg (fun x ↦ (ofLex x).1) h)
    (congrArg (fun x ↦ (ofLex (ofLex x).2).1) h)
    (congrArg (fun x ↦ (ofLex (ofLex (ofLex x).2).2).1) h)
    (congrArg (fun x ↦ (ofLex (ofLex (ofLex x).2).2).2) h)

/-- Canonical sorted list representation of `M : Finset (Session C S K T)` under `sessionTieLe`. -/
noncomputable def sessionSetSorted (M : Finset (Session C S K T)) : List (Session C S K T) := by
  classical exact M.sort sessionTieLe
lemma sessionSetSorted_def (M : Finset (Session C S K T)) :
    sessionSetSorted M = (by classical exact M.sort sessionTieLe) := rfl

/-- Injectivity of `sessionSetSorted`. -/
theorem sessionSetSorted_injective :
    Function.Injective (sessionSetSorted (C := C) (S := S) (K := K) (T := T)) := by
  classical
  intro M₁ M₂ h; ext s
  have h1 : s ∈ sessionSetSorted M₁ ↔ s ∈ M₁ := by
    rw [sessionSetSorted_def]; exact Finset.mem_sort _
  have h2 : s ∈ sessionSetSorted M₂ ↔ s ∈ M₂ := by
    rw [sessionSetSorted_def]; exact Finset.mem_sort _
  rw [← h1, h, h2]

/-- Deterministic `LinearOrder` on `Finset (Session C S K T)` induced by lexicographic comparison
of `sessionSetSorted` using `sessionLinearOrder`, supplying the tie-breaker for
`Multiobjective.nsga2Select`. -/
@[instance_reducible]
noncomputable def sessionSetFinsetOrder : LinearOrder (Finset (Session C S K T)) :=
  @LinearOrder.lift' (Finset (Session C S K T)) (List (Session C S K T))
    (@List.instLinearOrder _ sessionLinearOrder) sessionSetSorted sessionSetSorted_injective

end SessionSetOrder

section PreferenceOrder
variable {C S K : Type*} {T : ℕ}

/-- Key embedding `Finset (Session C S K T)` into `Lex (Fin 4 → ℝ) ×ₗ List (Session C S K T)`
so that `evTieBreak` (`higher f₁ ≻ higher f₂ ≻ lower f₃ ≻ higher f₄`) takes strict precedence over
deterministic canonical session-ID tie-breaking. -/
noncomputable def evPrefKey (inst : TradingInstance C S K T) [LinearOrder C] [LinearOrder S]
    [LinearOrder K] (M : Finset (Session C S K T)) :
    Lex (Fin 4 → ℝ) ×ₗ List (Session C S K T) :=
  toLex (toLex (evObjectiveVec inst M), sessionSetSorted M)

/-- Injectivity of `evPrefKey inst`. -/
theorem evPrefKey_injective (inst : TradingInstance C S K T) [LinearOrder C] [LinearOrder S]
    [LinearOrder K] : Function.Injective (evPrefKey inst) := fun _ _ h ↦
  sessionSetSorted_injective (congrArg (fun x ↦ (ofLex x).2) h)

/-- Priority linear order on `Finset (Session C S K T)` for NSGA-II rank/crowding tie-breaking:
prefers higher `f₁`, higher `f₂`, lower `f₃`, higher `f₄`, and finally `sessionSetFinsetOrder`. -/
@[instance_reducible]
noncomputable def evPrefOrder (inst : TradingInstance C S K T) [LinearOrder C] [LinearOrder S]
    [LinearOrder K] : LinearOrder (Finset (Session C S K T)) :=
  @LinearOrder.lift' (Finset (Session C S K T))
    (Lex (Fin 4 → ℝ) ×ₗ List (Session C S K T))
    (@Prod.Lex.instLinearOrder _ _ inferInstance (@List.instLinearOrder _ sessionLinearOrder))
    (evPrefKey inst) (evPrefKey_injective inst)

/-- Exact equivalence between `evPrefOrder inst` and lexicographic preference `evTieBreak` refined
by `sessionSetFinsetOrder`. -/
theorem evPrefOrder_le_iff (inst : TradingInstance C S K T) [LinearOrder C] [LinearOrder S]
    [LinearOrder K] (M₁ M₂ : Finset (Session C S K T)) :
    (evPrefOrder inst).le M₁ M₂ ↔ evTieBreak inst M₁ M₂ ∨
      (evObjectiveVec inst M₁ = evObjectiveVec inst M₂ ∧ sessionSetFinsetOrder.le M₁ M₂) := by
  let _ : LinearOrder (Session C S K T) := sessionLinearOrder
  change evPrefKey inst M₁ ≤ evPrefKey inst M₂ ↔ _
  rw [evPrefKey, evPrefKey, Prod.Lex.toLex_le_toLex]
  refine or_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [evTieBreak_iff_piLex]; exact Iff.rfl
  · exact ⟨fun h ↦ congrArg ofLex h, fun h ↦ congrArg toLex h⟩

/-- Whenever `evTieBreak inst M₁ M₂`, `M₁` strictly precedes `M₂` in `evPrefOrder inst`. -/
theorem evPrefOrder_lt_of_evTieBreak (inst : TradingInstance C S K T) [LinearOrder C]
    [LinearOrder S] [LinearOrder K] {M₁ M₂ : Finset (Session C S K T)}
    (h : evTieBreak inst M₁ M₂) : (evPrefOrder inst).lt M₁ M₂ := by
  rw [@lt_iff_le_not_ge _ (evPrefOrder inst).toPreorder]
  refine ⟨(evPrefOrder_le_iff inst M₁ M₂).mpr (Or.inl h), ?_⟩
  rw [evPrefOrder_le_iff]; rintro (h21 | ⟨heq, _⟩)
  · exact evTieBreak_irrefl inst M₁ (evTieBreak_trans h h21)
  · have hlex := (evTieBreak_iff_piLex inst M₁ M₂).mp h
    rw [heq] at hlex
    exact evTieBreak_irrefl inst M₁ ((evTieBreak_iff_piLex inst M₁ M₁).mpr hlex)

end PreferenceOrder

section TournamentSelection
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Deterministic binary tournament selection: compares two parents in `P` via
`Multiobjective.nsga2Le` under `evPrefOrder inst`, picking lower non-dominated rank, then higher
crowding distance, then `evTieBreak`. -/
noncomputable def evTournamentWinner (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) (M₁ M₂ : Finset (Session C S K T)) :
    Finset (Session C S K T) := by
  classical
  exact if @Multiobjective.nsga2Le (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁ M₂ then M₁ else M₂

lemma evTournamentWinner_def (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) (M₁ M₂ : Finset (Session C S K T)) :
    evTournamentWinner inst P M₁ M₂ = (by
      classical
      exact if @Multiobjective.nsga2Le (Finset (Session C S K T)) (Fin 4)
          (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁ M₂ then M₁ else M₂) := rfl

/-- The winner of binary tournament selection is one of the two sampled parents. -/
theorem evTournamentWinner_mem (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) (M₁ M₂ : Finset (Session C S K T)) :
    evTournamentWinner inst P M₁ M₂ = M₁ ∨ evTournamentWinner inst P M₁ M₂ = M₂ := by
  classical
  rw [evTournamentWinner_def]; split_ifs <;> simp

/-- If `M₁` has strictly smaller non-dominated rank than `M₂`, `evTournamentWinner` returns `M₁`. -/
theorem evTournamentWinner_rank_lt (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) {M₁ M₂ : Finset (Session C S K T)}
    (hrank : Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₁ <
      Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₂) :
    evTournamentWinner inst P M₁ M₂ = M₁ := by
  classical
  rw [evTournamentWinner_def, ite_eq_left_iff]
  intro h; exfalso; apply h
  exact (@Multiobjective.nsga2Le_iff (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁ M₂).mpr (Or.inl hrank)

/-- If `M₁` and `M₂` have the same rank and `M₁` has strictly greater within-layer crowding
distance than `M₂`, `evTournamentWinner` returns `M₁`. -/
theorem evTournamentWinner_crowding_gt (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) {M₁ M₂ : Finset (Session C S K T)}
    (hrank : Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₁ =
      Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₂)
    (hcr : @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₂ <
      @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁) :
    evTournamentWinner inst P M₁ M₂ = M₁ := by
  classical
  rw [evTournamentWinner_def, ite_eq_left_iff]
  intro h; exfalso; apply h
  exact (@Multiobjective.nsga2Le_iff (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁ M₂).mpr
      (Or.inr ⟨hrank, Or.inl hcr⟩)

/-- If `M₁` and `M₂` share both non-dominated rank and crowding distance and `evTieBreak inst M₁ M₂`
holds, `evTournamentWinner` returns `M₁`. -/
theorem evTournamentWinner_tieBreak (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) {M₁ M₂ : Finset (Session C S K T)}
    (hrank : Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₁ =
      Multiobjective.nonDominatedRank P (evObjectiveVec inst) M₂)
    (hcr : @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₂ =
      @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁)
    (htie : evTieBreak inst M₁ M₂) :
    evTournamentWinner inst P M₁ M₂ = M₁ := by
  classical
  rw [evTournamentWinner_def, ite_eq_left_iff]
  intro h; exfalso; apply h
  exact (@Multiobjective.nsga2Le_iff (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance P (evObjectiveVec inst) M₁ M₂).mpr
      (Or.inr ⟨hrank, Or.inr ⟨hcr, (evPrefOrder_le_iff inst M₁ M₂).mpr (Or.inl htie)⟩⟩)

end TournamentSelection

section InitAndEvolution
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Specification of a single initial candidate construction run. -/
structure InitCandidateSpec (C S K : Type*) (T : ℕ) where
  /-- Scoring mode passed to `constructInitialCandidateFromList`. -/
  mode : ScoringMode
  /-- Maximum energy normalization factor `eMax`. -/
  eMax : ℝ
  /-- Tie-perturbation / noise function `eps`. -/
  eps : Session C S K T → ℝ
  /-- Consumer visitation order `order : List C`. -/
  order : List C

omit [Fintype C] in
/-- Intermediate initial population `P₀^{init}` built by session-selection construction. -/
noncomputable def nsga2InitRawPop (inst : TradingInstance C S K T)
    (specs : List (InitCandidateSpec C S K T)) : List (Finset (Session C S K T)) :=
  specs.map fun sp ↦ constructInitialCandidateFromList inst sp.mode sp.eMax sp.eps sp.order
omit [Fintype C] in
lemma nsga2InitRawPop_def (inst : TradingInstance C S K T)
    (specs : List (InitCandidateSpec C S K T)) : nsga2InitRawPop inst specs =
      specs.map fun sp ↦ constructInitialCandidateFromList inst sp.mode sp.eMax sp.eps sp.order :=
  rfl

/-- Repaired initial population `P₀`: constructs `P₀^{init}` via `nsga2InitRawPop` and applies
`repairFeasibility` to each candidate. -/
noncomputable def nsga2InitPop (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) : Finset (Finset (Session C S K T)) :=
  ((nsga2InitRawPop inst specs).map fun M ↦ repairFeasibility inst lam mu M.toList).toFinset
lemma nsga2InitPop_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) : nsga2InitPop inst lam mu specs =
      ((nsga2InitRawPop inst specs).map fun M ↦
        repairFeasibility inst lam mu M.toList).toFinset := rfl

/-- Membership characterization for `nsga2InitPop`. -/
@[simp, grind =] theorem mem_nsga2InitPop_iff (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) (M : Finset (Session C S K T)) :
    M ∈ nsga2InitPop inst lam mu specs ↔ ∃ sp ∈ specs, repairFeasibility inst lam mu
      (constructInitialCandidateFromList inst sp.mode sp.eMax sp.eps sp.order).toList = M := by
  simp [nsga2InitPop_def, nsga2InitRawPop_def]

/-- Because `constructInitialCandidateFromList` yields feasible sets and `repairFeasibility` is
idempotent on feasible sets, `nsga2InitPop` coincides with
`(nsga2InitRawPop inst specs).toFinset`. -/
theorem nsga2InitPop_eq_raw_toFinset (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) :
    nsga2InitPop inst lam mu specs = (nsga2InitRawPop inst specs).toFinset := by
  ext M; rw [mem_nsga2InitPop_iff, nsga2InitRawPop_def, List.mem_toFinset, List.mem_map]
  refine exists_congr fun sp ↦ and_congr_right fun _ ↦ ?_
  rw [repairFeasibility_eq_of_isSessionSetFeasible inst lam mu (Finset.toList_toFinset _)
    (constructInitialCandidateFromList_isSessionSetFeasible inst sp.mode sp.eMax sp.eps sp.order)]

/-- Every member of `nsga2InitPop` satisfies `IsSessionSetFeasible`, `IsMilpFeasible`, and
`totalViolation = 0`. -/
theorem nsga2InitPop_feasible (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) {M : Finset (Session C S K T)}
    (hM : M ∈ nsga2InitPop inst lam mu specs) :
    IsSessionSetFeasible inst M ∧ IsMilpFeasible inst (sessionIndicator M) ∧
      totalViolation inst M.toList = 0 := by
  obtain ⟨sp, _, rfl⟩ := (mem_nsga2InitPop_iff inst lam mu specs M).mp hM
  exact ⟨repairFeasibility_isSessionSetFeasible inst lam mu _,
    repairFeasibility_isMilpFeasible inst lam mu _, totalViolation_repairFeasibility inst lam mu _⟩

/-- Whenever `specs` is nonempty, `nsga2InitPop` is nonempty. -/
theorem nsga2InitPop_nonempty (inst : TradingInstance C S K T) (lam mu : ℝ)
    {specs : List (InitCandidateSpec C S K T)} (hne : specs ≠ []) :
    (nsga2InitPop inst lam mu specs).Nonempty := by
  obtain ⟨sp, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨_, (mem_nsga2InitPop_iff inst lam mu (sp :: rest) _).mpr ⟨sp, List.mem_cons_self, rfl⟩⟩

/-- Cardinality of `nsga2InitPop` is bounded by `specs.length`. -/
theorem card_nsga2InitPop_le (inst : TradingInstance C S K T) (lam mu : ℝ)
    (specs : List (InitCandidateSpec C S K T)) :
    (nsga2InitPop inst lam mu specs).card ≤ specs.length := by
  rw [nsga2InitPop_def, nsga2InitRawPop_def]; exact (List.toFinset_card_le _).trans (by simp)

/-- Repaired offspring population `P_off^{rep}`: applies `repairFeasibility` to every raw
offspring list produced by `offspringGen P`. -/
noncomputable def nsga2RepairedOffspring (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) : Finset (Finset (Session C S K T)) :=
  ((offspringGen P).map fun x ↦ repairFeasibility inst lam mu x).toFinset
lemma nsga2RepairedOffspring_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) : nsga2RepairedOffspring inst lam mu offspringGen P =
      ((offspringGen P).map fun x ↦ repairFeasibility inst lam mu x).toFinset := rfl

/-- Membership characterization for `nsga2RepairedOffspring`. -/
@[simp, grind =] theorem mem_nsga2RepairedOffspring_iff (inst : TradingInstance C S K T)
    (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) (M : Finset (Session C S K T)) :
    M ∈ nsga2RepairedOffspring inst lam mu offspringGen P ↔
      ∃ x ∈ offspringGen P, repairFeasibility inst lam mu x = M := by
  simp [nsga2RepairedOffspring_def]

/-- Every repaired offspring is unconditionally feasible regardless of `offspringGen`. -/
theorem nsga2RepairedOffspring_feasible (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) {M : Finset (Session C S K T)}
    (hM : M ∈ nsga2RepairedOffspring inst lam mu offspringGen P) :
    IsSessionSetFeasible inst M ∧ IsMilpFeasible inst (sessionIndicator M) ∧
      totalViolation inst M.toList = 0 := by
  obtain ⟨x, _, rfl⟩ := (mem_nsga2RepairedOffspring_iff inst lam mu offspringGen P M).mp hM
  exact ⟨repairFeasibility_isSessionSetFeasible inst lam mu x,
    repairFeasibility_isMilpFeasible inst lam mu x, totalViolation_repairFeasibility inst lam mu x⟩

/-- Constraint-aware fitness evaluation records of a finite population `P`. -/
noncomputable def nsga2EvaluatePop (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) : List (FitnessRecord C S K T) :=
  evaluateFitness inst (P.toList.map Finset.toList)
lemma nsga2EvaluatePop_def (inst : TradingInstance C S K T)
    (P : Finset (Finset (Session C S K T))) :
    nsga2EvaluatePop inst P = evaluateFitness inst (P.toList.map Finset.toList) := rfl

/-- When every individual in `P` is feasible, every fitness record in `nsga2EvaluatePop inst P`
has zero constraint violation and agrees with `evObjectiveVec`. -/
theorem nsga2EvaluatePop_zero_viol_and_obj (inst : TradingInstance C S K T)
    {P : Finset (Finset (Session C S K T))} (hP : ∀ M ∈ P, IsSessionSetFeasible inst M)
    {r : FitnessRecord C S K T} (hr : r ∈ nsga2EvaluatePop inst P) :
    r.viol = 0 ∧ r.f1 = -evObjectiveVec inst r.candidate.toFinset 0 ∧
      r.f2 = -evObjectiveVec inst r.candidate.toFinset 1 ∧
      r.f3 = evObjectiveVec inst r.candidate.toFinset 2 ∧
      r.f4 = -evObjectiveVec inst r.candidate.toFinset 3 := by
  rw [nsga2EvaluatePop_def, evaluateFitness_def, List.mem_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr; rw [List.mem_map] at hx; obtain ⟨M, hM, rfl⟩ := hx
  have hnd := Finset.nodup_toList M
  refine ⟨by rw [totalViolation_eq_zero_iff, Finset.toList_toFinset]
             exact ⟨hnd, hP M (Finset.mem_toList.mp hM)⟩, ?_, ?_, ?_, ?_⟩
  · rw [evalF1_eq_sessionSet_of_nodup hnd]; simp
  · rw [evalF2_eq_sessionSet_of_nodup inst hnd]; simp
  · rw [evalF3_eq_sessionSet_of_nodup inst hnd]; simp
  · rw [evalF4_eq_sessionSet_of_nodup inst hnd]; simp

/-- Combined parent-and-repaired-offspring pool `R_g = P_{g-1} ∪ P_off^{rep}`. -/
noncomputable def nsga2CombinedPool (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) : Finset (Finset (Session C S K T)) :=
  P ∪ nsga2RepairedOffspring inst lam mu offspringGen P
lemma nsga2CombinedPool_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (P : Finset (Finset (Session C S K T))) : nsga2CombinedPool inst lam mu offspringGen P =
      P ∪ nsga2RepairedOffspring inst lam mu offspringGen P := rfl

/-- One NSGA-II generational step: repair offspring, merge `R_g`, and select `min N R_g.card`
individuals via `Multiobjective.nsga2Select` using `evPrefOrder inst`. -/
noncomputable def nsga2GenerationStep (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P : Finset (Finset (Session C S K T))) : Finset (Finset (Session C S K T)) :=
  @Multiobjective.nsga2Select (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance
    (nsga2CombinedPool inst lam mu offspringGen P) (evObjectiveVec inst) N
lemma nsga2GenerationStep_def (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P : Finset (Finset (Session C S K T))) :
    nsga2GenerationStep inst lam mu offspringGen N P =
      @Multiobjective.nsga2Select (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance
        (nsga2CombinedPool inst lam mu offspringGen P) (evObjectiveVec inst) N := rfl

/-- Multi-generation execution of NSGA-II for `G` generations starting from `P₀`. -/
noncomputable def nsga2Run (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P₀ : Finset (Finset (Session C S K T))) : ℕ → Finset (Finset (Session C S K T))
  | 0 => P₀
  | G + 1 => nsga2GenerationStep inst lam mu offspringGen N
      (nsga2Run inst lam mu offspringGen N P₀ G)
@[simp, grind =] lemma nsga2Run_zero (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P₀ : Finset (Finset (Session C S K T))) :
    nsga2Run inst lam mu offspringGen N P₀ 0 = P₀ := rfl
@[simp, grind =] lemma nsga2Run_succ (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P₀ : Finset (Finset (Session C S K T))) (G : ℕ) :
    nsga2Run inst lam mu offspringGen N P₀ (G + 1) =
      nsga2GenerationStep inst lam mu offspringGen N
        (nsga2Run inst lam mu offspringGen N P₀ G) := rfl

end InitAndEvolution

section FinalFront
variable {C S K : Type*} {T : ℕ}

/-- Final Pareto-front output `\mathcal{F}^\star` extracting non-dominated solutions from `P_G`. -/
noncomputable def nsga2FinalFront (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) : Finset (Finset (Session C S K T)) :=
  Multiobjective.frontZero P_G (evObjectiveVec inst)
lemma nsga2FinalFront_def (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) :
    nsga2FinalFront inst P_G = Multiobjective.frontZero P_G (evObjectiveVec inst) := rfl

/-- Exact membership characterization of `nsga2FinalFront`: `M ∈ \mathcal{F}^\star` iff `M ∈ P_G`
and no `M' ∈ P_G` dominates `M` under `evDominates`. -/
@[simp, grind =] theorem mem_nsga2FinalFront_iff (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) (M : Finset (Session C S K T)) :
    M ∈ nsga2FinalFront inst P_G ↔ M ∈ P_G ∧ ∀ M' ∈ P_G, ¬ evDominates inst M' M := by
  simp only [nsga2FinalFront_def, Multiobjective.mem_frontZero_iff,
    evDominates_iff_lt_evObjectiveVec]

/-- Equivalence between membership in `nsga2FinalFront` and Pareto efficiency on `(P_G : Set _)`. -/
theorem mem_nsga2FinalFront_iff_isEfficient (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) (M : Finset (Session C S K T)) :
    M ∈ nsga2FinalFront inst P_G ↔
      Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) M := Multiobjective.mem_frontZero_iff_isEfficient

/-- `nsga2FinalFront inst P_G` is a subset of `P_G`. -/
theorem nsga2FinalFront_subset (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) : nsga2FinalFront inst P_G ⊆ P_G :=
  Multiobjective.frontZero_subset P_G (evObjectiveVec inst)

/-- No two solutions in `nsga2FinalFront` satisfy `evDominates` (Pareto antichain property). -/
theorem nsga2FinalFront_antichain (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) :
    ∀ M₁ ∈ nsga2FinalFront inst P_G, ∀ M₂ ∈ nsga2FinalFront inst P_G,
      ¬ evDominates inst M₁ M₂ := fun M₁ h₁ M₂ h₂ ↦ by
  rw [evDominates_iff_lt_evObjectiveVec]
  exact Multiobjective.frontZero_antichain P_G (evObjectiveVec inst) M₁ h₁ M₂ h₂

/-- `nsga2FinalFront inst P_G` is an `IsAntichain` under `evDominates`. -/
theorem isAntichain_nsga2FinalFront (inst : TradingInstance C S K T)
    (P_G : Finset (Finset (Session C S K T))) :
    IsAntichain (evDominates inst) (nsga2FinalFront inst P_G : Set (Finset (Session C S K T))) :=
  fun M₁ h₁ M₂ h₂ _ ↦ nsga2FinalFront_antichain inst P_G M₁ h₁ M₂ h₂

/-- Whenever `P_G` is nonempty, `nsga2FinalFront inst P_G` is nonempty. -/
theorem nsga2FinalFront_nonempty (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} (hP : P_G.Nonempty) :
    (nsga2FinalFront inst P_G).Nonempty :=
  Multiobjective.frontZero_nonempty_of_nonempty hP (evObjectiveVec inst)

end FinalFront

section EvolutionProperties
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Every generation step preserves global feasibility (`IsSessionSetFeasible`, `IsMilpFeasible`,
and `totalViolation = 0`) with zero feasibility assumptions on `offspringGen`. -/
theorem nsga2GenerationStep_feasible (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) {P : Finset (Finset (Session C S K T))}
    (hP : ∀ M ∈ P, IsSessionSetFeasible inst M) {M : Finset (Session C S K T)}
    (hM : M ∈ nsga2GenerationStep inst lam mu offspringGen N P) :
    IsSessionSetFeasible inst M ∧ IsMilpFeasible inst (sessionIndicator M) ∧
      totalViolation inst M.toList = 0 := by
  have hR : M ∈ nsga2CombinedPool inst lam mu offspringGen P :=
    (@Multiobjective.nsga2Select_subset (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance _ (evObjectiveVec inst) N) hM
  rw [nsga2CombinedPool_def, Finset.mem_union] at hR
  rcases hR with hMP | hMoff
  · have hfeas := hP M hMP
    exact ⟨hfeas, (isMilpFeasible_sessionIndicator_iff inst M).mpr hfeas, by
      rw [totalViolation_eq_zero_iff, Finset.toList_toFinset]
      exact ⟨Finset.nodup_toList M, hfeas⟩⟩
  · exact nsga2RepairedOffspring_feasible inst lam mu offspringGen P hMoff

/-- Every individual across all generations `0 ≤ g ≤ G` of `nsga2Run` satisfies
`IsSessionSetFeasible`, `IsMilpFeasible`, and `totalViolation = 0`. -/
theorem nsga2Run_feasible (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) {P₀ : Finset (Finset (Session C S K T))}
    (hP₀ : ∀ M ∈ P₀, IsSessionSetFeasible inst M) (G : ℕ) {M : Finset (Session C S K T)}
    (hM : M ∈ nsga2Run inst lam mu offspringGen N P₀ G) :
    IsSessionSetFeasible inst M ∧ IsMilpFeasible inst (sessionIndicator M) ∧
      totalViolation inst M.toList = 0 := by
  induction G generalizing M with
  | zero =>
    have hfeas := hP₀ M hM
    exact ⟨hfeas, (isMilpFeasible_sessionIndicator_iff inst M).mpr hfeas, by
      rw [totalViolation_eq_zero_iff, Finset.toList_toFinset]
      exact ⟨Finset.nodup_toList M, hfeas⟩⟩
  | succ g ih =>
    exact nsga2GenerationStep_feasible inst lam mu offspringGen N (fun _ h ↦ (ih h).1) hM

/-- Every solution in `nsga2FinalFront` after `G` generations satisfies `IsSessionSetFeasible`,
`IsMilpFeasible`, and `totalViolation = 0`. -/
theorem nsga2FinalFront_feasible (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) {P₀ : Finset (Finset (Session C S K T))}
    (hP₀ : ∀ M ∈ P₀, IsSessionSetFeasible inst M) (G : ℕ) {M : Finset (Session C S K T)}
    (hM : M ∈ nsga2FinalFront inst (nsga2Run inst lam mu offspringGen N P₀ G)) :
    IsSessionSetFeasible inst M ∧ IsMilpFeasible inst (sessionIndicator M) ∧
      totalViolation inst M.toList = 0 :=
  nsga2Run_feasible inst lam mu offspringGen N hP₀ G (nsga2FinalFront_subset inst _ hM)

/-- Cardinality of one generation step is `min N (nsga2CombinedPool ...).card`. -/
theorem card_nsga2GenerationStep (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P : Finset (Finset (Session C S K T))) :
    (nsga2GenerationStep inst lam mu offspringGen N P).card =
      min N (nsga2CombinedPool inst lam mu offspringGen P).card :=
  @Multiobjective.card_nsga2Select (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance _ (evObjectiveVec inst) N

/-- Cardinality bound across `G` generations: `(nsga2Run ... G).card ≤ N` whenever `0 < G` or
`P₀.card ≤ N`. -/
theorem card_nsga2Run_le (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) (P₀ : Finset (Finset (Session C S K T))) (G : ℕ)
    (h : 0 < G ∨ P₀.card ≤ N) : (nsga2Run inst lam mu offspringGen N P₀ G).card ≤ N := by
  cases G with
  | zero => exact h.elim (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)) id
  | succ g => rw [nsga2Run_succ, card_nsga2GenerationStep]; exact min_le_left _ _

/-- Non-emptiness propagation: when `0 < N` and `P₀.Nonempty`, `nsga2Run` stays nonempty for every
generation `G`. -/
theorem nsga2Run_nonempty (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    {N : ℕ} (hN : 0 < N) {P₀ : Finset (Finset (Session C S K T))} (hP₀ : P₀.Nonempty) (G : ℕ) :
    (nsga2Run inst lam mu offspringGen N P₀ G).Nonempty := by
  induction G with
  | zero => exact hP₀
  | succ g ih =>
    rw [nsga2Run_succ, ← Finset.card_pos, card_nsga2GenerationStep]
    exact lt_min hN (Finset.card_pos.mpr (ih.mono Finset.subset_union_left))

/-- Elitist preservation in `nsga2GenerationStep`: whenever the first front of `R_g` has size at
most `N`, every Pareto-efficient solution of `R_g` survives into `P_g` and the first front of `P_g`
equals that of `R_g`. -/
theorem nsga2GenerationStep_elitism (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    {N : ℕ} {P : Finset (Finset (Session C S K T))}
    (hN : (Multiobjective.frontZero (nsga2CombinedPool inst lam mu offspringGen P)
      (evObjectiveVec inst)).card ≤ N) :
    Multiobjective.frontZero (nsga2CombinedPool inst lam mu offspringGen P) (evObjectiveVec inst) ⊆
        nsga2GenerationStep inst lam mu offspringGen N P ∧
      nsga2FinalFront inst (nsga2GenerationStep inst lam mu offspringGen N P) =
        Multiobjective.frontZero (nsga2CombinedPool inst lam mu offspringGen P)
          (evObjectiveVec inst) :=
  ⟨@Multiobjective.frontZero_subset_nsga2Select (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance _ (evObjectiveVec inst) N hN,
   @Multiobjective.frontZero_nsga2Select_eq_of_le (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance _ (evObjectiveVec inst) N hN⟩

/-- Tie-breaking soundness in `nsga2GenerationStep`: if `M₁, M₂ ∈ R_g` share both non-dominated
rank and crowding distance and `evTieBreak inst M₁ M₂` holds, then `M₁` strictly precedes `M₂` in
`nsga2Sorted` and survival of `M₂` forces survival of `M₁`. -/
theorem nsga2GenerationStep_tieBreak (inst : TradingInstance C S K T) (lam mu : ℝ)
    (offspringGen : Finset (Finset (Session C S K T)) → List (List (Session C S K T)))
    (N : ℕ) {P : Finset (Finset (Session C S K T))} {M₁ M₂ : Finset (Session C S K T)}
    (hM₁ : M₁ ∈ nsga2CombinedPool inst lam mu offspringGen P)
    (hM₂ : M₂ ∈ nsga2CombinedPool inst lam mu offspringGen P)
    (hrank : Multiobjective.nonDominatedRank (nsga2CombinedPool inst lam mu offspringGen P)
        (evObjectiveVec inst) M₁ =
      Multiobjective.nonDominatedRank (nsga2CombinedPool inst lam mu offspringGen P)
        (evObjectiveVec inst) M₂)
    (hcr : @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance (nsga2CombinedPool inst lam mu offspringGen P)
        (evObjectiveVec inst) M₁ =
      @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance (nsga2CombinedPool inst lam mu offspringGen P)
        (evObjectiveVec inst) M₂)
    (htie : evTieBreak inst M₁ M₂) :
    let R := nsga2CombinedPool inst lam mu offspringGen P
    let L := @Multiobjective.nsga2Sorted (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance R (evObjectiveVec inst)
    L.idxOf M₁ < L.idxOf M₂ ∧
      (M₂ ∈ nsga2GenerationStep inst lam mu offspringGen N P →
        M₁ ∈ nsga2GenerationStep inst lam mu offspringGen N P) := by
  classical
  intro R L
  have h1L : M₁ ∈ L := (@Multiobjective.mem_nsga2Sorted (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance R (evObjectiveVec inst) M₁).mpr hM₁
  have h2L : M₂ ∈ L := (@Multiobjective.mem_nsga2Sorted (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance R (evObjectiveVec inst) M₂).mpr hM₂
  have hne : M₁ ≠ M₂ := fun he ↦ evTieBreak_irrefl inst M₁ (he ▸ htie)
  have hltPref : (evPrefOrder inst).lt M₁ M₂ := evPrefOrder_lt_of_evTieBreak inst htie
  have hrank' : Multiobjective.nonDominatedRank R (evObjectiveVec inst) M₁ =
      Multiobjective.nonDominatedRank R (evObjectiveVec inst) M₂ := hrank
  have hcr' : @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance R (evObjectiveVec inst) M₁ =
      @Multiobjective.layerCrowding (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance R (evObjectiveVec inst) M₂ := hcr
  have hle21 : ¬ @Multiobjective.nsga2Le (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance R (evObjectiveVec inst) M₂ M₁ := by
    rw [@Multiobjective.nsga2Le_iff (Finset (Session C S K T)) (Fin 4)
      (evPrefOrder inst) inferInstance R (evObjectiveVec inst)]
    rintro (h | ⟨_, h | ⟨_, h⟩⟩)
    · rw [hrank'] at h; exact lt_irrefl _ h
    · rw [hcr'] at h; exact lt_irrefl _ h
    · exact @not_le_of_gt _ (evPrefOrder inst).toPreorder _ _ hltPref h
  have hidx_lt : L.idxOf M₁ < L.idxOf M₂ := by
    by_contra hge; push Not at hge
    have hlt21 : L.idxOf M₂ < L.idxOf M₁ := lt_of_le_of_ne hge fun heq ↦ hne (by
      have hopt : L[L.idxOf M₁]? = L[L.idxOf M₂]? := congrArg (L[·]?) heq.symm
      rw [List.getElem?_idxOf h1L, List.getElem?_idxOf h2L, Option.some.injEq] at hopt
      exact hopt)
    have hpw := (List.pairwise_iff_getElem.mp
      (@Multiobjective.pairwise_nsga2Sorted (Finset (Session C S K T)) (Fin 4)
        (evPrefOrder inst) inferInstance R (evObjectiveVec inst)))
      (L.idxOf M₂) (L.idxOf M₁) (List.idxOf_lt_length_of_mem h2L)
      (List.idxOf_lt_length_of_mem h1L) hlt21
    rw [List.getElem_idxOf, List.getElem_idxOf] at hpw
    exact hle21 hpw
  refine ⟨hidx_lt, fun hM₂Sel ↦ ?_⟩
  rw [nsga2GenerationStep_def, @Multiobjective.nsga2Select_def (Finset (Session C S K T)) (Fin 4)
    (evPrefOrder inst) inferInstance R (evObjectiveVec inst) N] at hM₂Sel ⊢
  rw [@List.mem_toFinset _ ((evPrefOrder inst).toDecidableEq)] at hM₂Sel ⊢
  change M₁ ∈ L.take N
  rw [List.mem_take_iff_idxOf_lt h1L]
  exact hidx_lt.trans ((List.mem_take_iff_idxOf_lt h2L).mp hM₂Sel)

end EvolutionProperties
end Algorithm1Nsga2

/-! ### 3. Post-processing balanced & single-objective selection (`\label{pareto-analysis}`) -/

section PostProcessingSelection
variable {C S K : Type*} {T : ℕ}

/-- Normalized weighted composite minimization score
`∑ i : Fin 4, w i * (evObjectiveVec inst M i / n i)` for balanced post-processing selection. -/
noncomputable def balancedCompositeScore (w n : Fin 4 → ℝ) (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : ℝ :=
  Multiobjective.normalizedWeightedObj w n (evObjectiveVec inst) M
lemma balancedCompositeScore_def (w n : Fin 4 → ℝ) (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : balancedCompositeScore w n inst M =
      Multiobjective.normalizedWeightedObj w n (evObjectiveVec inst) M := rfl

/-- Explicit four-term expansion of `balancedCompositeScore w n inst M`. -/
theorem balancedCompositeScore_eq_sum (w n : Fin 4 → ℝ) (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) :
    balancedCompositeScore w n inst M = -(w 0 * (sessionSetMatchCount M / n 0)) -
      w 1 * (sessionSetTransferredEnergy inst M / n 1) +
      w 2 * (sessionSetMobilityCost inst M / n 2) -
      w 3 * (sessionSetSuitability inst M / n 3) := by
  rw [balancedCompositeScore_def, Multiobjective.normalizedWeightedObj_apply, Fin.sum_univ_four]
  simp only [evObjectiveVec_zero, evObjectiveVec_one, evObjectiveVec_two, evObjectiveVec_three,
    neg_div, mul_neg]; ring

/-- Weight admissibility predicate for balanced post-processing selection: all objective weights
are strictly positive, and higher priority is given to matching coverage (`w 0`) and transferred
energy (`w 1`) than to mobility cost (`w 2`) and suitability (`w 3`). -/
def IsBalancedWeights (w : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 4, 0 < w i) ∧ w 2 < w 0 ∧ w 3 < w 0 ∧ w 2 < w 1 ∧ w 3 < w 1

lemma isBalancedWeights_def (w : Fin 4 → ℝ) :
    IsBalancedWeights w =
      ((∀ i : Fin 4, 0 < w i) ∧ w 2 < w 0 ∧ w 3 < w 0 ∧ w 2 < w 1 ∧ w 3 < w 1) := rfl
@[simp, grind =] lemma isBalancedWeights_iff (w : Fin 4 → ℝ) :
    IsBalancedWeights w ↔
      (∀ i : Fin 4, 0 < w i) ∧ w 2 < w 0 ∧ w 3 < w 0 ∧ w 2 < w 1 ∧ w 3 < w 1 := Iff.rfl
lemma IsBalancedWeights.pos {w : Fin 4 → ℝ} (hw : IsBalancedWeights w) : ∀ i, 0 < w i := hw.1

/-- Balanced post-processing selection optimality: any minimizer `Mstar ∈ P_G` of
`balancedCompositeScore w n inst` with `0 < w i` and `0 < n i` is Pareto-efficient on `P_G` and
belongs to `nsga2FinalFront inst P_G`. -/
theorem balancedSelection_isEfficient_and_mem_front {w n : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 < n i) (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ P_G)
    (hmin : IsMinOn (balancedCompositeScore w n inst) (P_G : Set (Finset (Session C S K T)))
      Mstar) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧ Mstar ∈ nsga2FinalFront inst P_G := by
  have heff := Multiobjective.isEfficient_of_isMinOn_normalizedWeightedObj hMstar hw hn hmin
  exact ⟨heff, (Multiobjective.mem_frontZero_iff_isEfficient).mpr heff⟩

/-- Specialized Pareto-efficiency and front-membership theorem under `IsBalancedWeights w`. -/
theorem balancedSelection_isEfficient_of_isBalancedWeights {w n : Fin 4 → ℝ}
    (hw : IsBalancedWeights w) (hn : ∀ i, 0 < n i) (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ P_G)
    (hmin : IsMinOn (balancedCompositeScore w n inst) (P_G : Set (Finset (Session C S K T)))
      Mstar) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧ Mstar ∈ nsga2FinalFront inst P_G :=
  balancedSelection_isEfficient_and_mem_front hw.pos hn inst hMstar hmin

/-- Any balanced-score minimizer over `nsga2FinalFront inst P_G` is also a global minimizer over
`P_G` (and Pareto-efficient on `P_G`) when `∀ i, 0 < w i` and `∀ i, 0 < n i`. -/
theorem balancedSelection_onFront_isMinOn_pop {w n : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 < n i) (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ nsga2FinalFront inst P_G)
    (hmin : IsMinOn (balancedCompositeScore w n inst)
      (nsga2FinalFront inst P_G : Set (Finset (Session C S K T))) Mstar) :
    IsMinOn (balancedCompositeScore w n inst) (P_G : Set (Finset (Session C S K T))) Mstar ∧
      Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar := by
  refine ⟨fun M hM ↦ ?_, (Multiobjective.mem_frontZero_iff_isEfficient).mp hMstar⟩
  by_cases hMF : M ∈ nsga2FinalFront inst P_G
  · exact hmin hMF
  · obtain ⟨M', hM'F, hdom⟩ := Multiobjective.exists_dom_in_frontZero hM hMF
    exact (hmin hM'F).trans (Multiobjective.normalizedWeightedObj_strictMono_of_pos hw hn hdom).le

private lemma minCoordOnFront_pop (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)} (i : Fin 4)
    (hmin : ∀ M ∈ nsga2FinalFront inst P_G, evObjectiveVec inst Mstar i ≤ evObjectiveVec inst M i) :
    ∀ M ∈ P_G, evObjectiveVec inst Mstar i ≤ evObjectiveVec inst M i := fun M hM ↦ by
  by_cases hMF : M ∈ nsga2FinalFront inst P_G
  · exact hmin M hMF
  · obtain ⟨M', hM'F, hdom⟩ := Multiobjective.exists_dom_in_frontZero hM hMF
    exact (hmin M' hM'F).trans ((Pi.lt_def.mp hdom).1 i)

/-- Objective-specific representative on `nsga2FinalFront`: any `f₁`-maximizer in
`nsga2FinalFront inst P_G` is Pareto-efficient on `P_G` and maximizes `f₁` over all of `P_G`. -/
theorem bestF1OnFront_isEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ nsga2FinalFront inst P_G)
    (hmax : ∀ M ∈ nsga2FinalFront inst P_G, sessionSetMatchCount M ≤ sessionSetMatchCount Mstar) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧
      ∀ M ∈ P_G, sessionSetMatchCount M ≤ sessionSetMatchCount Mstar :=
  ⟨(Multiobjective.mem_frontZero_iff_isEfficient).mp hMstar, fun M hM ↦ neg_le_neg_iff.mp
    (minCoordOnFront_pop inst 0 (fun _ h ↦ neg_le_neg (hmax _ h)) M hM)⟩

/-- Objective-specific representative on `nsga2FinalFront`: any `f₂`-maximizer in
`nsga2FinalFront inst P_G` is Pareto-efficient on `P_G` and maximizes `f₂` over all of `P_G`. -/
theorem bestF2OnFront_isEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ nsga2FinalFront inst P_G)
    (hmax : ∀ M ∈ nsga2FinalFront inst P_G,
      sessionSetTransferredEnergy inst M ≤ sessionSetTransferredEnergy inst Mstar) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧
      ∀ M ∈ P_G, sessionSetTransferredEnergy inst M ≤ sessionSetTransferredEnergy inst Mstar :=
  ⟨(Multiobjective.mem_frontZero_iff_isEfficient).mp hMstar, fun M hM ↦ neg_le_neg_iff.mp
    (minCoordOnFront_pop inst 1 (fun _ h ↦ neg_le_neg (hmax _ h)) M hM)⟩

/-- Objective-specific representative on `nsga2FinalFront`: any `f₃`-minimizer in
`nsga2FinalFront inst P_G` is Pareto-efficient on `P_G` and minimizes `f₃` over all of `P_G`. -/
theorem bestF3OnFront_isEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ nsga2FinalFront inst P_G)
    (hmin : ∀ M ∈ nsga2FinalFront inst P_G,
      sessionSetMobilityCost inst Mstar ≤ sessionSetMobilityCost inst M) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧
      ∀ M ∈ P_G, sessionSetMobilityCost inst Mstar ≤ sessionSetMobilityCost inst M :=
  ⟨(Multiobjective.mem_frontZero_iff_isEfficient).mp hMstar, minCoordOnFront_pop inst 2 hmin⟩

/-- Objective-specific representative on `nsga2FinalFront`: any `f₄`-maximizer in
`nsga2FinalFront inst P_G` is Pareto-efficient on `P_G` and maximizes `f₄` over all of `P_G`. -/
theorem bestF4OnFront_isEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ nsga2FinalFront inst P_G)
    (hmax : ∀ M ∈ nsga2FinalFront inst P_G,
      sessionSetSuitability inst M ≤ sessionSetSuitability inst Mstar) :
    Multiobjective.IsEfficient (P_G : Set (Finset (Session C S K T)))
        (evObjectiveVec inst) Mstar ∧
      ∀ M ∈ P_G, sessionSetSuitability inst M ≤ sessionSetSuitability inst Mstar :=
  ⟨(Multiobjective.mem_frontZero_iff_isEfficient).mp hMstar, fun M hM ↦ neg_le_neg_iff.mp
    (minCoordOnFront_pop inst 3 (fun _ h ↦ neg_le_neg (hmax _ h)) M hM)⟩

/-- Minimizing `f₃` over the full population `P_G` guarantees `Multiobjective.IsWeaklyEfficient`. -/
theorem minF3OnPop_isWeaklyEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ P_G)
    (hmin : ∀ M ∈ P_G, sessionSetMobilityCost inst Mstar ≤ sessionSetMobilityCost inst M) :
    Multiobjective.IsWeaklyEfficient (P_G : Set (Finset (Session C S K T)))
      (evObjectiveVec inst) Mstar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord (i₀ := (2 : Fin 4)) hMstar hmin

/-- Maximizing `f₁` over the full population `P_G` guarantees `Multiobjective.IsWeaklyEfficient`. -/
theorem maxF1OnPop_isWeaklyEfficient (inst : TradingInstance C S K T)
    {P_G : Finset (Finset (Session C S K T))} {Mstar : Finset (Session C S K T)}
    (hMstar : Mstar ∈ P_G)
    (hmax : ∀ M ∈ P_G, sessionSetMatchCount M ≤ sessionSetMatchCount Mstar) :
    Multiobjective.IsWeaklyEfficient (P_G : Set (Finset (Session C S K T)))
      (evObjectiveVec inst) Mstar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_coord (i₀ := (0 : Fin 4)) hMstar
    (fun M hM ↦ neg_le_neg_iff.mpr (hmax M hM))

end PostProcessingSelection

/-! ### 4. Concrete multi-generation witness and single-objective sharpness counterexample -/

section ConcreteWitnesses

/-- Concrete `Fin 2 × Fin 2 × Fin 2` single-slot EVTradeMatch instance supporting a 2-point Pareto
trade-off between `{⟨0, 1, 0, 0⟩}` (low mobility) and `{⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩}` (high coverage
and energy), plus `{⟨0, 0, 0, 0⟩}` which ties on `f₁, f₂, f₃` with `{⟨0, 1, 0, 0⟩}` yet is strictly
dominated in `f₄`. -/
noncomputable def nsga2WitnessInstance : TradingInstance (Fin 2) (Fin 2) (Fin 2) 1 where
  distC i k := if i = k then (if k = 0 then 1 else 4) else 20
  distS j k := if k = 0 then 1 else (if j = 1 then 4 else 20)
  arrC _ _ := 1 / 2; arrS _ _ := 1 / 2; waitC _ := 1; waitS _ := 1
  demandC i := if i = 0 then 10 else 30; supplyS _ := 40; chargeSpeed _ := 40
  cap _ _ := 1; slotDur := 1; distMaxC := 10; distMaxS := 10
  rawScoreC _ _ := 0; rawScoreS j _ := if j = 1 then Real.log 3 else 0
  distNorm := 10; waitNorm := 1; weightDist := 1 / 2; weightWait := 1 / 2

/-- Dominated 1-session matching `{⟨0, 0, 0, 0⟩}` (ties `witnessMidMatch` on `f₁, f₂, f₃`). -/
def witnessLowMatch : Finset (Session (Fin 2) (Fin 2) (Fin 2) 1) := {⟨0, 0, 0, 0⟩}
/-- Pareto-efficient low-mobility 1-session matching `{⟨0, 1, 0, 0⟩}`. -/
def witnessMidMatch : Finset (Session (Fin 2) (Fin 2) (Fin 2) 1) := {⟨0, 1, 0, 0⟩}
/-- Pareto-efficient high-coverage 2-session matching `{⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩}`. -/
def witnessHighMatch : Finset (Session (Fin 2) (Fin 2) (Fin 2) 1) := {⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩}

private lemma log3_suit : suitabilityProb (Real.log 3) = 3 / 4 := by
  have harg : Real.log (3 : ℝ) = Real.log ((3 / 4 : ℝ) / (1 - 3 / 4)) := by norm_num
  rw [harg]; exact suitabilityProb_logit (q := 3 / 4) (by norm_num) (by norm_num)

private lemma witness_mem_univ_iff (s : Session (Fin 2) (Fin 2) (Fin 2) 1) :
    s ∈ feasibleUniverse nsga2WitnessInstance ↔
      s = ⟨0, 0, 0, 0⟩ ∨ s = ⟨0, 1, 0, 0⟩ ∨ s = ⟨1, 1, 1, 0⟩ := by
  rw [mem_feasibleUniverse_iff_bounds]; rcases s with ⟨i, j, k, t⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;>
    simp [nsga2WitnessInstance, TradingInstance.slotIndC_eq_one_iff,
      TradingInstance.slotIndS_eq_one_iff] <;> norm_num

private lemma witnessLow_feas : IsSessionSetFeasible nsga2WitnessInstance witnessLowMatch :=
  ⟨fun s hs ↦ by rw [witnessLowMatch, Finset.mem_singleton] at hs; subst hs
                 rw [witness_mem_univ_iff]; exact Or.inl rfl,
   fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide,
   fun k t ↦ by fin_cases k <;> fin_cases t <;> exact show _ ≤ 1 by decide⟩

private lemma witnessHigh_feas : IsSessionSetFeasible nsga2WitnessInstance witnessHighMatch :=
  ⟨fun s hs ↦ by rw [witnessHighMatch, Finset.mem_insert, Finset.mem_singleton] at hs
                 rw [witness_mem_univ_iff]; rcases hs with rfl | rfl <;> simp,
   fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide,
   fun k t ↦ by fin_cases k <;> fin_cases t <;> exact show _ ≤ 1 by decide⟩

private lemma witnessLow_objs :
    sessionSetMatchCount witnessLowMatch = 1 ∧
      sessionSetTransferredEnergy nsga2WitnessInstance witnessLowMatch = 10 ∧
      sessionSetMobilityCost nsga2WitnessInstance witnessLowMatch = 1 / 10 ∧
      sessionSetSuitability nsga2WitnessInstance witnessLowMatch = 1 / 2 := by
  refine ⟨by rw [sessionSetMatchCount_eq_card, witnessLowMatch]; norm_num, ?_, ?_, ?_⟩
  · rw [sessionSetTransferredEnergy_def, witnessLowMatch, Finset.sum_singleton]
    simp [TradingInstance.maxTransfer_def, transferCap_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetMobilityCost_def, witnessLowMatch, Finset.sum_singleton]
    simp [TradingInstance.sessionMobilityCost_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetSuitability_def, witnessLowMatch, Finset.sum_singleton]
    simp [TradingInstance.pairSuit_def, pairSuitability_eq_mean, nsga2WitnessInstance,
      suitabilityProb_zero]

private lemma witnessMid_objs :
    sessionSetMatchCount witnessMidMatch = 1 ∧
      sessionSetTransferredEnergy nsga2WitnessInstance witnessMidMatch = 10 ∧
      sessionSetMobilityCost nsga2WitnessInstance witnessMidMatch = 1 / 10 ∧
      sessionSetSuitability nsga2WitnessInstance witnessMidMatch = 5 / 8 := by
  refine ⟨by rw [sessionSetMatchCount_eq_card, witnessMidMatch]; norm_num, ?_, ?_, ?_⟩
  · rw [sessionSetTransferredEnergy_def, witnessMidMatch, Finset.sum_singleton]
    simp [TradingInstance.maxTransfer_def, transferCap_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetMobilityCost_def, witnessMidMatch, Finset.sum_singleton]
    simp [TradingInstance.sessionMobilityCost_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetSuitability_def, witnessMidMatch, Finset.sum_singleton]
    simp [TradingInstance.pairSuit_def, pairSuitability_eq_mean, nsga2WitnessInstance,
      suitabilityProb_zero, log3_suit]; norm_num

private lemma witnessHigh_objs :
    sessionSetMatchCount witnessHighMatch = 2 ∧
      sessionSetTransferredEnergy nsga2WitnessInstance witnessHighMatch = 40 ∧
      sessionSetMobilityCost nsga2WitnessInstance witnessHighMatch = 1 / 2 ∧
      sessionSetSuitability nsga2WitnessInstance witnessHighMatch = 9 / 8 := by
  have hne : (⟨0, 0, 0, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 1) ≠ ⟨1, 1, 1, 0⟩ := by decide
  refine ⟨by rw [sessionSetMatchCount_eq_card, witnessHighMatch, Finset.card_pair hne]; norm_num,
    ?_, ?_, ?_⟩
  · rw [sessionSetTransferredEnergy_def, witnessHighMatch, Finset.sum_pair hne]
    simp [TradingInstance.maxTransfer_def, transferCap_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetMobilityCost_def, witnessHighMatch, Finset.sum_pair hne]
    simp [TradingInstance.sessionMobilityCost_def, nsga2WitnessInstance]; norm_num
  · rw [sessionSetSuitability_def, witnessHighMatch, Finset.sum_pair hne]
    simp only [TradingInstance.pairSuit_def, pairSuitability_eq_mean, nsga2WitnessInstance,
      suitabilityProb_zero]; simp only [Fin.isValue, ↓reduceIte, log3_suit]; norm_num

/-- Sharpness witness for single-objective post-processing: on
`P_G = {witnessLowMatch, witnessMidMatch, witnessHighMatch}`, `witnessLowMatch` minimizes `f₃` over
all of `P_G` (tying `witnessMidMatch` at `1 / 10`) and is `IsWeaklyEfficient`, yet is NOT
`IsEfficient` because `witnessMidMatch` strictly dominates it (`5 / 8 > 1 / 2` in `f₄`).
Restricting selection to `nsga2FinalFront nsga2WitnessInstance P_G` yields `IsEfficient`. -/
theorem singleObjWholePop_weaklyEfficient_not_efficient_witness :
    let P_G : Finset (Finset (Session (Fin 2) (Fin 2) (Fin 2) 1)) :=
      {witnessLowMatch, witnessMidMatch, witnessHighMatch}
    (∀ M ∈ P_G, sessionSetMobilityCost nsga2WitnessInstance witnessLowMatch ≤
        sessionSetMobilityCost nsga2WitnessInstance M) ∧
      Multiobjective.IsWeaklyEfficient (P_G : Set _)
        (evObjectiveVec nsga2WitnessInstance) witnessLowMatch ∧
      ¬ Multiobjective.IsEfficient (P_G : Set _)
        (evObjectiveVec nsga2WitnessInstance) witnessLowMatch ∧
      nsga2FinalFront nsga2WitnessInstance P_G = {witnessMidMatch, witnessHighMatch} ∧
      Multiobjective.IsEfficient (P_G : Set _)
        (evObjectiveVec nsga2WitnessInstance) witnessMidMatch := by
  intro P_G; have hL := witnessLow_objs; have hM := witnessMid_objs; have hH := witnessHigh_objs
  have hdomML : evDominates nsga2WitnessInstance witnessMidMatch witnessLowMatch := by
    rw [evDominates_def, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]
    norm_num
  have hminF3 : ∀ M ∈ P_G, sessionSetMobilityCost nsga2WitnessInstance witnessLowMatch ≤
      sessionSetMobilityCost nsga2WitnessInstance M := fun M hMmem ↦ by
    simp only [P_G, Finset.mem_insert, Finset.mem_singleton] at hMmem
    rcases hMmem with rfl | rfl | rfl <;> simp only [hL.2.2.1, hM.2.2.1, hH.2.2.1] <;> norm_num
  have hfront : nsga2FinalFront nsga2WitnessInstance P_G = {witnessMidMatch, witnessHighMatch} := by
    ext M; rw [mem_nsga2FinalFront_iff]; simp only [P_G, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hnd⟩
      · exact False.elim (hnd witnessMidMatch (Or.inr (Or.inl rfl)) hdomML)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), fun M' hM' hdom ↦ ?_⟩
        rcases hM' with rfl | rfl | rfl
        · rw [evDominates_def, hL.2.2.2, hM.2.2.2] at hdom; linarith
        · exact evDominates_irrefl _ _ hdom
        · rw [evDominates_def, hH.2.2.1, hM.2.2.1] at hdom; linarith
      · refine ⟨Or.inr (Or.inr rfl), fun M' hM' hdom ↦ ?_⟩
        rcases hM' with rfl | rfl | rfl
        · rw [evDominates_def, hL.1, hH.1] at hdom; linarith
        · rw [evDominates_def, hM.1, hH.1] at hdom; linarith
        · exact evDominates_irrefl _ _ hdom
  exact ⟨hminF3, minF3OnPop_isWeaklyEfficient nsga2WitnessInstance (by simp [P_G]) hminF3,
    fun heff ↦ heff.not_lt (u := witnessMidMatch) (by simp [P_G])
      ((evDominates_iff_lt_evObjectiveVec _ _ _).mp hdomML),
    hfront, (mem_nsga2FinalFront_iff_isEfficient nsga2WitnessInstance P_G witnessMidMatch).mp
      (by rw [hfront]; simp)⟩

/-- Infeasible offspring generator on `nsga2WitnessInstance` creating consumer-conflict, duplicate,
and out-of-universe violations that repair to `witnessMidMatch` and `witnessHighMatch`. -/
def witnessOffspringGen :
    Finset (Finset (Session (Fin 2) (Fin 2) (Fin 2) 1)) →
      List (List (Session (Fin 2) (Fin 2) (Fin 2) 1)) := fun _ ↦
  [[⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩],
   [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩]]

private lemma witnessOffspring1_repair :
    repairFeasibility nsga2WitnessInstance 0 0
      [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩] = witnessMidMatch := by
  have hstep1 : step1Filter nsga2WitnessInstance
      [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩] = {⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩} := by
    ext s; rw [mem_step1Filter_iff, witness_mem_univ_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hu⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hu with h | h | h <;> cases h
    · rintro (rfl | rfl) <;> simp
  set M₁ := step1Filter nsga2WitnessInstance [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩]
  set M₂ := step2ConsumerRepair nsga2WitnessInstance 0 0 M₁
  have hsc : repairScore nsga2WitnessInstance 0 0 ⟨0, 0, 0, 0⟩ <
      repairScore nsga2WitnessInstance 0 0 ⟨0, 1, 0, 0⟩ := by
    rw [repairScore_mk, repairScore_mk]
    simp only [zero_mul, sub_zero, TradingInstance.pairSuit_def, TradingInstance.maxTransfer_def,
      pairSuitability_eq_mean, transferCap_def, nsga2WitnessInstance, suitabilityProb_zero]
    simp only [Fin.isValue, ↓reduceIte, log3_suit]; norm_num
  have h00_not : (⟨0, 0, 0, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 1) ∉ M₂ :=
    fun h00 ↦ hsc.not_ge (step2ConsumerRepair_optimal h00 (by rw [hstep1]; simp) rfl)
  have hrep_ne := repairFeasibility_nonempty_of_pos_cap nsga2WitnessInstance 0 0
    (x := [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩])
    ⟨⟨0, 1, 0, 0⟩, by simp, (witness_mem_univ_iff _).mpr (Or.inr (Or.inl rfl))⟩
    (fun _ _ ↦ by change 0 < 1; norm_num)
  have hsub2 : M₂ ⊆ witnessMidMatch := fun s hs ↦ by
    have hs1 := step2ConsumerRepair_subset _ _ _ _ hs; rw [hstep1] at hs1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
    rcases hs1 with rfl | rfl
    · exact absurd hs h00_not
    · exact Finset.mem_singleton_self _
  have hsub42 : repairFeasibility nsga2WitnessInstance 0 0
      [⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩] ⊆ witnessMidMatch := by
    rw [repairFeasibility_def]
    exact ((step4CapacityRepair_subset _ _ _ _).trans (step3ProviderRepair_subset _ _ _ _)).trans
      hsub2
  obtain ⟨s, hs⟩ := hrep_ne
  have hsMid := Finset.mem_singleton.mp (hsub42 hs); subst hsMid
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun t ht ↦ Finset.mem_singleton.mp (hsub42 ht)⟩

private lemma witnessOffspring2_repair :
    repairFeasibility nsga2WitnessInstance 0 0
      [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩] = witnessHighMatch := by
  have hstep1 : step1Filter nsga2WitnessInstance
      [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩] = witnessHighMatch := by
    ext s; rw [mem_step1Filter_iff, witness_mem_univ_iff, witnessHighMatch]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hu⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases hu with h | h | h <;> cases h
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp
  have hidem := repairFeasibility_eq_of_isSessionSetFeasible nsga2WitnessInstance 0 0
    (Finset.toList_toFinset witnessHighMatch) witnessHigh_feas
  have hstep1_eq := step1Filter_eq_of_subset nsga2WitnessInstance
    (Finset.toList_toFinset witnessHighMatch) witnessHigh_feas.subset_feasibleUniverse
  rw [repairFeasibility_def, hstep1]; rw [repairFeasibility_def, hstep1_eq] at hidem; exact hidem

/-- Concrete admissible witness weight vector `(3/10, 3/10, 2/10, 2/10)` satisfying
`IsBalancedWeights` (used solely as a concrete instance witness). -/
noncomputable def exampleBalancedWeights : Fin 4 → ℝ := ![3 / 10, 3 / 10, 2 / 10, 2 / 10]

/-- `exampleBalancedWeights` satisfies `IsBalancedWeights`. -/
theorem exampleBalancedWeights_isBalanced : IsBalancedWeights exampleBalancedWeights := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [exampleBalancedWeights]
  all_goals norm_num [exampleBalancedWeights]

/-- The entries of `exampleBalancedWeights` sum to `1`. -/
theorem sum_exampleBalancedWeights : ∑ i : Fin 4, exampleBalancedWeights i = 1 := by
  rw [Fin.sum_univ_four]; norm_num [exampleBalancedWeights]

/-- Non-vacuity concrete multi-generation witness on `nsga2WitnessInstance`: starting from
`P₀ = {witnessLowMatch}` with `N = 2` and infeasible `witnessOffspringGen`, two generations of
`nsga2Run` repair all violations (`totalViolation = 0`), preserve the exact 2-point Pareto front
`{witnessMidMatch, witnessHighMatch}` by elitism, and select `witnessHighMatch` as a
Pareto-efficient balanced compromise under `exampleBalancedWeights`. -/
theorem nsga2MultiGen_witness :
    let P₀ : Finset (Finset (Session (Fin 2) (Fin 2) (Fin 2) 1)) := {witnessLowMatch}
    let P₁ := nsga2Run nsga2WitnessInstance 0 0 witnessOffspringGen 2 P₀ 1
    let P₂ := nsga2Run nsga2WitnessInstance 0 0 witnessOffspringGen 2 P₀ 2
    let Fstar := nsga2FinalFront nsga2WitnessInstance P₂
    (∀ x ∈ witnessOffspringGen P₀, 0 < totalViolation nsga2WitnessInstance x) ∧
      P₁ = {witnessMidMatch, witnessHighMatch} ∧ P₂ = {witnessMidMatch, witnessHighMatch} ∧
      Fstar = {witnessMidMatch, witnessHighMatch} ∧
      (∀ M ∈ Fstar, IsSessionSetFeasible nsga2WitnessInstance M ∧
        IsMilpFeasible nsga2WitnessInstance (sessionIndicator M) ∧
        totalViolation nsga2WitnessInstance M.toList = 0) ∧
      IsMinOn (balancedCompositeScore exampleBalancedWeights ![2, 40, 1, 2] nsga2WitnessInstance)
        (P₂ : Set _) witnessHighMatch ∧
      Multiobjective.IsEfficient (P₂ : Set _)
        (evObjectiveVec nsga2WitnessInstance) witnessHighMatch := by
  intro P₀ P₁ P₂ Fstar
  have hviol : ∀ x ∈ witnessOffspringGen P₀, 0 < totalViolation nsga2WitnessInstance x := by
    intro x hx; simp only [witnessOffspringGen, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hv1 : 0 < violC1 ([⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, 0⟩] :
          List (Session (Fin 2) (Fin 2) (Fin 2) 1)) := by decide
      rw [totalViolation_def]; omega
    · have hv6 : 0 < violC6 ([⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩] :
          List (Session (Fin 2) (Fin 2) (Fin 2) 1)) := by decide
      rw [totalViolation_def]; omega
  have hoff : ∀ P, nsga2RepairedOffspring nsga2WitnessInstance 0 0 witnessOffspringGen P =
      {witnessMidMatch, witnessHighMatch} := fun P ↦ by
    ext M; rw [mem_nsga2RepairedOffspring_iff]
    simp only [witnessOffspringGen, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      exacts [Or.inl witnessOffspring1_repair, Or.inr witnessOffspring2_repair]
    · rintro (rfl | rfl)
      exacts [⟨_, Or.inl rfl, witnessOffspring1_repair⟩, ⟨_, Or.inr rfl, witnessOffspring2_repair⟩]
  have hneMH : witnessMidMatch ≠ witnessHighMatch := by decide
  have hfront3 := singleObjWholePop_weaklyEfficient_not_efficient_witness.2.2.2.1
  have hP₁ : P₁ = {witnessMidMatch, witnessHighMatch} := by
    have hpool : nsga2CombinedPool nsga2WitnessInstance 0 0 witnessOffspringGen P₀ =
        {witnessLowMatch, witnessMidMatch, witnessHighMatch} := by
      rw [nsga2CombinedPool_def, hoff P₀]; ext M
      simp only [P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hcardF : (Multiobjective.frontZero
        (nsga2CombinedPool nsga2WitnessInstance 0 0 witnessOffspringGen P₀)
        (evObjectiveVec nsga2WitnessInstance)).card = 2 := by
      rw [hpool]; change (nsga2FinalFront nsga2WitnessInstance _).card = 2
      rw [hfront3, Finset.card_pair hneMH]
    have helit := (nsga2GenerationStep_elitism nsga2WitnessInstance 0 0 witnessOffspringGen
      (N := 2) (P := P₀) (by omega)).1
    rw [hpool] at helit; change nsga2FinalFront nsga2WitnessInstance _ ⊆ P₁ at helit
    rw [hfront3] at helit
    exact (Finset.eq_of_subset_of_card_le helit (by
      rw [Finset.card_pair hneMH]
      exact card_nsga2Run_le _ 0 0 _ 2 P₀ 1 (Or.inl Nat.zero_lt_one))).symm
  have hfront2 : nsga2FinalFront nsga2WitnessInstance {witnessMidMatch, witnessHighMatch} =
      {witnessMidMatch, witnessHighMatch} := by
    have hM := witnessMid_objs; have hH := witnessHigh_objs
    ext M; rw [mem_nsga2FinalFront_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, ?_⟩; rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun M' hM' hdom ↦ ?_⟩; rcases hM' with rfl | rfl
      · exact evDominates_irrefl _ _ hdom
      · rw [evDominates_def, hH.2.2.1, hM.2.2.1] at hdom; linarith
    · refine ⟨Or.inr rfl, fun M' hM' hdom ↦ ?_⟩; rcases hM' with rfl | rfl
      · rw [evDominates_def, hM.1, hH.1] at hdom; linarith
      · exact evDominates_irrefl _ _ hdom
  have hP₂ : P₂ = {witnessMidMatch, witnessHighMatch} := by
    have hpool : nsga2CombinedPool nsga2WitnessInstance 0 0 witnessOffspringGen P₁ =
        {witnessMidMatch, witnessHighMatch} := by
      rw [nsga2CombinedPool_def, hoff P₁, hP₁, Finset.union_idempotent]
    have hcardF : (Multiobjective.frontZero
        (nsga2CombinedPool nsga2WitnessInstance 0 0 witnessOffspringGen P₁)
        (evObjectiveVec nsga2WitnessInstance)).card = 2 := by
      rw [hpool]; change (nsga2FinalFront nsga2WitnessInstance _).card = 2
      rw [hfront2, Finset.card_pair hneMH]
    have helit := (nsga2GenerationStep_elitism nsga2WitnessInstance 0 0 witnessOffspringGen
      (N := 2) (P := P₁) (by omega)).1
    rw [hpool] at helit; change nsga2FinalFront nsga2WitnessInstance _ ⊆ P₂ at helit
    rw [hfront2] at helit
    exact (Finset.eq_of_subset_of_card_le helit (by
      rw [Finset.card_pair hneMH]
      exact card_nsga2Run_le _ 0 0 _ 2 P₀ 2 (Or.inl (by decide)))).symm
  have hP₀feas : ∀ M ∈ P₀, IsSessionSetFeasible nsga2WitnessInstance M := fun M hM ↦ by
    rw [Finset.mem_singleton] at hM; subst hM; exact witnessLow_feas
  have hminBal : IsMinOn
      (balancedCompositeScore exampleBalancedWeights ![2, 40, 1, 2] nsga2WitnessInstance)
      (P₂ : Set _) witnessHighMatch := fun M hM ↦ by
    rcases (by simpa [hP₂] using hM : M = witnessMidMatch ∨ M = witnessHighMatch) with rfl | rfl
    · have hMid := witnessMid_objs; have hHigh := witnessHigh_objs
      change balancedCompositeScore exampleBalancedWeights ![2, 40, 1, 2]
          nsga2WitnessInstance witnessHighMatch ≤
        balancedCompositeScore exampleBalancedWeights ![2, 40, 1, 2]
          nsga2WitnessInstance witnessMidMatch
      rw [balancedCompositeScore_eq_sum, balancedCompositeScore_eq_sum,
        hMid.1, hMid.2.1, hMid.2.2.1, hMid.2.2.2, hHigh.1, hHigh.2.1, hHigh.2.2.1, hHigh.2.2.2]
      simp only [exampleBalancedWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]; norm_num
    · exact le_rfl
  exact ⟨hviol, hP₁, hP₂, by change nsga2FinalFront nsga2WitnessInstance P₂ = _; rw [hP₂, hfront2],
    fun _ hM ↦ nsga2FinalFront_feasible _ 0 0 witnessOffspringGen 2 hP₀feas 2 hM, hminBal,
    (balancedSelection_isEfficient_of_isBalancedWeights exampleBalancedWeights_isBalanced
      (fun i ↦ by fin_cases i <;> norm_num) nsga2WitnessInstance (by rw [hP₂]; simp) hminBal).1⟩

/-- Concrete tie-breaking and binary tournament witness: on `{witnessMidMatch, witnessHighMatch}`,
both solutions tie at rank `0` and within-layer crowding distance `⊤`; `evTieBreak` (`f₁`: `2 > 1`)
makes `evTournamentWinner` select `witnessHighMatch` and makes `nsga2GenerationStep` with `N = 1`
retain `{witnessHighMatch}` (not `witnessMidMatch`). -/
theorem nsga2TieBreakAndTournament_witness :
    let P : Finset (Finset (Session (Fin 2) (Fin 2) (Fin 2) 1)) :=
      {witnessMidMatch, witnessHighMatch}
    evTieBreak nsga2WitnessInstance witnessHighMatch witnessMidMatch ∧
      evTournamentWinner nsga2WitnessInstance P witnessHighMatch witnessMidMatch =
        witnessHighMatch ∧
      nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P =
        {witnessHighMatch} := by
  classical
  intro P
  have hM := witnessMid_objs; have hH := witnessHigh_objs
  have htie : evTieBreak nsga2WitnessInstance witnessHighMatch witnessMidMatch := by
    rw [evTieBreak_def]; exact Or.inl (by linarith)
  have hfront : nsga2FinalFront nsga2WitnessInstance P = P := by
    ext M; rw [mem_nsga2FinalFront_iff]; simp only [P, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, ?_⟩; rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun M' hM' hdom ↦ ?_⟩; rcases hM' with rfl | rfl
      · exact evDominates_irrefl _ _ hdom
      · rw [evDominates_def, hH.2.2.1, hM.2.2.1] at hdom; linarith
    · refine ⟨Or.inr rfl, fun M' hM' hdom ↦ ?_⟩; rcases hM' with rfl | rfl
      · rw [evDominates_def, hM.1, hH.1] at hdom; linarith
      · exact evDominates_irrefl _ _ hdom
  have hM_front :
      witnessMidMatch ∈ Multiobjective.frontZero P (evObjectiveVec nsga2WitnessInstance) := by
    change witnessMidMatch ∈ nsga2FinalFront nsga2WitnessInstance P; rw [hfront]; simp [P]
  have hH_front :
      witnessHighMatch ∈ Multiobjective.frontZero P (evObjectiveVec nsga2WitnessInstance) := by
    change witnessHighMatch ∈ nsga2FinalFront nsga2WitnessInstance P; rw [hfront]; simp [P]
  have hrM : Multiobjective.nonDominatedRank P (evObjectiveVec nsga2WitnessInstance)
      witnessMidMatch = 0 :=
    (Multiobjective.nonDominatedRank_eq_zero_iff (by simp [P])).mpr hM_front
  have hrH : Multiobjective.nonDominatedRank P (evObjectiveVec nsga2WitnessInstance)
      witnessHighMatch = 0 :=
    (Multiobjective.nonDominatedRank_eq_zero_iff (by simp [P])).mpr hH_front
  have hne : witnessMidMatch ≠ witnessHighMatch := by decide
  have hcM : @Multiobjective.layerCrowding _ (Fin 4) (evPrefOrder nsga2WitnessInstance)
      inferInstance P (evObjectiveVec nsga2WitnessInstance) witnessMidMatch = ⊤ := by
    rw [@Multiobjective.layerCrowding_eq_crowdingDistance_frontZero _ _
      (evPrefOrder nsga2WitnessInstance) inferInstance _ _ _ hM_front]
    refine @Multiobjective.crowdingDistance_eq_top_of_strictMax _ (Fin 4)
      (evPrefOrder nsga2WitnessInstance) inferInstance _ _ _ hM_front 0 fun v hv hvne ↦ ?_
    rw [show Multiobjective.frontZero P (evObjectiveVec nsga2WitnessInstance) = P from by
      change nsga2FinalFront nsga2WitnessInstance P = P; exact hfront] at hv
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact absurd rfl hvne
    · rw [evObjectiveVec_zero, evObjectiveVec_zero, hM.1, hH.1]; norm_num
  have hcH : @Multiobjective.layerCrowding _ (Fin 4) (evPrefOrder nsga2WitnessInstance)
      inferInstance P (evObjectiveVec nsga2WitnessInstance) witnessHighMatch = ⊤ := by
    rw [@Multiobjective.layerCrowding_eq_crowdingDistance_frontZero _ _
      (evPrefOrder nsga2WitnessInstance) inferInstance _ _ _ hH_front]
    refine @Multiobjective.crowdingDistance_eq_top_of_strictMin _ (Fin 4)
      (evPrefOrder nsga2WitnessInstance) inferInstance _ _ _ hH_front 0 fun v hv hvne ↦ ?_
    rw [show Multiobjective.frontZero P (evObjectiveVec nsga2WitnessInstance) = P from by
      change nsga2FinalFront nsga2WitnessInstance P = P; exact hfront] at hv
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [evObjectiveVec_zero, evObjectiveVec_zero, hM.1, hH.1]; norm_num
    · exact absurd rfl hvne
  have hwin : evTournamentWinner nsga2WitnessInstance P witnessHighMatch witnessMidMatch =
      witnessHighMatch :=
    evTournamentWinner_tieBreak nsga2WitnessInstance P (hrH.trans hrM.symm)
      (hcM.trans hcH.symm) htie
  have hpool : nsga2CombinedPool nsga2WitnessInstance 0 0 witnessOffspringGen P = P := by
    have hoff : nsga2RepairedOffspring nsga2WitnessInstance 0 0 witnessOffspringGen P = P := by
      ext M; rw [mem_nsga2RepairedOffspring_iff]
      simp only [P, witnessOffspringGen, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl, rfl⟩
        exacts [Or.inl witnessOffspring1_repair, Or.inr witnessOffspring2_repair]
      · rintro (rfl | rfl)
        exacts [⟨_, Or.inl rfl, witnessOffspring1_repair⟩,
          ⟨_, Or.inr rfl, witnessOffspring2_repair⟩]
    rw [nsga2CombinedPool_def, hoff, Finset.union_idempotent]
  have htb := nsga2GenerationStep_tieBreak nsga2WitnessInstance 0 0 witnessOffspringGen 1
    (P := P) (M₁ := witnessHighMatch) (M₂ := witnessMidMatch)
    (by rw [hpool]; simp [P]) (by rw [hpool]; simp [P])
    (by rw [hpool, hrH, hrM]) (by rw [hpool, hcH, hcM]) htie
  have hcard : (nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P).card = 1 := by
    rw [card_nsga2GenerationStep, hpool]; simp [P, Finset.card_pair hne]
  have hsub : nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P ⊆ P := by
    intro M hM'; have hm := (@Multiobjective.nsga2Select_subset _ (Fin 4)
      (evPrefOrder nsga2WitnessInstance) inferInstance _
      (evObjectiveVec nsga2WitnessInstance) 1) hM'
    rwa [hpool] at hm
  have hMnot : witnessMidMatch ∉
      nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P := fun hMidSel ↦ by
    have hHighSel := htb.2 hMidSel
    have h2le : ({witnessMidMatch, witnessHighMatch} : Finset _).card ≤
        (nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P).card :=
      Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hMidSel, Finset.singleton_subset_iff.mpr hHighSel⟩)
    rw [Finset.card_pair hne, hcard] at h2le; omega
  have hHmem : witnessHighMatch ∈
      nsga2GenerationStep nsga2WitnessInstance 0 0 witnessOffspringGen 1 P := by
    obtain ⟨M, hM'⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
    rcases Finset.mem_insert.mp (hsub hM') with rfl | hM''
    · exact absurd hM' hMnot
    · rwa [Finset.mem_singleton.mp hM''] at hM'
  refine ⟨htie, hwin, Finset.eq_singleton_iff_unique_mem.mpr ⟨hHmem, fun M hM' ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp (hsub hM') with rfl | hM''
  · exact absurd hM' hMnot
  · exact Finset.mem_singleton.mp hM''

end ConcreteWitnesses

end Papers.arxiv_2609_10551
