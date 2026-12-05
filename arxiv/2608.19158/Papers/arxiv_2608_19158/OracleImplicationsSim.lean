module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleImplicationsMeasure
public import Papers.arxiv_2608_19158.QNCRegularity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

/-!
# Adaptive Conditioning and Combined Classical Oracle Simulator

This module proves the adaptive conditioning bound for `algorithmicRegularityProg`
(`expect_algReg_bad_le`) and defines the combined classical oracle simulator `simCircuitProg`
(composing `algorithmicRegularityProg` and `approxExpectProg` with a zero-slot bypass via
`stripEmptyQueries`) together with its strict oracle PPT certificate and single-input random-oracle
failure bound (`simCircuitProg_fail_prob_le`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.simCircuitProg`: combined adaptive regularity + expectation-estimation
  classical oracle simulator for any `LayeredOracleCircuit`.

## Main results

* `Papers.arxiv_2608_19158.expect_algReg_bad_le`: adaptive conditioning bound over uniform
  random oracles for predicates bounded uniformly on unrestricted coordinates.
* `Papers.arxiv_2608_19158.isOraclePPTOn_simCircuitProg`: strict oracle PPT certificate for
  `simCircuitProg`.
* `Papers.arxiv_2608_19158.simCircuitProg_fail_prob_le`: random-oracle failure probability bound
  `3 * ((1 / 2) ^ conf + δ₂ + (1 / 2) ^ conf)` for `(2/3, 1/3)` acceptance fidelity.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open MeasureTheory ProbabilityTheory Turing Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Adaptive Conditioning for `algorithmicRegularityProg` -/

private lemma sum_restrictInput_split {N : ℕ} (R : Restriction N) {i : Fin N}
    (hi : R i = none) (f : (Fin N → Bool) → ℝ≥0∞) :
    2 * (∑ y : Fin N → Bool, f (restrictInput R y)) =
      (∑ y : Fin N → Bool, f (restrictInput (Function.update R i (some false)) y)) +
      (∑ y : Fin N → Bool, f (restrictInput (Function.update R i (some true)) y)) := by
  classical
  have hsplit : ∑ y : Fin N → Bool, f (restrictInput R y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = false), f (restrictInput R y)) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = true), f (restrictInput R y)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin N → Bool ↦ y i = false)]
    congr 1
    refine Finset.sum_congr (by ext y; simp) (fun _ _ ↦ rfl)
  have hbij : ∀ b : Bool,
      ∑ y : Fin N → Bool, f (restrictInput (Function.update R i (some b)) y) =
        2 * ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b), f (restrictInput R y) := by
    intro b
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin N → Bool ↦ y i = b)
      (fun y ↦ f (restrictInput (Function.update R i (some b)) y))).symm
    have hsame : ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b),
        f (restrictInput (Function.update R i (some b)) y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b), f (restrictInput R y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyb : y i = b := (Finset.mem_filter.mp hy).2
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; rw [restrictInput_eq_of_some (b := b) (by simp), restrictInput_eq_of_none hi, hyb]
      · cases hR : R j with
        | none =>
          rw [restrictInput_eq_of_none (by simpa [Function.update_of_ne hj] using hR),
            restrictInput_eq_of_none hR]
        | some c =>
          rw [restrictInput_eq_of_some (b := c) (by simpa [Function.update_of_ne hj] using hR),
            restrictInput_eq_of_some (b := c) hR]
    have hflip : ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ ¬ y i = b),
        f (restrictInput (Function.update R i (some b)) y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b), f (restrictInput R y) := by
      refine Finset.sum_nbij (fun y ↦ Function.update y i b) ?_ ?_ ?_ ?_
      · intro y _; simp
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ i = !b := by
          have := (Finset.mem_filter.mp hy₁).2; cases b <;> cases h : y₁ i <;> simp_all
        have h2 : y₂ i = !b := by
          have := (Finset.mem_filter.mp hy₂).2; cases b <;> cases h : y₂ i <;> simp_all
        funext j
        by_cases hj : j = i
        · subst hj; rw [h1, h2]
        · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
      · intro y hy
        have hyb : y i = b := (Finset.mem_filter.mp hy).2
        refine ⟨Function.update y i (!b), ?_, ?_⟩
        · simp
        · funext j
          by_cases hj : j = i
          · subst hj; simp [hyb]
          · simp [Function.update_of_ne hj]
      · intro y _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          rw [restrictInput_eq_of_some (b := b) (by simp), restrictInput_eq_of_none hi,
            Function.update_self]
        · cases hR : R j with
          | none =>
            rw [restrictInput_eq_of_none (by simpa [Function.update_of_ne hj] using hR),
              restrictInput_eq_of_none hR, Function.update_of_ne hj]
          | some c =>
            rw [restrictInput_eq_of_some (b := c) (by simpa [Function.update_of_ne hj] using hR),
              restrictInput_eq_of_some (b := c) hR]
    rw [hsp, hsame, hflip, two_mul]
  rw [hbij false, hbij true, ← mul_add, hsplit]

private lemma restrictionOfList_append_fresh {m : ℕ} {π : List (List Bool × Bool)}
    {i : Fin (2 ^ (m + 1) - 1)} (hnone : restrictionOfList m π i = none) (b : Bool) :
    restrictionOfList m (π ++ [(queryWordOfFin m i, b)]) =
      Function.update (restrictionOfList m π) i (some b) := by
  funext j
  simp only [restrictionOfList_apply]
  rw [List.find?_append]
  by_cases hji : j = i
  · subst hji
    have hf : π.find? (fun p ↦ p.1 == queryWordOfFin m j) = none := by
      simp only [restrictionOfList_apply] at hnone
      cases h : π.find? (fun p ↦ p.1 == queryWordOfFin m j) <;> simp_all
    rw [hf, Option.none_or, Function.update_self]; simp
  · rw [Function.update_of_ne hji, restrictionOfList_apply]
    cases hf : π.find? (fun p ↦ p.1 == queryWordOfFin m j) with
    | some p => simp
    | none =>
      have hne : (queryWordOfFin m i == queryWordOfFin m j) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; exact hji (queryWordOfFin_injective m heq).symm
      simp [hne]

private lemma iterate_regStep_done (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) (k : ℕ) (π : List (List Bool × Bool)) :
    OracleComp.iterate k (regStep dec p) (π, true) = pure (π, true) :=
  OracleComp.iterate_eq_pure k (regStep dec p) (π, true) (regStep_true dec p π)

private lemma ennreal_sum_tsum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, tsum_add]

private lemma pmf_bind_congr_support {α β : Type} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have h0 : μ a = 0 := by rwa [PMF.mem_support_iff, not_not] at ha
    rw [h0, zero_mul, zero_mul]

/-- `algorithmicRegularityProg` depends on the oracle `O` only on words of length at most
`C.queryWidth`. -/
lemma runWith_algorithmicRegularityProg_eq_of_eqOn
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) (p : RegIn)
    {O₁ O₂ : Oracle} (hEq : ∀ w, w.length ≤ p.1.1.queryWidth → O₁ w = O₂ w) :
    ProbOracleComp.runWith (oracleHandler O₁) (algorithmicRegularityProg dec p) () =
      ProbOracleComp.runWith (oracleHandler O₂) (algorithmicRegularityProg dec p) () := by
  by_cases h0 : p.1.1.maxParallelSlots = 0
  · rw [algorithmicRegularityProg_of_zero dec h0]
    simp only [ProbOracleComp.runWith_pure]
  · rw [algorithmicRegularityProg_of_ne_zero dec h0,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
    congr 1
    have hiter : ∀ (k : ℕ) (st : RegState),
        ProbOracleComp.runWith (oracleHandler O₁) (OracleComp.iterate k (regStep dec p) st) () =
          ProbOracleComp.runWith (oracleHandler O₂)
            (OracleComp.iterate k (regStep dec p) st) () := by
      intro k
      induction k with
      | zero => intro st; rfl
      | succ k ih =>
        intro ⟨π, done⟩
        rw [OracleComp.iterate_succ_bind,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
        by_cases hd : done = true
        · subst hd
          simp only [regStep_true, ProbOracleComp.runWith_pure, PMF.pure_bind]
          exact ih (π, true)
        · have hdf : done = false := Bool.eq_false_iff.mpr hd
          subst hdf
          rw [regStep_false]
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_bind]
          refine pmf_bind_congr_support _ _ _ fun a ha ↦ ?_
          rw [PMF.mem_support_map_iff] at ha
          obtain ⟨optW, hoptW, rfl⟩ := ha
          cases optW with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure, PMF.pure_bind]
            exact ih (π, true)
          | some w =>
            have hw : w.length ≤ p.1.1.queryWidth := by
              have h1 := heavyHitterProg_word_length_le dec _ hoptW
              rwa [queryWidth_restrictCircuit] at h1
            simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
            split_ifs with hdup
            · simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
              exact ih (π, true)
            · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, oracleHandler_apply, PMF.pure_map, PMF.pure_bind,
                ProbOracleComp.runWith_pure, hEq w hw]
              exact ih (π ++ [(w, (Prod.map (List.take 1) id ([O₂ w], ())).1.headD false)], false)
    exact hiter (regStepBound p.1.1 p.2.1 p.2.2.1) ([], false)

/-- **Adaptive conditioning lemma for `algorithmicRegularityProg`**: if a predicate `Bad π y` has
uniform probability at most `δ₂` on the unrestricted coordinates after every valid restriction `π`
(`π.length ≤ D`, duplicate-free, word lengths `≤ m`), then the joint probability (over uniform
`y : Fin (2 ^ (m + 1) - 1) → Bool` and internal randomness) that `algorithmicRegularityProg` outputs
a valid consistent restriction `π` satisfying `Bad π y` is at most `δ₂`. -/
theorem expect_algReg_bad_le
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (C : LayeredOracleCircuit) (x : List Bool) (invEta conf budget : ℕ)
    (Bad : List (List Bool × Bool) → (Fin (2 ^ (C.queryWidth + 1) - 1) → Bool) → Prop)
    {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hBad : ∀ π : List (List Bool × Bool),
      π.length ≤ regStepBound C invEta conf →
      (π.map Prod.fst).Nodup →
      (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
      unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
        Bad π (restrictInput (restrictionOfList C.queryWidth π) z)) ≤ δ₂) :
    let m := C.queryWidth
    let N := 2 ^ (m + 1) - 1
    let D := regStepBound C invEta conf
    (𝔼 y : Fin N → Bool,
      (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))) ()).map
          Prod.fst).toOuterMeasure
        {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
             (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
             Bad π y}).toReal) ≤ δ₂ := by
  classical
  intro m N D
  set p : RegIn := ((C, x), (invEta, conf, budget))
  set cardBool : ℝ≥0∞ := (Fintype.card (Fin N → Bool) : ℝ≥0∞)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
  have hcardBool_eq : cardBool = ENNReal.ofReal (Fintype.card (Fin N → Bool) : ℝ) :=
    (ENNReal.ofReal_natCast _).symm
  let Ev (y : Fin N → Bool) (π : List (List Bool × Bool)) : Prop :=
    π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
      (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧ Bad π y
  have hstatic : ∀ π : List (List Bool × Bool),
      π.length ≤ D → (π.map Prod.fst).Nodup → (∀ e ∈ π, e.1.length ≤ m) →
      (∑ y : Fin N → Bool,
        if Ev (restrictInput (restrictionOfList m π) y) π then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal δ₂ * cardBool := by
    intro π hlen hnd heach
    have h1 : (∑ y : Fin N → Bool,
          if Ev (restrictInput (restrictionOfList m π) y) π then (1 : ℝ≥0∞) else 0) ≤
        ∑ y : Fin N → Bool,
          if Bad π (restrictInput (restrictionOfList m π) y) then (1 : ℝ≥0∞) else 0 :=
      Finset.sum_le_sum fun y _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2.2.2 h2
        · exact bot_le
        · exact le_rfl
    have h2 : (∑ y : Fin N → Bool,
          if Bad π (restrictInput (restrictionOfList m π) y) then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (unifProbPred (fun z : Fin N → Bool ↦
          Bad π (restrictInput (restrictionOfList m π) z))) * cardBool := by
      rw [unifProbPred_eq_unifProb, unifProb_eq_card_div, ENNReal.ofReal_div_of_pos hcard_pos,
        ENNReal.ofReal_natCast, ← hcardBool_eq,
        ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    exact h1.trans (h2.le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hBad π hlen hnd heach))
      cardBool))
  by_cases hmax0 : C.maxParallelSlots = 0
  · have hprog : algorithmicRegularityProg dec p = pure [] :=
      algorithmicRegularityProg_of_zero dec hmax0
    have hri0 : ∀ y : Fin N → Bool, restrictInput (restrictionOfList m []) y = y := fun y ↦ by
      funext i; exact restrictInput_eq_of_none (by simp [restrictionOfList_apply])
    have hsum := hstatic [] (by simp) (by simp) (by simp)
    simp_rw [hri0] at hsum
    have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [cardBool]))
      hsum
    rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ₂, hcardBool_eq, ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at htoR
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hcard_pos]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans htoR
    rw [hprog, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.toOuterMeasure_pure_apply]
    change (Set.indicator {π | Ev y π} (fun _ ↦ (1 : ℝ≥0∞)) []).toReal ≤
      (if Ev y [] then (1 : ℝ≥0∞) else 0).toReal
    by_cases hEv : Ev y [] <;> simp [Set.indicator, hEv]
  · have hprog : algorithmicRegularityProg dec p =
        Prod.fst <$> OracleComp.iterate D (regStep dec p) ([], false) :=
      algorithmicRegularityProg_of_ne_zero dec hmax0
    let EvSt (y : Fin N → Bool) (st : RegState) : Prop := Ev y st.1
    let Target (k : ℕ) (π : List (List Bool × Bool)) : ℝ≥0∞ :=
      ∑ y : Fin N → Bool,
        ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m
            (restrictInput (restrictionOfList m π) y)))
          (OracleComp.iterate k (regStep dec p) (π, false)) ()).map Prod.fst).toOuterMeasure
          {st | EvSt (restrictInput (restrictionOfList m π) y) st}
    have hind : ∀ (k : ℕ) (π : List (List Bool × Bool)),
        π.length + k ≤ D → (π.map Prod.fst).Nodup → (∀ e ∈ π, e.1.length ≤ m) →
        Target k π ≤ ENNReal.ofReal δ₂ * cardBool := by
      intro k
      induction k with
      | zero =>
        intro π hlen hnd heach
        have hst : Target 0 π = ∑ y : Fin N → Bool,
            if Ev (restrictInput (restrictionOfList m π) y) π then (1 : ℝ≥0∞) else 0 := by
          dsimp only [Target]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map,
            PMF.toOuterMeasure_pure_apply]
          by_cases hEv : Ev (restrictInput (restrictionOfList m π) y) π <;>
            simp [EvSt, hEv]
        rw [hst]
        exact hstatic π (by omega) hnd heach
      | succ k ih =>
        intro π hlen hnd heach
        set R := restrictionOfList m π
        set hhProg := heavyHitterProg dec
          ((restrictCircuit C π, x), (invEta, regStepConf C invEta conf, budget))
        let afterHH (y : Fin N → Bool) (optW : Option (List Bool)) : PMF RegState :=
          (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
            ((if optW.isSome then
                let w := optW.getD []
                if π.any (fun entry ↦ entry.1 == w) then pure (π, true)
                else do
                  let ans ← List.take 1 <$>
                    ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
                  pure (π ++ [(w, ans.headD false)], false)
              else pure (π, true)) >>= OracleComp.iterate k (regStep dec p)) ()).map Prod.fst
        have hunfold : ∀ y : Fin N → Bool,
            ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
              (OracleComp.iterate (k + 1) (regStep dec p) (π, false)) ()).map Prod.fst) =
            (ProbComp.eval hhProg).bind (afterHH y) := fun y ↦ by
          rw [OracleComp.iterate_succ_bind, regStep_false]
          simp only [bind_assoc, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            PMF.bind_map, PMF.map_bind]
          dsimp only [hhProg, afterHH, p, Function.comp_def]
          simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
        have hswap : Target (k + 1) π =
            ∑' optW : Option (List Bool), ProbComp.eval hhProg optW *
              ∑ y : Fin N → Bool,
                (afterHH y optW).toOuterMeasure {st | EvSt (restrictInput R y) st} := by
          change (∑ y : Fin N → Bool,
            ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
              (OracleComp.iterate (k + 1) (regStep dec p) (π, false)) ()).map
                Prod.fst).toOuterMeasure {st | EvSt (restrictInput R y) st}) = _
          simp_rw [hunfold, PMF.toOuterMeasure_bind_apply]
          rw [ennreal_sum_tsum]
          refine tsum_congr fun optW ↦ by rw [Finset.mul_sum]
        rw [hswap]
        have hbranch : ∀ optW : Option (List Bool),
            optW ∈ (ProbComp.eval hhProg).support →
            (∑ y : Fin N → Bool,
              (afterHH y optW).toOuterMeasure {st | EvSt (restrictInput R y) st}) ≤
              ENNReal.ofReal δ₂ * cardBool := by
          intro optW hoptW
          have hstop_case : ∀ (_ : ∀ y : Fin N → Bool, afterHH y optW = PMF.pure (π, true)),
              (∑ y : Fin N → Bool,
                (afterHH y optW).toOuterMeasure {st | EvSt (restrictInput R y) st}) ≤
                ENNReal.ofReal δ₂ * cardBool := fun hact ↦ by
            have heq : (∑ y : Fin N → Bool,
                  (afterHH y optW).toOuterMeasure {st | EvSt (restrictInput R y) st}) =
                ∑ y : Fin N → Bool,
                  if Ev (restrictInput R y) π then (1 : ℝ≥0∞) else 0 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [hact y, PMF.toOuterMeasure_pure_apply]
              by_cases hEv : Ev (restrictInput R y) π <;> simp [EvSt, hEv]
            rw [heq]; exact hstatic π (by omega) hnd heach
          cases optW with
          | none =>
            refine hstop_case fun y ↦ ?_
            dsimp only [afterHH]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind,
              iterate_regStep_done, ProbOracleComp.runWith_pure, PMF.pure_map]
          | some w =>
            by_cases hdup : (π.any fun entry ↦ entry.1 == w) = true
            · refine hstop_case fun y ↦ ?_
              dsimp only [afterHH]
              simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, hdup, pure_bind,
                iterate_regStep_done, ProbOracleComp.runWith_pure, PMF.pure_map]
            · have hnot_dup : (π.any fun entry ↦ entry.1 == w) = false :=
                Bool.eq_false_iff.mpr hdup
              have hw_len : w.length ≤ m := by
                have h1 := heavyHitterProg_word_length_le dec _ hoptW
                rwa [queryWidth_restrictCircuit] at h1
              have h1 := encodeQueryNat_pos w
              have h2 := encodeQueryNat_lt_of_length_le hw_len
              set i : Fin N := ⟨encodeQueryNat w - 1, by omega⟩
              have hqi : queryWordOfFin m i = w := by
                have hdec := decodeQueryNat_succ_eq_some m i
                have hval : i.val + 1 = encodeQueryNat w := by dsimp only [i]; omega
                rw [hval, decodeQueryNat_encodeQueryNat] at hdec
                exact (Option.some.inj hdec).symm
              have hi_none : R i = none := by
                dsimp only [R]; simp only [restrictionOfList_apply]
                rw [hqi]
                have hf : π.find? (fun e ↦ e.1 == w) = none := by
                  rw [List.find?_eq_none]
                  exact List.any_eq_false.mp hnot_dup
                simp [hf]
              let f_z (z : Fin N → Bool) : ℝ≥0∞ :=
                ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m z))
                  (OracleComp.iterate k (regStep dec p) (π ++ [(w, z i)], false)) ()).map
                  Prod.fst).toOuterMeasure {st | EvSt z st}
              have hsum_eq : (∑ y : Fin N → Bool,
                  (afterHH y (some w)).toOuterMeasure {st | EvSt (restrictInput R y) st}) =
                  ∑ y : Fin N → Bool, f_z (restrictInput R y) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                dsimp only [afterHH, f_z]
                simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, hnot_dup,
                  Bool.false_eq_true, bind_assoc, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, oracleHandler_apply,
                  PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, List.take_succ_cons,
                  List.take_zero, List.headD_cons, pure_bind]
                have ho := congrFun (oracleFinVec_oracleOfFinVec m (restrictInput R y)) i
                rw [oracleFinVec_apply, hqi] at ho
                rw [ho]
              have hsplit := sum_restrictInput_split R hi_none f_z
              have hupd : ∀ b : Bool,
                  restrictionOfList m (π ++ [(w, b)]) = Function.update R i (some b) := fun b ↦ by
                rw [← hqi]; exact restrictionOfList_append_fresh hi_none b
              have hbranch_eq : ∀ b : Bool,
                  (∑ y : Fin N → Bool, f_z (restrictInput (Function.update R i (some b)) y)) =
                    Target k (π ++ [(w, b)]) := fun b ↦ by
                dsimp only [Target, f_z]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [hupd b, restrictInput_eq_of_some (b := b) (by simp)]
              have hnd_new : ∀ b : Bool, ((π ++ [(w, b)]).map Prod.fst).Nodup := fun b ↦ by
                rw [List.map_append, List.map_singleton, List.nodup_append]
                refine ⟨hnd, List.nodup_singleton _, fun a ha a' ha' heq ↦ ?_⟩
                simp only [List.mem_singleton] at ha'; subst ha'; subst heq
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                have := List.any_eq_false.mp hnot_dup e he; simp at this
              have heach_new : ∀ b : Bool, ∀ e ∈ π ++ [(w, b)], e.1.length ≤ m := fun b e he ↦ by
                simp only [List.mem_append, List.mem_singleton] at he
                rcases he with h1 | rfl
                · exact heach e h1
                · exact hw_len
              have h2mul : (2 : ℝ≥0∞) * ∑ y : Fin N → Bool, f_z (restrictInput R y) ≤
                  (2 : ℝ≥0∞) * (ENNReal.ofReal δ₂ * cardBool) := by
                rw [hsplit, hbranch_eq false, hbranch_eq true, two_mul]
                exact add_le_add (ih _ (by simp; omega) (hnd_new false) (heach_new false))
                  (ih _ (by simp; omega) (hnd_new true) (heach_new true))
              rw [hsum_eq]
              exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp h2mul
        calc (∑' optW, ProbComp.eval hhProg optW *
                ∑ y : Fin N → Bool,
                  (afterHH y optW).toOuterMeasure {st | EvSt (restrictInput R y) st})
            ≤ ∑' optW, ProbComp.eval hhProg optW * (ENNReal.ofReal δ₂ * cardBool) := by
              refine tsum_le_tsum fun optW ↦ ?_
              by_cases hsup : optW ∈ (ProbComp.eval hhProg).support
              · exact mul_le_mul_right (hbranch optW hsup) _
              · have h0 : ProbComp.eval hhProg optW = 0 := by
                  rwa [PMF.mem_support_iff, not_not] at hsup
                rw [h0, zero_mul, zero_mul]
          _ = (∑' optW, ProbComp.eval hhProg optW) * (ENNReal.ofReal δ₂ * cardBool) :=
              ENNReal.tsum_mul_right
          _ = ENNReal.ofReal δ₂ * cardBool := by rw [(ProbComp.eval hhProg).tsum_coe, one_mul]
    have hD_ind := hind D [] (by simp) (by simp) (by simp)
    have hri0 : ∀ y : Fin N → Bool, restrictInput (restrictionOfList m []) y = y := fun y ↦ by
      funext i; exact restrictInput_eq_of_none (by simp [restrictionOfList_apply])
    have hmap : ∀ y : Fin N → Bool,
        (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec p) ()).map Prod.fst).toOuterMeasure {π | Ev y π}) =
        ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m
            (restrictInput (restrictionOfList m []) y)))
          (OracleComp.iterate D (regStep dec p) ([], false)) ()).map Prod.fst).toOuterMeasure
          {st | EvSt (restrictInput (restrictionOfList m []) y) st} := fun y ↦ by
      rw [hprog, hri0 y, ProbOracleComp.runWith_map, PMF.map_comp]
      have hfn : ((Prod.fst : List (List Bool × Bool) × Unit → List (List Bool × Bool)) ∘
          Prod.map (Prod.fst : RegState → List (List Bool × Bool)) (id : Unit → Unit)) =
          (Prod.fst : RegState → List (List Bool × Bool)) ∘
            (Prod.fst : RegState × Unit → RegState) := rfl
      rw [hfn, ← PMF.map_comp, PMF.toOuterMeasure_map_apply]; rfl
    have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [cardBool]))
      hD_ind
    rw [ENNReal.toReal_sum (fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₂, hcardBool_eq,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at htoR
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hcard_pos]
    have hsum_eq : (∑ y : Fin N → Bool,
          (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
            (algorithmicRegularityProg dec p) ()).map Prod.fst).toOuterMeasure
            {π | Ev y π}).toReal) =
        ∑ y : Fin N → Bool,
          (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m
              (restrictInput (restrictionOfList m []) y)))
            (OracleComp.iterate D (regStep dec p) ([], false)) ()).map Prod.fst).toOuterMeasure
            {st | EvSt (restrictInput (restrictionOfList m []) y) st}).toReal :=
      Finset.sum_congr rfl fun y _ ↦ congrArg ENNReal.toReal (hmap y)
    exact hsum_eq.le.trans htoR

/-! ### Part 2: Combined Classical Oracle Simulator `simCircuitProg` -/

/-- Generic combined classical oracle simulator for a layered quantum oracle circuit `C` on input
`x`: strips empty queries if `C.maxParallelSlots = 0`, otherwise runs `algorithmicRegularityProg`
followed by `approxExpectProg` at accuracy `1/100` and thresholds at `1/2`. -/
noncomputable def simCircuitProg (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) : WordOracleComp Unit Bool :=
  let C := p.1.1
  let x := p.1.2
  let invEta := p.2.1
  let conf := p.2.2.1
  let budget := p.2.2.2
  if C.maxParallelSlots == 0 then
    ProbOracleComp.sample (dec ((stripEmptyQueries C, x), budget))
  else do
    let π ← algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))
    let val ← ProbOracleComp.sample
      (approxExpectProg dec ((restrictCircuit C π, x), (100, conf, budget)))
    pure (decide (approxExpDenom 100 conf ≤ 2 * val))

/-- Strict oracle PPT certificate for `simCircuitProg`. -/
theorem isOraclePPTOn_simCircuitProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsOraclePPTOn (Operation := Unit) encRegIn encBool (simCircuitProg dec) := by
  have hC : ComputableInPolyTime (fun p : RegIn ↦ p.1.1) encRegIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'.fst'
  have hx : ComputableInPolyTime (fun p : RegIn ↦ p.1.2) encRegIn encBits :=
    ComputableInPolyTime.id'.fst'.snd'
  have hconf : ComputableInPolyTime (fun p : RegIn ↦ p.2.2.1) encRegIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hbud : ComputableInPolyTime (fun p : RegIn ↦ p.2.2.2) encRegIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'
  have hzero : ComputableInPolyTime (fun p : RegIn ↦ decide ((p.1.1.maxParallelSlots == 0) = true))
      encRegIn encBool :=
    (ComputableInPolyTime.unary_beq (computableInPolyTime_maxParallelSlots.comp hC)
      (ComputableInPolyTime.const 0)).of_enc_eq fun p ↦ by
        cases h : (p.1.1.maxParallelSlots == 0) <;> simp [h]
  have hbr0_arg : ComputableInPolyTime
      (fun p : RegIn ↦ ((stripEmptyQueries p.1.1, p.1.2), p.2.2.2))
      encRegIn (encPair (encPair encLayeredCircuit encBits) encUnary) :=
    ((computableInPolyTime_stripEmptyQueries.comp hC).prod hx).prod hbud
  have hbr0 : IsOraclePPTOn (Operation := Unit) encRegIn encBool
      (fun p : RegIn ↦ ProbOracleComp.sample (dec ((stripEmptyQueries p.1.1, p.1.2), p.2.2.2))) :=
    (IsPPTOn.preprocess hdec hbr0_arg).isOraclePPTOn
  let encQ := encPair encRegIn (encList (encPair encBits encBool))
  have hq1 : ComputableInPolyTime (fun q : RegIn × List (List Bool × Bool) ↦ q.1) encQ encRegIn :=
    ComputableInPolyTime.id'.fst'
  have hqπ : ComputableInPolyTime (fun q : RegIn × List (List Bool × Bool) ↦ q.2)
      encQ (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'
  have hres : ComputableInPolyTime
      (fun q : RegIn × List (List Bool × Bool) ↦ restrictCircuit q.1.1.1 q.2)
      encQ encLayeredOracleCircuit :=
    (computableInPolyTime_restrictCircuit.comp ((hC.comp hq1).prod hqπ)).of_enc_eq fun _ ↦ rfl
  have hestArg : ComputableInPolyTime
      (fun q : RegIn × List (List Bool × Bool) ↦
        ((restrictCircuit q.1.1.1 q.2, q.1.1.2), (100, q.1.2.2.1, q.1.2.2.2)))
      encQ encApproxExpIn :=
    (hres.prod (hx.comp hq1)).prod
      ((ComputableInPolyTime.const 100).prod ((hconf.comp hq1).prod (hbud.comp hq1)))
  have hstep2 : IsOraclePPTOn (Operation := Unit) encQ encUnary
      (fun q : RegIn × List (List Bool × Bool) ↦
        ProbOracleComp.sample
          (approxExpectProg dec ((restrictCircuit q.1.1.1 q.2, q.1.1.2),
            (100, q.1.2.2.1, q.1.2.2.2)))) :=
    (IsPPTOn.preprocess (isPPTOn_approxExpectProg hdec) hestArg).isOraclePPTOn
  have hbind : IsOraclePPTOn (Operation := Unit) encRegIn encUnary
      (fun p : RegIn ↦ do
        let π ← algorithmicRegularityProg dec p
        ProbOracleComp.sample
          (approxExpectProg dec ((restrictCircuit p.1.1 π, p.1.2), (100, p.2.2.1, p.2.2.2)))) :=
    (isOraclePPTOn_algorithmicRegularityProg hdec).bind_with hstep2
  have hdenom : ComputableInPolyTime (fun q : RegIn × ℕ ↦ approxExpDenom 100 q.1.2.2.1)
      (encPair encRegIn encUnary) encUnary :=
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 128000000)
      (ComputableInPolyTime.unary_add' (hconf.comp ComputableInPolyTime.id'.fst')
        (ComputableInPolyTime.const 2))).of_enc_eq fun q ↦ by
      apply congrArg encUnary
      simp only [approxExpDenom_eq, approxExpSamples_eq, estGrid_eq]
      dsimp only [Function.comp_def]
      norm_num
      ring
  have hthresh : ComputableInPolyTime
      (fun q : RegIn × ℕ ↦ decide (approxExpDenom 100 q.1.2.2.1 ≤ 2 * q.2))
      (encPair encRegIn encUnary) encBool :=
    ComputableInPolyTime.unary_le.comp
      (hdenom.prod
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ComputableInPolyTime.id'.snd'))
  have hbr1 : IsOraclePPTOn (Operation := Unit) encRegIn encBool
      (fun p : RegIn ↦ do
        let π ← algorithmicRegularityProg dec p
        let val ← ProbOracleComp.sample
          (approxExpectProg dec ((restrictCircuit p.1.1 π, p.1.2), (100, p.2.2.1, p.2.2.2)))
        pure (decide (approxExpDenom 100 p.2.2.1 ≤ 2 * val))) :=
    (IsOraclePPTOn.map_with
      (f := fun (p : RegIn) (val : ℕ) ↦ decide (approxExpDenom 100 p.2.2.1 ≤ 2 * val))
      hbind hthresh).congr fun p _ oracle s ↦ by
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.map_bind]
      rfl
  exact (IsOraclePPTOn.ite hzero hbr0 hbr1).congr fun p _ _ _ ↦ by
    unfold simCircuitProg; rfl

private lemma expect_restrictCircuit_eq_restrictAlg {C : LayeredOracleCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) {π : List (List Bool × Bool)} (hnd : (π.map Prod.fst).Nodup) :
    (𝔼 z : Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool,
      ((restrictCircuit C π).toParallelQuantumAlg x).acceptProb z) =
    𝔼 z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
      ((C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)).acceptProb z := by
  have hm : (restrictCircuit C π).queryWidth = C.queryWidth := queryWidth_restrictCircuit C π
  have hRwf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
  let e : (Fin (2 ^ (C.queryWidth + 1) - 1) → Bool) ≃
      (Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool) :=
    Equiv.arrowCongr (finCongr (by rw [hm])) (Equiv.refl Bool)
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.card_univ, ← Fintype.card_congr e]
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hz_eq : e z =
      oracleFinVec (restrictCircuit C π).queryWidth (oracleOfFinVec C.queryWidth z) := by
    funext i
    have hi : oracleFinVec (restrictCircuit C π).queryWidth (oracleOfFinVec C.queryWidth z) i =
        oracleFinVec C.queryWidth (oracleOfFinVec C.queryWidth z)
          (finCongr (by rw [hm]) i) := by
      have hgen : ∀ m₁ m₂ (h : m₁ = m₂) (j : Fin (2 ^ (m₁ + 1) - 1)),
          oracleFinVec m₁ (oracleOfFinVec C.queryWidth z) j =
            oracleFinVec m₂ (oracleOfFinVec C.queryWidth z) (finCongr (by rw [h]) j) := by
        intro m₁ m₂ h j; subst h; rfl
      exact hgen _ _ hm i
    rw [hi, oracleFinVec_oracleOfFinVec]
    simp [e]
  rw [hz_eq, (restrictCircuit C π).toParallelQuantumAlg_acceptProb hRwf,
    acceptProb_restrictCircuit hC hnd, ← C.toParallelQuantumAlg_acceptProb hC,
    ParallelQuantumAlg.restrictAlg_acceptProb]
  congr 1
  funext i
  rw [oracleFinVec_apply]
  simp only [restrictOracleList_apply]
  cases hf : π.find? (fun p ↦ p.1 == queryWordOfFin C.queryWidth i) with
  | some p =>
    have hr : restrictionOfList C.queryWidth π i = some p.2 := by
      simp only [restrictionOfList_apply]; rw [hf]; rfl
    rw [restrictInput_eq_of_some hr]
  | none =>
    have hr : restrictionOfList C.queryWidth π i = none := by
      simp only [restrictionOfList_apply]; rw [hf]; rfl
    rw [restrictInput_eq_of_none hr]
    have ho := congrFun (oracleFinVec_oracleOfFinVec C.queryWidth z) i
    simpa [oracleFinVec_apply] using ho.symm

private lemma runWith_simCircuitProg_eq_of_eqOn
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) (p : RegIn)
    {O₁ O₂ : Oracle} (hEq : ∀ w, w.length ≤ p.1.1.queryWidth → O₁ w = O₂ w) :
    ProbOracleComp.runWith (oracleHandler O₁) (simCircuitProg dec p) () =
      ProbOracleComp.runWith (oracleHandler O₂) (simCircuitProg dec p) () := by
  unfold simCircuitProg
  dsimp only
  split_ifs with h0
  · simp
  · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      runWith_algorithmicRegularityProg_eq_of_eqOn dec p hEq]
    refine pmf_bind_congr_support _ _ _ fun a _ ↦ ?_
    simp

private lemma pmf_bind_outerMeasure_split {α β : Type} (μ : PMF α) (K : α → PMF β)
    (B : Set β) (E₁ E₂ : Set α) (c : ℝ≥0∞)
    (hstep : ∀ a : α, (K a).toOuterMeasure B ≤
      E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) a + E₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) a + c) :
    (μ.bind K).toOuterMeasure B ≤ μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ + c := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ a : α,
      μ a * (E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) a + E₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) a + c) =
      E₁.indicator μ a + E₂.indicator μ a + μ a * c := fun a ↦ by
    rw [mul_add, mul_add]
    congr 1; congr 1
    · by_cases h : a ∈ E₁ <;> simp [Set.indicator, h]
    · by_cases h : a ∈ E₂ <;> simp [Set.indicator, h]
  calc (∑' a, μ a * (K a).toOuterMeasure B)
      ≤ ∑' a, μ a * (E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) a +
          E₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) a + c) :=
        tsum_le_tsum fun a ↦ mul_le_mul_right (hstep a) _
    _ = ∑' a, (E₁.indicator μ a + E₂.indicator μ a + μ a * c) := tsum_congr hterm
    _ = (∑' a, E₁.indicator μ a) + (∑' a, E₂.indicator μ a) + (∑' a, μ a) * c := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right]
    _ = μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ + c := by
        rw [μ.tsum_coe, one_mul, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]

/-- **Core single-input random-oracle failure bound for `simCircuitProg`**: if `dec` decides every
circuit queried by `simCircuitProg` (the zero-slot stripped circuit, all regularity-finder circuits,
and all expectation-estimation circuits) and every `(1 / invEta)`-regular restriction concentrates
within `1/100` except with probability `≤ δ₂`, then the random-oracle probability that
`simCircuitProg` fails to maintain `(2/3, 1/3)` acceptance fidelity for `C` on `x` is at most
`3 * ((1 / 2) ^ conf + δ₂ + (1 / 2) ^ conf)`. -/
theorem simCircuitProg_fail_prob_le
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredOracleCircuit} {x : List Bool} (hC : C.WellFormed x.length)
    {invEta conf budget : ℕ} (hinv : 1 ≤ invEta)
    (hdec0 : C.maxParallelSlots = 0 →
      (2 / 3 ≤ (stripEmptyQueries C).acceptProb x →
        2 / 3 ≤ Pr[dec ((stripEmptyQueries C, x), budget)]) ∧
      ((stripEmptyQueries C).acceptProb x ≤ 1 / 3 →
        Pr[dec ((stripEmptyQueries C, x), budget)] ≤ 1 / 3))
    (hdec_reg : 1 ≤ C.maxParallelSlots →
      ∀ (π : List (List Bool × Bool)),
        π.length ≤ regStepBound C invEta conf →
        (π.map Prod.fst).Nodup →
        (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
        let R := restrictCircuit C π
        ∀ (aBits bBits : List Bool) (r : Fin R.effectiveRounds) (j : Fin R.effectiveSlots),
          let P := prefixIntervalCircuit R x r.val j.val aBits bBits
          let invInner := R.effectiveRounds * R.effectiveSlots * max (4 * max invEta 1) 1
          ∀ words : Fin (2 * (P.effectiveRounds * P.effectiveSlots)) →
              BitString (2 * trinomialLimb P.queryWidth),
            let H := substHashCircuit P (trinomialLimb P.queryWidth)
              ((List.ofFn words).map List.ofFn)
            ∀ idx < estGrid (2 * max invInner 1),
              let A := qncAmplify H [] (estAmpCopies (2 * max invInner 1))
                ((idx + 1) * (8 * estGrid (2 * max invInner 1)))
              (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
              (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3))
    (hdec_exp : 1 ≤ C.maxParallelSlots →
      ∀ (π : List (List Bool × Bool)),
        π.length ≤ regStepBound C invEta conf →
        (π.map Prod.fst).Nodup →
        (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
        let R := restrictCircuit C π
        ∀ words : Fin (2 * (R.effectiveRounds * R.effectiveSlots)) →
            BitString (2 * trinomialLimb R.queryWidth),
          let H := substHashCircuit R (trinomialLimb R.queryWidth)
            ((List.ofFn words).map List.ofFn)
          ∀ idx < estGrid (2 * max 100 1),
            let A := qncAmplify H x (estAmpCopies (2 * max 100 1))
              ((idx + 1) * (8 * estGrid (2 * max 100 1)))
            (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
            (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3))
    {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hconc : 1 ≤ C.maxParallelSlots →
      ∀ (π : List (List Bool × Bool)),
        π.length ≤ regStepBound C invEta conf →
        (π.map Prod.fst).Nodup →
        (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
        ((C.toParallelQuantumAlg x).restrictAlg
          (restrictionOfList C.queryWidth π)).IsRegular ((1 : ℝ) / invEta) →
        unifProbPred (fun z : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool ↦
          (1 / 100 : ℝ) ≤
            |((C.toParallelQuantumAlg x).restrictAlg
                (restrictionOfList C.queryWidth π)).acceptProb z -
              𝔼 w : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool,
                ((C.toParallelQuantumAlg x).restrictAlg
                  (restrictionOfList C.queryWidth π)).acceptProb w|) ≤ δ₂) :
    randomOracleMeasure {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec ((C, x), (invEta, conf, budget))) O x <
            2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb (fun _ ↦ simCircuitProg dec ((C, x), (invEta, conf, budget))) O
            x)} ≤
      ENNReal.ofReal (3 * ((1 / 2 : ℝ) ^ conf + δ₂ + (1 / 2 : ℝ) ^ conf)) := by
  classical
  set p : RegIn := ((C, x), (invEta, conf, budget))
  set m := C.queryWidth
  set N := 2 ^ (m + 1) - 1
  set D := regStepBound C invEta conf
  by_cases hmax0 : C.maxParallelSlots = 0
  · have hemp : {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x < 2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x)} = ∅ := by
      ext O; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hacc : C.acceptProb O x = (stripEmptyQueries C).acceptProb x :=
        (acceptProb_stripEmptyQueries hmax0 O x).symm
      have horac : oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x =
          Pr[dec ((stripEmptyQueries C, x), budget)] := by
        rw [oracleAcceptProb_eq]
        unfold simCircuitProg
        simp only [p, hmax0, beq_self_eq_true, ↓reduceIte, ProbOracleComp.runWith_sample,
          PMF.map_comp]
        have hfn : (Prod.fst ∘ fun b : Bool ↦ (b, ())) = id := rfl
        rw [hfn, PMF.map_id]
      rw [hacc, horac]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith [(hdec0 hmax0).1 h1]
      · linarith [(hdec0 hmax0).2 h1]
    rw [hemp, measure_empty]; exact bot_le
  · have hpos : 1 ≤ C.maxParallelSlots := Nat.pos_of_ne_zero hmax0
    let FailY (y : Fin N → Bool) : Prop :=
      (2 / 3 ≤ C.acceptProb (oracleOfFinVec m y) x ∧
        oracleAcceptProb (fun _ ↦ simCircuitProg dec p) (oracleOfFinVec m y) x < 2 / 3) ∨
      (C.acceptProb (oracleOfFinVec m y) x ≤ 1 / 3 ∧
        1 / 3 < oracleAcceptProb (fun _ ↦ simCircuitProg dec p) (oracleOfFinVec m y) x)
    have hpre : {O : Oracle |
        (2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x < 2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x)} =
        {O : Oracle | oracleFinVec m O ∈ {y | FailY y}} := by
      ext O
      have hEq : ∀ w, w.length ≤ m → O w = oracleOfFinVec m (oracleFinVec m O) w := fun w hw ↦ by
        have h1 := encodeQueryNat_pos w
        have h2 := encodeQueryNat_lt_of_length_le hw
        set i : Fin N := ⟨encodeQueryNat w - 1, by omega⟩
        have hqi : queryWordOfFin m i = w := by
          have hdec := decodeQueryNat_succ_eq_some m i
          have hval : i.val + 1 = encodeQueryNat w := by dsimp only [i]; omega
          rw [hval, decodeQueryNat_encodeQueryNat] at hdec
          exact (Option.some.inj hdec).symm
        have ho := congrFun (oracleFinVec_oracleOfFinVec m (oracleFinVec m O)) i
        rw [oracleFinVec_apply, oracleFinVec_apply, hqi] at ho
        exact ho.symm
      have hc : C.acceptProb O x = C.acceptProb (oracleOfFinVec m (oracleFinVec m O)) x := by
        rw [← C.toParallelQuantumAlg_acceptProb hC, ← C.toParallelQuantumAlg_acceptProb hC,
          oracleFinVec_oracleOfFinVec]
      have hm_eq : oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x =
          oracleAcceptProb (fun _ ↦ simCircuitProg dec p)
            (oracleOfFinVec m (oracleFinVec m O)) x := by
        rw [oracleAcceptProb_eq, oracleAcceptProb_eq,
          runWith_simCircuitProg_eq_of_eqOn dec p hEq]
      change ((2 / 3 ≤ C.acceptProb O x ∧
          oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x < 2 / 3) ∨
        (C.acceptProb O x ≤ 1 / 3 ∧
          1 / 3 < oracleAcceptProb (fun _ ↦ simCircuitProg dec p) O x)) ↔
        FailY (oracleFinVec m O)
      dsimp only [FailY]
      rw [hc, hm_eq]
    rw [hpre, randomOracleMeasure_preimage_oracleFinVec]
    refine ENNReal.ofReal_le_ofReal ?_
    let WrongBit (y : Fin N → Bool) (b : Bool) : Prop :=
      (2 / 3 ≤ C.acceptProb (oracleOfFinVec m y) x ∧ b = false) ∨
      (C.acceptProb (oracleOfFinVec m y) x ≤ 1 / 3 ∧ b = true)
    let errY (y : Fin N → Bool) : ℝ :=
      (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y)) (simCircuitProg dec p) ()).map
        Prod.fst).toOuterMeasure {b | WrongBit y b}).toReal
    have herr_nn : ∀ y, 0 ≤ errY y := fun _ ↦ ENNReal.toReal_nonneg
    have hfail_gt : ∀ y : Fin N → Bool, FailY y → 1 / 3 < errY y := by
      intro y hy
      set μ := (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
        (simCircuitProg dec p) ()).map Prod.fst
      have htot : (μ true).toReal + (μ false).toReal = 1 := by
        have h1 : μ true + μ false = 1 := by
          have := μ.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at this; exact this
        rw [← ENNReal.toReal_add (PMF.apply_ne_top μ true) (PMF.apply_ne_top μ false), h1,
          ENNReal.toReal_one]
      have hμ_eq : oracleAcceptProb (fun _ ↦ simCircuitProg dec p) (oracleOfFinVec m y) x =
          (μ true).toReal := oracleAcceptProb_eq _ _ _
      rcases hy with ⟨hc, hlt⟩ | ⟨hc, hgt⟩
      · have hsub : ({false} : Set Bool) ⊆ {b | WrongBit y b} := fun b hb ↦ by
          rw [Set.mem_singleton_iff] at hb; exact Or.inl ⟨hc, hb⟩
        have hge : (μ false).toReal ≤ errY y := by
          dsimp only [errY]
          calc (μ false).toReal = (μ.toOuterMeasure {false}).toReal := by
                rw [PMF.toOuterMeasure_apply_singleton]
            _ ≤ (μ.toOuterMeasure {b | WrongBit y b}).toReal :=
                Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
        rw [hμ_eq] at hlt
        linarith
      · have hsub : ({true} : Set Bool) ⊆ {b | WrongBit y b} := fun b hb ↦ by
          rw [Set.mem_singleton_iff] at hb; exact Or.inr ⟨hc, hb⟩
        have hge : (μ true).toReal ≤ errY y := by
          dsimp only [errY]
          calc (μ true).toReal = (μ.toOuterMeasure {true}).toReal := by
                rw [PMF.toOuterMeasure_apply_singleton]
            _ ≤ (μ.toOuterMeasure {b | WrongBit y b}).toReal :=
                Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
        rw [hμ_eq] at hgt
        linarith
    have hmarkov_fin : unifProbPred FailY ≤ 3 * (𝔼 y : Fin N → Bool, errY y) := by
      rw [unifProbPred_eq_expect, Finset.mul_expect]
      refine Finset.expect_le_expect fun y _ ↦ ?_
      split_ifs with hy
      · linarith [hfail_gt y hy]
      · linarith [herr_nn y]
    refine hmarkov_fin.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    let RegGood (y : Fin N → Bool) (π : List (List Bool × Bool)) : Prop :=
      π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
        (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
        ((C.toParallelQuantumAlg x).restrictAlg
          (restrictionOfList m π)).IsRegular ((1 : ℝ) / invEta)
    let μOf (π : List (List Bool × Bool)) : ℝ :=
      𝔼 z : Fin N → Bool,
        ((C.toParallelQuantumAlg x).restrictAlg (restrictionOfList m π)).acceptProb z
    let ConcBad (π : List (List Bool × Bool)) (y : Fin N → Bool) : Prop :=
      ((C.toParallelQuantumAlg x).restrictAlg
        (restrictionOfList m π)).IsRegular ((1 : ℝ) / invEta) ∧
      (1 / 100 : ℝ) ≤ |C.acceptProb (oracleOfFinVec m y) x - μOf π|
    let regPMF (y : Fin N → Bool) : PMF (List (List Bool × Bool)) :=
      (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
        (algorithmicRegularityProg dec p) ()).map Prod.fst
    have herr_split : ∀ y : Fin N → Bool,
        errY y ≤
          ((regPMF y).toOuterMeasure {π | ¬ RegGood y π}).toReal +
          ((regPMF y).toOuterMeasure {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
            (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π y}).toReal +
          (1 / 2 : ℝ) ^ conf := by
      intro y
      have hsim_eq : (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
            (simCircuitProg dec p) ()).map Prod.fst =
          (regPMF y).bind fun π ↦
            (ProbComp.eval (approxExpectProg dec
              ((restrictCircuit C π, x), (100, conf, budget)))).map
              fun val ↦ decide (approxExpDenom 100 conf ≤ 2 * val) := by
        unfold simCircuitProg regPMF
        simp only [p, hmax0, beq_iff_eq, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun a _ ↦ ?_
        simp only [Function.comp_def, PMF.pure_map]
        rfl
      have hstep_le : ∀ π : List (List Bool × Bool),
          (((ProbComp.eval (approxExpectProg dec
              ((restrictCircuit C π, x), (100, conf, budget)))).map
            fun val ↦ decide (approxExpDenom 100 conf ≤ 2 * val)).toOuterMeasure
              {b | WrongBit y b}) ≤
          ({π' | ¬ RegGood y π'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) π +
          ({π' | π'.length ≤ D ∧ (π'.map Prod.fst).Nodup ∧
            (∀ e ∈ π', e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π' y}).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) π +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ conf) := by
        intro π
        by_cases hRG : RegGood y π
        · by_cases hCB : ConcBad π y
          · have hmem : π ∈ {π' | π'.length ≤ D ∧ (π'.map Prod.fst).Nodup ∧
                (∀ e ∈ π', e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π' y} :=
              ⟨hRG.1, hRG.2.1, hRG.2.2.1, hCB⟩
            rw [Set.indicator_of_mem hmem]
            exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans
              (le_trans le_add_self le_self_add)
          · have hlt_conc : |C.acceptProb (oracleOfFinVec m y) x - μOf π| < 1 / 100 := by
              by_contra hge; push Not at hge; exact hCB ⟨hRG.2.2.2, hge⟩
            have hRwf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
            have hexp := approxExpectProg_error_le hRwf (invTau := 100) (conf := conf)
              (budget := budget) (by norm_num)
              (hdec_exp hpos π hRG.1 hRG.2.1 (fun e he ↦ (hRG.2.2.1 e he).1))
            have hμ_eq : (𝔼 z : Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool,
                ((restrictCircuit C π).toParallelQuantumAlg x).acceptProb z) = μOf π :=
              expect_restrictCircuit_eq_restrictAlg hC hRG.2.1
            rw [hμ_eq] at hexp
            have hsub_val : (fun val : ℕ ↦ decide (approxExpDenom 100 conf ≤ 2 * val)) ⁻¹'
                {b | WrongBit y b} ⊆
                {val : ℕ | (1 : ℝ) / 100 ≤ |(val : ℝ) / approxExpDenom 100 conf - μOf π|} := by
              intro val hval
              simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hval ⊢
              by_contra hlt_est; push Not at hlt_est
              have hdenom_pos : (0 : ℝ) < (approxExpDenom 100 conf : ℝ) := by
                simp only [approxExpDenom_eq, approxExpSamples_eq, estGrid_eq]; positivity
              have htri : |(val : ℝ) / approxExpDenom 100 conf -
                  C.acceptProb (oracleOfFinVec m y) x| < 1 / 50 := by
                have h1 := abs_sub_le ((val : ℝ) / approxExpDenom 100 conf) (μOf π)
                  (C.acceptProb (oracleOfFinVec m y) x)
                rw [abs_sub_comm (μOf π)] at h1
                linarith
              rw [abs_sub_lt_iff] at htri
              rcases hval with ⟨hc, hfalse⟩ | ⟨hc, htrue⟩
              · have hlt_nat : 2 * val < approxExpDenom 100 conf := by
                  simpa [decide_eq_false_iff_not] using hfalse
                have hlt_real : (val : ℝ) / approxExpDenom 100 conf < 1 / 2 := by
                  rw [div_lt_iff₀ hdenom_pos]
                  have : (2 * val : ℝ) < (approxExpDenom 100 conf : ℝ) := by exact_mod_cast hlt_nat
                  linarith
                linarith
              · have hle_nat : approxExpDenom 100 conf ≤ 2 * val := by
                  simpa [decide_eq_true_iff] using htrue
                have hle_real : 1 / 2 ≤ (val : ℝ) / approxExpDenom 100 conf := by
                  rw [le_div_iff₀ hdenom_pos]
                  have : (approxExpDenom 100 conf : ℝ) ≤ (2 * val : ℝ) := by exact_mod_cast hle_nat
                  linarith
                linarith
            have hle_enn : ((ProbComp.eval (approxExpectProg dec ((restrictCircuit C π, x),
                  (100, conf, budget)))).map
                  fun val ↦ decide (approxExpDenom 100 conf ≤ 2 * val)).toOuterMeasure
                  {b | WrongBit y b} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ conf) := by
              rw [PMF.toOuterMeasure_map_apply,
                ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                  (by positivity)]
              exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_val).trans hexp
            exact hle_enn.trans le_add_self
        · rw [Set.indicator_of_mem hRG]
          exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans
            (le_trans le_self_add le_self_add)
      have henn_bound : ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
            (simCircuitProg dec p) ()).map Prod.fst).toOuterMeasure {b | WrongBit y b} ≤
          (regPMF y).toOuterMeasure {π | ¬ RegGood y π} +
          (regPMF y).toOuterMeasure {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
            (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π y} +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ conf) := by
        rw [hsim_eq]
        exact pmf_bind_outerMeasure_split (regPMF y) _ {b | WrongBit y b}
          {π | ¬ RegGood y π}
          {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
            (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π y}
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ conf)) hstep_le
      have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top (regPMF y) {π | ¬ RegGood y π}
      have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top (regPMF y)
        {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
          (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π y}
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩, ENNReal.ofReal_ne_top⟩)
        henn_bound
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hne1 hne2, ENNReal.toReal_ofReal (by positivity)] at htoR
      exact htoR
    have hreg_avg : (𝔼 y : Fin N → Bool,
        ((regPMF y).toOuterMeasure {π | ¬ RegGood y π}).toReal) ≤ (1 / 2 : ℝ) ^ conf := by
      have hcorr := algorithmicRegularityProg_correct hC hinv hdec_reg
      dsimp only at hcorr
      refine (Finset.expect_le_expect fun y _ ↦ ?_).trans hcorr
      refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun π hbad ↦ ?_
      change ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
        (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
        ∀ j : Fin N, (C.toParallelQuantumAlg x).restrictSlotWeight (restrictionOfList m π) j ≤
          (1 : ℝ) / invEta)
      intro ⟨hlen, hnd, hcons, hwt⟩
      exact hbad ⟨hlen, hnd, hcons,
        ParallelQuantumAlg.isRegular_of_restrictSlotWeight_le (C.toParallelQuantumAlg x)
          (restrictionOfList m π) hwt⟩
    have hconc_avg : (𝔼 y : Fin N → Bool,
        ((regPMF y).toOuterMeasure {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
          (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧
            ConcBad π y}).toReal) ≤ δ₂ := by
      refine expect_algReg_bad_le dec C x invEta conf budget ConcBad hδ₂
        fun π hlen hnd heach ↦ ?_
      by_cases hregπ : ((C.toParallelQuantumAlg x).restrictAlg
          (restrictionOfList m π)).IsRegular ((1 : ℝ) / invEta)
      · refine (unifProbPred_mono fun z hz ↦ ?_).trans (hconc hpos π hlen hnd heach hregπ)
        have hz_eq : C.acceptProb (oracleOfFinVec m (restrictInput (restrictionOfList m π) z)) x =
            ((C.toParallelQuantumAlg x).restrictAlg (restrictionOfList m π)).acceptProb z := by
          rw [ParallelQuantumAlg.restrictAlg_acceptProb, ← C.toParallelQuantumAlg_acceptProb hC,
            oracleFinVec_oracleOfFinVec]
        dsimp only [ConcBad, μOf] at hz
        rw [hz_eq] at hz
        exact hz.2
      · have hzero : unifProbPred (fun z : Fin N → Bool ↦
            ConcBad π (restrictInput (restrictionOfList m π) z)) = 0 := by
          rw [unifProbPred_eq_expect]
          have : ∀ z : Fin N → Bool, ¬ ConcBad π (restrictInput (restrictionOfList m π) z) :=
            fun z h ↦ hregπ h.1
          simp [this]
        rw [hzero]; exact hδ₂
    calc 𝔼 y : Fin N → Bool, errY y
        ≤ 𝔼 y : Fin N → Bool,
            (((regPMF y).toOuterMeasure {π | ¬ RegGood y π}).toReal +
             ((regPMF y).toOuterMeasure {π | π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧ ConcBad π y}).toReal +
             (1 / 2 : ℝ) ^ conf) :=
          Finset.expect_le_expect fun y _ ↦ herr_split y
      _ = (𝔼 y : Fin N → Bool, ((regPMF y).toOuterMeasure {π | ¬ RegGood y π}).toReal) +
          (𝔼 y : Fin N → Bool, ((regPMF y).toOuterMeasure {π | π.length ≤ D ∧
            (π.map Prod.fst).Nodup ∧ (∀ e ∈ π, e.1.length ≤ m ∧ e.2 = oracleOfFinVec m y e.1) ∧
            ConcBad π y}).toReal) + (1 / 2 : ℝ) ^ conf := by
          rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_const]
          exact Finset.univ_nonempty
      _ ≤ (1 / 2 : ℝ) ^ conf + δ₂ + (1 / 2 : ℝ) ^ conf := by linarith

end Papers.arxiv_2608_19158
