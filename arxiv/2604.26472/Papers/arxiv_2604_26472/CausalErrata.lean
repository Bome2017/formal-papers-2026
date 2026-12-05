module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Pasechnyuk-Vilensky,
   "Order-Sensitive Sequential Interventions on Ideal Lattices", arXiv:2604.26472,
   https://arxiv.org/abs/2604.26472. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26472.CausalWitnesses

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6 Erratum Counterexamples

Constructs compiling counterexamples on finite ideal lattices (`Fin 2` and the three-element
antichain `ThreeAct`) for the Section 6 (`\label{sec:causal}`) identification and
support-separation discrepancies in Dmitry Pasechnyuk-Vilensky, *Order-Sensitive Sequential
Interventions on Ideal Lattices* (`arXiv:2604.26472`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_gFormula_without_outcome_sufficiency`: counterexample showing
  `\label{eq:gformula-supported-path}` fails without reduced-state outcome sufficiency
  (`IsMarkovReducedState.condExp_R_obs_eq`).
- `ThreeAct`, `instFintypeThreeAct`, `instPartialOrderThreeAct`, `instMeasurableSpaceThreeAct`,
  `instDiscreteMeasurableSpaceThreeAct`, `threeActLinearExt`: three-element discrete antichain
  `{u, v, w}` with reference linear extension `u < v < w`.
- `not_gFormula_of_pointwise_ignorability_only`: counterexample showing pointwise reduced-state
  ignorability (`HasReducedStateIgnorability`, `\label{eq:reduced-state-ignorability}`) alone
  does not suffice for `\label{thm:gformula-main}`.
- `not_identified_without_reachable_diamond_support`: counterexample showing unprefixed diamond
  support without reachable prefix-paired diamond support does not identify off-reference path
  values in `\label{thm:support-separation-main}` (3).

## Source correspondence

- `nipsreal.tex`: Section `\label{sec:causal}` and Appendix
  `\label{app:causal}` (`\label{eq:reduced-state-ignorability}`, `\label{thm:gformula-main}`,
  `\label{eq:gformula-supported-path}`, `\label{thm:support-separation-main}`).
-/

public section
namespace Papers.arxiv_2604_26472
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Section 6 Statement-Discrepancy Counterexamples -/
section ErratumCounterexamples
private def ce1Act1 (ω : Fin 8) : Bool := decide (ω ∈ ({0, 4, 5, 6} : Finset (Fin 8)))
private def ce1X1 (ω : Fin 8) : Bool := decide (4 ≤ ω.1)
private def ce1Step1 (z : LowerSet (Fin 2) × Bool) : Option (Fin 2) → LowerSet (Fin 2) × Bool
  | some 1 => (⊤, false) | _ => z
private def ce1Z : ℕ → Fin 8 → LowerSet (Fin 2) × Bool
  | 0, _ => (⊥, false) | 1, ω => (LowerSet.Iic 0, ce1X1 ω)
  | _ + 2, ω => if ce1Act1 ω then (⊤, false) else (LowerSet.Iic 0, ce1X1 ω)
private def ce1A : ℕ → Fin 8 → Option (Fin 2)
  | 0, _ => some 0 | 1, ω => if ce1Act1 ω then some 1 else none | _ + 2, _ => none
private noncomputable def ce1Propensity : ℕ → Kernel (LowerSet (Fin 2) × Bool) (Option (Fin 2))
  | 0 => mkCountableKernel fun _ ↦ Measure.dirac (some 0)
  | 1 => mkCountableKernel fun z ↦ if z.2 then twoPointMeasure (3 / 4) (1 / 4) (some 1) none
      else twoPointMeasure (1 / 4) (3 / 4) (some 1) none
  | _ + 2 => mkCountableKernel fun _ ↦ Measure.dirac none
private instance isMarkov_ce1Propensity : ∀ b : ℕ, IsMarkovKernel (ce1Propensity b)
  | 0 => isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
  | 1 => by
      have h34 : (3 : ℝ≥0∞) / 4 + 1 / 4 = 1 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      refine isMarkovKernel_mkCountableKernel fun z ↦ ?_; split_ifs
      · exact isProbabilityMeasure_twoPointMeasure h34 _ _
      · exact isProbabilityMeasure_twoPointMeasure (add_comm (3 / 4 : ℝ≥0∞) (1 / 4) ▸ h34) _ _
  | _ + 2 => isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
private noncomputable def ce1TransKernel :
    ℕ → Kernel ((LowerSet (Fin 2) × Bool) × Fin 2) (LowerSet (Fin 2) × Bool)
  | 0 => mkCountableKernel fun _ ↦
      twoPointMeasure (1 / 2) (1 / 2) (LowerSet.Iic 0, false) (LowerSet.Iic 0, true)
  | 1 => mkCountableKernel fun p ↦ Measure.dirac (ce1Step1 p.1 (some p.2))
  | _ + 2 => mkCountableKernel fun p ↦ Measure.dirac p.1
private instance isMarkov_ce1TransKernel : ∀ b : ℕ, IsMarkovKernel (ce1TransKernel b)
  | 0 => isMarkovKernel_mkCountableKernel fun _ ↦
      isProbabilityMeasure_twoPointMeasure (ENNReal.add_halves 1) _ _
  | 1 | _ + 2 => isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
private noncomputable def ce1Model : LongitudinalCausalModel (Fin 2) Bool :=
  { Ω := Fin 8, P := finUnif 8, Z := ce1Z, measurable_Z := fun b ↦ measurable_of_countable (ce1Z b)
    A := ce1A, measurable_A := fun b ↦ measurable_of_countable (ce1A b)
    R_obs := fun _ ω ↦ if ce1X1 ω then 1 else 0, R_pot := fun _ ω ↦ if ce1X1 ω then 1 else 0
    measurable_R_obs := fun _ ↦ measurable_of_countable _, integrable_R_obs := fun _ ↦ .of_finite
    measurable_R_pot := fun _ ↦ measurable_of_countable _, integrable_R_pot := fun _ ↦ .of_finite
    propensity := ce1Propensity, isMarkov_propensity := inferInstance
    transKernel := ce1TransKernel, isMarkov_transKernel := inferInstance
    idleKernel := fun _ ↦ mkCountableKernel Measure.dirac
    isMarkov_idleKernel := fun _ ↦ isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
    propensity_disintegration
      | 0 => propensity_disintegration_of_det_on_range (fun k ↦ measurable_of_countable (ce1Z k))
          (fun k ↦ measurable_of_countable (ce1A k)) (ce1Propensity 0)
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      | 1 => by
          have : Countable (Traj (Fin 2) Bool 1) := countable_traj 1
          have : DiscreteMeasurableSpace (Traj (Fin 2) Bool 1) := discreteMeasurableSpace_traj 1
          refine map_prod_eq_compProd_comap_of_singleton (measurable_trajAux
              (fun k ↦ measurable_of_countable (ce1Z k))
              (fun k ↦ measurable_of_countable (ce1A k)) 1)
            (measurable_of_countable (ce1A 1)) measurable_trajLast (ce1Propensity 1) fun ω₀ oa ↦ ?_
          have htr : ∀ ω : Fin 8, trajAux ce1Z ce1A 1 ω = trajAux ce1Z ce1A 1 ω₀ ↔
              ce1X1 ω = ce1X1 ω₀ := fun ω ↦ by
            change ((ce1Z 0 ω, ce1A 0 ω), ce1Z 1 ω) = ((ce1Z 0 ω₀, ce1A 0 ω₀), ce1Z 1 ω₀) ↔ _
            simp [ce1Z, ce1A]
          rw [trajLast_trajAux, finUnif_apply, finUnif_apply,
            show (Finset.univ.filter fun ω : Fin 8 ↦
                ω ∈ {ω | trajAux ce1Z ce1A 1 ω = trajAux ce1Z ce1A 1 ω₀ ∧ ce1A 1 ω = oa}) =
              Finset.univ.filter fun ω : Fin 8 ↦ ce1X1 ω = ce1X1 ω₀ ∧ ce1A 1 ω = oa by
              ext ω; simp [htr ω],
            show (Finset.univ.filter fun ω : Fin 8 ↦
                ω ∈ {ω | trajAux ce1Z ce1A 1 ω = trajAux ce1Z ce1A 1 ω₀}) =
              Finset.univ.filter fun ω : Fin 8 ↦ ce1X1 ω = ce1X1 ω₀ by ext ω; simp [htr ω]]
          dsimp only [ce1Propensity, ce1Z]
          rw [mkCountableKernel_apply]
          generalize ce1X1 ω₀ = x₀
          have hc_b : ∀ b : Bool, (Finset.univ.filter fun ω : Fin 8 ↦ ce1X1 ω = b).card = 4 :=
            fun b ↦ by revert b; decide
          have hc_p : ∀ (b : Bool) (o : Option (Fin 2)),
              (Finset.univ.filter fun ω : Fin 8 ↦ ce1X1 ω = b ∧ ce1A 1 ω = o).card =
                if b then (if o = some 1 then 3 else if o = none then 1 else 0)
                else (if o = some 1 then 1 else if o = none then 3 else 0) := fun b o ↦ by
            cases b <;> rcases o with _ | i <;> try decide
            all_goals fin_cases i <;> decide
          have hmul4 : ∀ x : ℝ≥0∞, (8 : ℝ≥0∞)⁻¹ * 4 * (x / 4) = (8 : ℝ≥0∞)⁻¹ * x := fun x ↦ by
            rw [div_eq_mul_inv, mul_comm x, ← mul_assoc, mul_assoc (8 : ℝ≥0∞)⁻¹,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          have hinv4 : (8 : ℝ≥0∞)⁻¹ * 4 * 4⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          rw [hc_b x₀, hc_p x₀ oa]; cases x₀ <;> rcases oa with _ | i
          · simp [twoPointMeasure_singleton, hmul4 3]
          · fin_cases i <;> simp [twoPointMeasure_singleton, hinv4]
          · simp [twoPointMeasure_singleton, hinv4]
          · fin_cases i <;> simp [twoPointMeasure_singleton, hmul4 3]
      | b + 2 => propensity_disintegration_of_det_on_range
          (fun k ↦ measurable_of_countable (ce1Z k))
          (fun k ↦ measurable_of_countable (ce1A k)) (ce1Propensity (b + 2))
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    trans_disintegration
      | 0 => by
          classical
          have : Countable (Traj (Fin 2) Bool 0) := countable_traj 0
          have : DiscreteMeasurableSpace (Traj (Fin 2) Bool 0) := discreteMeasurableSpace_traj 0
          have : IsMarkovKernel
              (mkCountableKernel (Measure.dirac (α := LowerSet (Fin 2) × Bool))) :=
            isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
          refine map_prod_eq_compProd_comap_of_singleton ((measurable_trajAux
              (fun k ↦ measurable_of_countable (ce1Z k))
              (fun k ↦ measurable_of_countable (ce1A k))
              0).prodMk (measurable_of_countable (ce1A 0))) (measurable_of_countable (ce1Z 1))
            (measurable_trajLast.prodMap measurable_id) _ fun ω₀ z' ↦ ?_
          simp only [Prod.map_apply, id_eq, trajLast_trajAux]
          rw [show stepKernel (ce1TransKernel 0) (mkCountableKernel Measure.dirac)
              (ce1Z 0 ω₀, ce1A 0 ω₀) = twoPointMeasure (1 / 2) (1 / 2) (LowerSet.Iic 0, false)
                (LowerSet.Iic 0, true) from rfl,
            show {ω : Fin 8 | (trajAux ce1Z ce1A 0 ω, ce1A 0 ω) =
              (trajAux ce1Z ce1A 0 ω₀, ce1A 0 ω₀)} = Set.univ by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rfl,
            measure_univ, one_mul, twoPointMeasure_singleton]
          by_cases hI : z'.1 = LowerSet.Iic 0
          · rcases z' with ⟨I, b⟩; dsimp only at hI; subst hI
            rw [show {ω : Fin 8 | (trajAux ce1Z ce1A 0 ω, ce1A 0 ω) =
                  (trajAux ce1Z ce1A 0 ω₀, ce1A 0 ω₀) ∧ ce1Z 1 ω = (LowerSet.Iic 0, b)} =
                {ω : Fin 8 | ce1X1 ω = b} by
                ext ω; change ((ce1Z 0 ω, ce1A 0 ω) = (ce1Z 0 ω₀, ce1A 0 ω₀) ∧
                  ce1Z 1 ω = (LowerSet.Iic 0, b)) ↔ ce1X1 ω = b; simp [ce1Z, ce1A],
              finUnif_apply, show (Finset.univ.filter fun ω : Fin 8 ↦
                ω ∈ {ω : Fin 8 | ce1X1 ω = b}).card = 4 by
                change (Finset.univ.filter fun ω : Fin 8 ↦ ce1X1 ω = b).card = 4
                cases b <;> decide,
              show ((8 : ℕ) : ℝ≥0∞)⁻¹ * ((4 : ℕ) : ℝ≥0∞) = 2⁻¹ by
                rw [show ((8 : ℕ) : ℝ≥0∞) = 2 * 4 by norm_num,
                  ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc]
                norm_num [ENNReal.inv_mul_cancel]]
            cases b <;> simp
          · rw [show {ω : Fin 8 | (trajAux ce1Z ce1A 0 ω, ce1A 0 ω) =
                (trajAux ce1Z ce1A 0 ω₀, ce1A 0 ω₀) ∧ ce1Z 1 ω = z'} = ∅ by
                ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                rintro _ rfl; exact hI rfl,
              measure_empty, ite_eq_right (fun h ↦ hI (congrArg Prod.fst h)),
              ite_eq_right (fun h ↦ hI (congrArg Prod.fst h)), add_zero]
      | 1 => trans_disintegration_of_det (fun k ↦ measurable_of_countable (ce1Z k))
          (fun k ↦ measurable_of_countable (ce1A k)) ce1Step1 fun ω ↦ by
            cases h : ce1Act1 ω <;> simp [ce1Z, ce1A, ce1Step1, h]
      | b + 2 => trans_disintegration_of_det (fun k ↦ measurable_of_countable (ce1Z k))
          (fun k ↦ measurable_of_countable (ce1A k)) (fun z _ ↦ z) fun _ ↦ rfl }
private def ce1Path : AdmissiblePath (⊥ : LowerSet (Fin 2)) ⊤ :=
  ⟨[0, 1], by
    rw [isAdmissibleFrom_cons, stepIdeal_def, bot_sup_eq, isAdmissibleFrom_cons,
      mem_admissibleAdditions_iff, mem_admissibleAdditions_iff]
    refine ⟨⟨LowerSet.notMem_bot, fun u hu ↦ by fin_cases u <;> revert hu <;> decide⟩,
      ⟨⟨by change ¬ (1 : Fin 2) ≤ 0; decide, fun u hu ↦ ?_⟩, trivial⟩⟩
    change u ≤ 0; fin_cases u <;> revert hu <;> decide, by
    rw [walkIdeal_cons, stepIdeal_def, bot_sup_eq, walkIdeal_cons, walkIdeal_nil, stepIdeal_def]
    ext x; change (x ≤ 0 ∨ x ≤ 1) ↔ True; fin_cases x <;> decide⟩

/-- Without reduced-state outcome sufficiency (`IsMarkovReducedState.condExp_R_obs_eq`), the
endpoint-only $g$-formula (`\label{eq:gformula-supported-path}`) can fail even when **C1**
(`IsConsistent`), **C2** (`HasReducedStateIgnorability`), joint trajectory ignorability
(`condIndep_traj`), and **C3** (`IsSupportedPath`) all hold at a mass-1 initial state. -/
theorem not_gFormula_without_outcome_sufficiency :
    ∃ (M : LongitudinalCausalModel.{0, 0, 0} (Fin 2) Bool)
      (γ : AdmissiblePath (⊥ : LowerSet (Fin 2)) ⊤),
      (M.P.map (M.Z 0)) {(⊥, false)} = 1 ∧ IsConsistent M ∧ HasReducedStateIgnorability M ∧
      (∀ (b : ℕ) {I J : LowerSet (Fin 2)} (δ : AdmissiblePath I J),
        M.A b ⟂ᵢ[M.Z b, M.measurable_Z b; M.P] fun ω ↦ (M.traj b ω, M.R_pot δ ω)) ∧
      IsSupportedPath M (⊥, false) γ ∧ M.QValue γ (⊥, false) = 1 / 2 ∧
      gFormulaValue M γ (⊥, false) = 3 / 4 ∧
      M.QValue γ (⊥, false) ≠ gFormulaValue M γ (⊥, false) := by
  let z₀ : LowerSet (Fin 2) × Bool := (⊥, false)
  have hz₀_pre : ce1Z 0 ⁻¹' {z₀} = Set.univ := by ext ω; simp [ce1Z, z₀]
  have hz₀_mass : (ce1Model.P.map (ce1Model.Z 0)) {z₀} = 1 := by
    rw [Measure.map_apply (ce1Model.measurable_Z 0) (measurableSet_singleton z₀)]
    change finUnif 8 (ce1Z 0 ⁻¹' {z₀}) = 1; rw [hz₀_pre, measure_univ]
  have htraj_indep : ∀ (b : ℕ) {I J : LowerSet (Fin 2)} (δ : AdmissiblePath I J),
      ce1Model.A b ⟂ᵢ[ce1Model.Z b, ce1Model.measurable_Z b; ce1Model.P]
        fun ω ↦ (ce1Model.traj b ω, ce1Model.R_pot δ ω) := fun b _ _ δ ↦ match b with
    | 0 => condIndepFun_const_left (some 0) _
    | 1 => by
        let ψ : LowerSet (Fin 2) × Bool → Traj (Fin 2) Bool 1 × ℝ :=
          fun z ↦ (((z₀, some 0), z), if z.2 then 1 else 0)
        rw [show (fun ω ↦ (ce1Model.traj 1 ω, ce1Model.R_pot δ ω)) = ψ ∘ ce1Model.Z 1
          by ext ω <;> rfl]
        exact condIndepFun_of_measurable_right (ce1Model.measurable_A 1)
          ((measurable_of_countable ψ).comp (comap_measurable (ce1Model.Z 1)))
    | _ + 2 => condIndepFun_const_left none _
  have hsupp : IsSupportedPath ce1Model z₀ ce1Path := by
    rw [isSupportedPath_iff]; refine ⟨rfl, fun b hb ↦ ae_of_all _ fun z ↦ ?_⟩
    rw [show ce1Path.length = 2 from rfl] at hb; interval_cases b
    · change 0 < (ce1Propensity 0 z {some 0}).toReal; simp [ce1Propensity]
    · change 0 < (ce1Propensity 1 z {some 1}).toReal; dsimp only [ce1Propensity]
      rw [mkCountableKernel_apply]; cases z.2 <;> simp [twoPointMeasure_singleton]
  have hQ : ce1Model.QValue ce1Path z₀ = 1 / 2 := by
    rw [ce1Model.QValue_eq_setAverage_of_pos ce1Path (by rw [hz₀_mass]; exact one_ne_zero)]
    change ⨍ ω in ce1Z 0 ⁻¹' {z₀}, (if ce1X1 ω then (1 : ℝ) else 0) ∂(finUnif 8) = 1 / 2
    rw [hz₀_pre, setAverage_finUnif,
      show (∑ ω ∈ Finset.univ.filter (· ∈ (Set.univ : Set (Fin 8))),
          (if ce1X1 ω then (1 : ℝ) else 0)) = 4 by
        simp only [Set.mem_univ, Finset.filter_true]
        exact_mod_cast (by decide : (∑ ω : Fin 8, if ce1X1 ω then (1 : ℕ) else 0) = 4),
      show (Finset.univ.filter (· ∈ (Set.univ : Set (Fin 8)))).card = 8 by simp]; norm_num
  have hlaw2 : pathInducedStateLaw ce1Model.transKernel ce1Path z₀ ce1Path.length =
      Measure.dirac (⊤, false) := by
    rw [show ce1Path.length = 2 from rfl,
      pathInducedStateLaw_succ_of_lt ce1Model.transKernel ce1Path z₀ (by decide)]
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp_rw [show ∀ z, sliceActionKernel (ce1Model.transKernel 1)
      (ce1Path.actions[1]'(by decide)) z s = Measure.dirac ((⊤ : LowerSet (Fin 2)), false) s
      from fun _ ↦ by rw [sliceActionKernel_apply]; rfl]
    rw [lintegral_const, measure_univ, mul_one]
  have hgF : gFormulaValue ce1Model ce1Path z₀ = 3 / 4 := by
    rw [gFormulaValue_def, hlaw2, integral_dirac]
    let y := (((⊤ : LowerSet (Fin 2)), false),
      (fun k : Fin ce1Path.length ↦ some (ce1Path.actions[k.1]'(ce1Path.length_def ▸ k.2))), z₀)
    have hpre : obsEndKey ce1Model ce1Path.length ⁻¹' {y} = {ω : Fin 8 | ce1Act1 ω = true} := by
      ext ω
      change (ce1Z ce1Path.length ω, (fun k : Fin ce1Path.length ↦ ce1A k.1 ω), ce1Z 0 ω) =
        y ↔ ce1Act1 ω = true
      refine ⟨fun h ↦ ?_,
        fun h ↦ Prod.ext (by change (if ce1Act1 ω then _ else _) = _; rw [h]; rfl)
        (Prod.ext (funext fun k ↦ ?_) rfl)⟩
      · have hA1 : ce1A 1 ω = some 1 := congrFun (congrArg (fun q ↦ q.2.1) h) ⟨1, by decide⟩
        dsimp only [ce1A] at hA1; by_cases hc : ce1Act1 ω = true <;> simp_all
      · fin_cases k <;>
          [rfl; (change (if ce1Act1 ω then some 1 else none) = some 1; rw [h]; rfl)]
    have hfilt : (Finset.univ.filter fun ω : Fin 8 ↦ ω ∈ {ω : Fin 8 | ce1Act1 ω = true}) =
        ({0, 4, 5, 6} : Finset (Fin 8)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Fin.isValue,
        Finset.mem_insert, Finset.mem_singleton]
      revert ω; decide
    have hpos : ce1Model.P (obsEndKey ce1Model ce1Path.length ⁻¹' {y}) ≠ 0 := by
      rw [hpre]; change finUnif 8 {ω : Fin 8 | ce1Act1 ω = true} ≠ 0
      rw [finUnif_apply, hfilt]; norm_num
    change obsOutcomeReg ce1Model ce1Path.length y = 3 / 4
    rw [obsOutcomeReg_eq_setAverage_of_pos ce1Model ce1Path.length hpos, hpre]
    change ⨍ ω in {ω : Fin 8 | ce1Act1 ω = true}, (if ce1X1 ω then (1 : ℝ) else 0) ∂(finUnif 8) =
      3 / 4
    rw [setAverage_finUnif, hfilt,
      show (∑ ω ∈ ({0, 4, 5, 6} : Finset (Fin 8)), (if ce1X1 ω then (1 : ℝ) else 0)) = 3 from
        mod_cast (by decide :
          (∑ ω ∈ ({0, 4, 5, 6} : Finset (Fin 8)), if ce1X1 ω then (1 : ℕ) else 0) = 3),
      show ({0, 4, 5, 6} : Finset (Fin 8)).card = 4 by decide]; norm_num
  exact ⟨ce1Model, ce1Path, hz₀_mass, (isConsistent_iff ce1Model).mpr fun _ _ _ _ ↦ rfl,
    fun b _ _ δ ↦ (htraj_indep b δ).comp measurable_id measurable_snd,
    htraj_indep, hsupp, hQ, hgF, by rw [hQ, hgF]; norm_num⟩

/-- Three-element discrete antichain `{u, v, w}` used in Section 6 counterexamples. -/
inductive ThreeAct : Type | u | v | w deriving DecidableEq
/-- Finite enumeration `{u, v, w}` on `ThreeAct`. -/
instance instFintypeThreeAct : Fintype ThreeAct := ⟨{.u, .v, .w}, fun x ↦ by cases x <;> simp⟩
/-- Discrete antichain partial order (`a ≤ b ↔ a = b`) on `ThreeAct`. -/
instance instPartialOrderThreeAct : PartialOrder ThreeAct where
  le a b := a = b; le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2; le_antisymm _ _ h _ := h
/-- Discrete measurable space `⊤` on `ThreeAct`. -/
instance instMeasurableSpaceThreeAct : MeasurableSpace ThreeAct := ⊤
/-- All subsets of `ThreeAct` are measurable. -/
instance instDiscreteMeasurableSpaceThreeAct : DiscreteMeasurableSpace ThreeAct :=
  ⟨fun _ ↦ trivial⟩
/-- Reference linear extension `u < v < w` on the three-element antichain `ThreeAct`. -/
def threeActLinearExt : LinearExt ThreeAct where
  toEquiv := { toFun := fun | ⟨0, _⟩ => .u | ⟨1, _⟩ => .v | ⟨_ + 2, _⟩ => .w
               invFun := fun | .u => ⟨0, by decide⟩ | .v => ⟨1, by decide⟩ | .w => ⟨2, by decide⟩
               left_inv := fun ⟨i, hi⟩ ↦ by have hi3 : i < 3 := hi; interval_cases i <;> rfl
               right_inv := fun x ↦ by cases x <;> rfl }
  mono_symm _ _ h := by subst h; exact le_rfl
private lemma insertAdmissible_eq_sup {S : Type*} [PartialOrder S] (I : LowerSet S) (a : S)
    (ha : a ∈ admissibleAdditions I) : insertAdmissible I a ha = I ⊔ LowerSet.Iic a :=
  (stepIdeal_eq_insertAdmissible I a ha).symm.trans (stepIdeal_def I a)
private lemma mem_admissibleAdditions_threeAct (I : LowerSet ThreeAct) (a : ThreeAct) :
    a ∈ admissibleAdditions I ↔ a ∉ I :=
  (mem_admissibleAdditions_iff I a).trans
    ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun _ hx ↦ absurd hx.le (ne_of_lt hx)⟩⟩
private def taI_u : LowerSet ThreeAct := LowerSet.Iic .u
private def taI_uv : LowerSet ThreeAct := taI_u ⊔ LowerSet.Iic .v
private def taI_uw : LowerSet ThreeAct := taI_u ⊔ LowerSet.Iic .w
private lemma mem_taI_u (x : ThreeAct) : x ∈ taI_u ↔ x = .u := Iff.rfl
private lemma mem_taI_uv (x : ThreeAct) : x ∈ taI_uv ↔ x = .u ∨ x = .v := Iff.rfl
private lemma mem_taI_uw (x : ThreeAct) : x ∈ taI_uw ↔ x = .u ∨ x = .w := Iff.rfl
private def taDiamond : Diamond threeActLinearExt :=
  ⟨taI_u, .v, .w, (mem_admissibleAdditions_threeAct _ _).mpr (by rw [mem_taI_u]; decide),
    (mem_admissibleAdditions_threeAct _ _).mpr (by rw [mem_taI_u]; decide), by decide⟩
private lemma taDiamond_top_eq : taDiamond.top = (⊤ : LowerSet ThreeAct) := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; change x ∈ taDiamond.top
  rw [Diamond.mem_top_iff]; change x = .w ∨ x = .v ∨ x = .u; cases x <;> simp
private def taPrefix : AdmissiblePath (⊥ : LowerSet ThreeAct) taDiamond.base :=
  let hu := (mem_admissibleAdditions_threeAct ⊥ .u).mpr LowerSet.notMem_bot
  AdmissiblePath.cons .u hu ⟨[], trivial, by rw [insertAdmissible_eq_sup, bot_sup_eq]; rfl⟩
private def taPath₁ : AdmissiblePath (⊥ : LowerSet ThreeAct) ⊤ :=
  (taPrefix.append taDiamond.lowerPath).append ⟨[], trivial, taDiamond_top_eq⟩
private def taPath₂ : AdmissiblePath (⊥ : LowerSet ThreeAct) ⊤ :=
  (taPrefix.append taDiamond.upperPath).append ⟨[], trivial, taDiamond_top_eq⟩
private lemma taPath₁_actions : taPath₁.actions = [.u, .v, .w] := rfl
private lemma taPath₂_actions : taPath₂.actions = [.u, .w, .v] := rfl
private lemma threeAct_referencePath_bot_top :
    referencePath threeActLinearExt (⊥ : LowerSet ThreeAct) ⊤ bot_le = taPath₁ := by
  ext1; rw [taPath₁_actions, referencePath_actions]
  exact ((List.perm_ext_iff_of_nodup (referenceActions_nodup threeActLinearExt ⊥ ⊤)
    (by decide)).mpr fun x ↦ (mem_referenceActions_iff _ _ _ _).trans
      ⟨fun _ ↦ by cases x <;> simp, fun _ ↦ ⟨trivial, LowerSet.notMem_bot⟩⟩).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ antisymm h₁ h₂) (referenceActions_pairwise_le _ _ _) (by decide)

private def ce2T (ω : Fin 4) : Bool := decide (2 ≤ ω.1)
private def ce2Y (ω : Fin 4) : Bool := decide (ω.1 % 2 = 1)
private def ce2A : ℕ → Fin 4 → Option ThreeAct
  | 0, ω => if ce2T ω then some .u else some .v | 1, ω => if ce2T ω then some .v else some .u
  | 2, ω => if ce2T ω == ce2Y ω then some .w else none | _ + 3, _ => none
private noncomputable def ce2Z : ℕ → Fin 4 → LowerSet ThreeAct × Unit
  | 0, _ => (⊥, ()) | b + 1, ω => detIdealStep (ce2Z b ω) (ce2A b ω)
private lemma ce2Z1_fst_eq_taI_u_iff (ω : Fin 4) : (ce2Z 1 ω).1 = taI_u ↔ ce2T ω = true := by
  have hu := (mem_admissibleAdditions_threeAct ⊥ .u).mpr LowerSet.notMem_bot
  have hv := (mem_admissibleAdditions_threeAct ⊥ .v).mpr LowerSet.notMem_bot
  dsimp only [ce2Z, ce2A]; cases hT : ce2T ω
  · rw [show (if false = true then some ThreeAct.u else some .v) = some .v from rfl,
      detIdealStep_some_of_mem ((⊥ : LowerSet ThreeAct), ()) hv,
      insertAdmissible_eq_sup, bot_sup_eq]
    exact iff_of_false (fun heq ↦ absurd (heq ▸ (le_rfl : ThreeAct.v ≤ .v) : ThreeAct.v ∈ taI_u)
      (by rw [mem_taI_u]; decide)) (by decide)
  · rw [show (if true = true then some ThreeAct.u else some .v) = some .u from rfl,
      detIdealStep_some_of_mem ((⊥ : LowerSet ThreeAct), ()) hu,
      insertAdmissible_eq_sup, bot_sup_eq]
    exact iff_of_true rfl rfl
private lemma ce2Z2_eq (ω : Fin 4) : ce2Z 2 ω = (taI_uv, ()) := by
  refine Prod.ext ?_ rfl
  have hu := (mem_admissibleAdditions_threeAct ⊥ .u).mpr LowerSet.notMem_bot
  have hv := (mem_admissibleAdditions_threeAct ⊥ .v).mpr LowerSet.notMem_bot
  cases hT : ce2T ω
  · have h1 : ce2Z 1 ω = (LowerSet.Iic .v, ()) := by
      change detIdealStep ((⊥ : LowerSet ThreeAct), ()) (ce2A 0 ω) = _
      rw [show ce2A 0 ω = some .v by simp [ce2A, hT], detIdealStep_some_of_mem _ hv,
        insertAdmissible_eq_sup, bot_sup_eq]
    have hu' := (mem_admissibleAdditions_threeAct (LowerSet.Iic .v) .u).mpr
      (by change ¬ ThreeAct.u = .v; decide)
    change (detIdealStep (ce2Z 1 ω) (ce2A 1 ω)).1 = taI_uv
    rw [h1, show ce2A 1 ω = some .u by simp [ce2A, hT], detIdealStep_some_of_mem _ hu',
      insertAdmissible_eq_sup, sup_comm]; rfl
  · have h1 : ce2Z 1 ω = (taI_u, ()) := by
      change detIdealStep ((⊥ : LowerSet ThreeAct), ()) (ce2A 0 ω) = _
      rw [show ce2A 0 ω = some .u by simp [ce2A, hT], detIdealStep_some_of_mem _ hu,
        insertAdmissible_eq_sup, bot_sup_eq]; rfl
    have hv_u := (mem_admissibleAdditions_threeAct taI_u .v).mpr (by rw [mem_taI_u]; decide)
    change (detIdealStep (ce2Z 1 ω) (ce2A 1 ω)).1 = taI_uv
    rw [h1, show ce2A 1 ω = some .v by simp [ce2A, hT],
      detIdealStep_some_of_mem (taI_u, ()) hv_u, insertAdmissible_eq_sup]
    rfl
private noncomputable def ce2Propensity : ℕ → Kernel (LowerSet ThreeAct × Unit) (Option ThreeAct)
  | 0 => mkCountableKernel fun _ ↦ twoPointMeasure (1 / 2) (1 / 2) (some .v) (some .u)
  | 1 => mkCountableKernel fun z ↦ by
      classical exact Measure.dirac (if z.1 = taI_u then some .v else some .u)
  | 2 => mkCountableKernel fun _ ↦ twoPointMeasure (1 / 2) (1 / 2) none (some .w)
  | _ + 3 => mkCountableKernel fun _ ↦ Measure.dirac none
private instance isMarkov_ce2Propensity : ∀ b : ℕ, IsMarkovKernel (ce2Propensity b)
  | 0 | 2 => isMarkovKernel_mkCountableKernel fun _ ↦
      isProbabilityMeasure_twoPointMeasure (ENNReal.add_halves 1) _ _
  | 1 => by classical exact isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
  | _ + 3 => isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
private noncomputable def ce2Model : LongitudinalCausalModel ThreeAct Unit :=
  { Ω := Fin 4, P := finUnif 4, Z := ce2Z, measurable_Z := fun b ↦ measurable_of_countable (ce2Z b)
    A := ce2A, measurable_A := fun b ↦ measurable_of_countable (ce2A b)
    R_obs := fun _ ω ↦ if ce2Y ω then 1 else 0, R_pot := fun _ ω ↦ if ce2Y ω then 1 else 0
    measurable_R_obs := fun _ ↦ measurable_of_countable _, integrable_R_obs := fun _ ↦ .of_finite
    measurable_R_pot := fun _ ↦ measurable_of_countable _, integrable_R_pot := fun _ ↦ .of_finite
    propensity := ce2Propensity, isMarkov_propensity := inferInstance
    transKernel := fun _ ↦
      mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2))
    isMarkov_transKernel := fun _ ↦ isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
    idleKernel := fun _ ↦ mkCountableKernel fun z ↦ Measure.dirac (detIdealStep z none)
    isMarkov_idleKernel := fun _ ↦ isMarkovKernel_mkCountableKernel fun _ ↦ inferInstance
    propensity_disintegration
      | 0 =>
          let σ₀ : Fin 4 ≃ Fin 4 :=
            ⟨fun ω ↦ ⟨(ω.1 + 2) % 4, by omega⟩, fun ω ↦ ⟨(ω.1 + 2) % 4, by omega⟩,
             fun ω ↦ Fin.ext (by dsimp only; omega), fun ω ↦ Fin.ext (by dsimp only; omega)⟩
          propensity_disintegration_of_flip (fun k ↦ measurable_of_countable (ce2Z k))
            (fun k ↦ measurable_of_countable (ce2A k))
            (fun _ c ↦ if c then some .u else some .v) ce2T σ₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
            (fun ω ↦ by fin_cases ω <;> decide)
      | 1 => by
          classical
          refine propensity_disintegration_of_det_on_range
            (fun k ↦ measurable_of_countable (ce2Z k))
            (fun k ↦ measurable_of_countable (ce2A k)) (ce2Propensity 1) (fun ω ↦ ?_)
            (fun ω₁ ω₂ hZeq ↦ ?_)
          · dsimp only [ce2Propensity, ce2A]; rw [mkCountableKernel_apply]
            by_cases h : (ce2Z 1 ω).1 = taI_u
            · rw [ite_eq_left h, (ce2Z1_fst_eq_taI_u_iff ω).mp h]; rfl
            · rw [ite_eq_right h,
                Bool.eq_false_iff.mpr (mt (ce2Z1_fst_eq_taI_u_iff ω).mpr h)]; rfl
          · have hT : ce2T ω₁ = ce2T ω₂ :=
              Bool.eq_iff_iff.mpr ((ce2Z1_fst_eq_taI_u_iff ω₁).symm.trans
                (by rw [congrArg Prod.fst hZeq]; exact ce2Z1_fst_eq_taI_u_iff ω₂))
            dsimp only [ce2A]; rw [hT]
      | 2 => by
          let σ₂ : Fin 4 ≃ Fin 4 :=
            ⟨fun ω ↦ ⟨2 * (ω.1 / 2) + (1 - ω.1 % 2), by omega⟩,
             fun ω ↦ ⟨2 * (ω.1 / 2) + (1 - ω.1 % 2), by omega⟩,
             fun ω ↦ Fin.ext (by dsimp only; omega), fun ω ↦ Fin.ext (by dsimp only; omega)⟩
          refine propensity_disintegration_of_flip (fun k ↦ measurable_of_countable (ce2Z k))
            (fun k ↦ measurable_of_countable (ce2A k)) (fun _ c ↦ if c then some .w else none)
            (fun ω ↦ ce2T ω == ce2Y ω) σ₂ (fun _ ↦ rfl) (fun ω ↦ ?_)
            (fun ω ↦ by fin_cases ω <;> decide)
          have hT : ce2T (σ₂ ω) = ce2T ω := by fin_cases ω <;> decide
          have hA0 : ce2A 0 (σ₂ ω) = ce2A 0 ω := by dsimp only [ce2A]; rw [hT]
          have hA1 : ce2A 1 (σ₂ ω) = ce2A 1 ω := by dsimp only [ce2A]; rw [hT]
          have hZ1 : ce2Z 1 (σ₂ ω) = ce2Z 1 ω := by dsimp only [ce2Z]; rw [hA0]
          change (((((⊥, ()), ce2A 0 (σ₂ ω)), ce2Z 1 (σ₂ ω)), ce2A 1 (σ₂ ω)), ce2Z 2 (σ₂ ω)) =
            (((((⊥, ()), ce2A 0 ω), ce2Z 1 ω), ce2A 1 ω), ce2Z 2 ω)
          rw [hA0, hZ1, hA1, ce2Z2_eq, ce2Z2_eq]
      | b + 3 => propensity_disintegration_of_det_on_range
          (fun k ↦ measurable_of_countable (ce2Z k))
          (fun k ↦ measurable_of_countable (ce2A k)) (ce2Propensity (b + 3))
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    trans_disintegration := fun _ ↦ trans_disintegration_of_det
      (fun k ↦ measurable_of_countable (ce2Z k)) (fun k ↦ measurable_of_countable (ce2A k))
      detIdealStep (fun _ ↦ rfl) }

/-- Pointwise reduced-state ignorability (`HasReducedStateIgnorability`,
`\label{eq:reduced-state-ignorability}`) alone, without joint trajectory ignorability
(`IsMarkovReducedState.condIndep_traj`), does not suffice for the supported-path $g$-formula
(`\label{thm:gformula-main}`), even when **C1**, **C3**, and reduced-state outcome sufficiency
(`condExp_R_obs_eq`) all hold. -/
theorem not_gFormula_of_pointwise_ignorability_only :
    ∃ (M : LongitudinalCausalModel.{0, 0, 0} ThreeAct Unit)
      (γ : AdmissiblePath (⊥ : LowerSet ThreeAct) ⊤),
      (M.P.map (M.Z 0)) {(⊥, ())} = 1 ∧ IsConsistent M ∧ HasReducedStateIgnorability M ∧
      IsSupportedPath M (⊥, ()) γ ∧
      (∀ L : ℕ, M.P[M.R_obs L | MeasurableSpace.comap
          (fun ω ↦ (M.Z L ω, fun k : Fin L ↦ M.A k.1 ω, M.Z 0 ω)) inferInstance] =ᵐ[M.P]
        M.P[M.R_obs L | MeasurableSpace.comap
          (fun ω ↦ (M.traj L ω, fun k : Fin L ↦ M.A k.1 ω)) inferInstance]) ∧
      M.QValue γ (⊥, ()) = 1 / 2 ∧ gFormulaValue M γ (⊥, ()) = 1 ∧
      M.QValue γ (⊥, ()) ≠ gFormulaValue M γ (⊥, ()) := by
  classical
  let z₀ : LowerSet ThreeAct × Unit := (⊥, ())
  have hz₀_pre : ce2Z 0 ⁻¹' {z₀} = Set.univ := by ext ω; simp [ce2Z, z₀]
  have hz₀_mass : (ce2Model.P.map (ce2Model.Z 0)) {z₀} = 1 := by
    rw [Measure.map_apply (ce2Model.measurable_Z 0) (measurableSet_singleton z₀)]
    change finUnif 4 (ce2Z 0 ⁻¹' {z₀}) = 1; rw [hz₀_pre, measure_univ]
  have hC2 : HasReducedStateIgnorability ce2Model := fun b _ _ _ ↦ by
    have hY : ce2Model.A b ⟂ᵢ[ce2Model.Z b, ce2Model.measurable_Z b; ce2Model.P] ce2Y :=
      match b with
      | 0 => finUnif_condIndepFun_of_const (ce2Model.measurable_Z 0) (fun _ ↦ rfl)
          (ce2A 0) ce2Y (by decide)
      | 1 => by
          let φ : LowerSet ThreeAct × Unit → Option ThreeAct :=
            fun z ↦ if z.1 = taI_u then some .v else some .u
          have hA1_eq : ce2A 1 = φ ∘ ce2Z 1 := funext fun ω ↦ by
            dsimp only [ce2A, φ, Function.comp_apply]; by_cases h : (ce2Z 1 ω).1 = taI_u
            · rw [ite_eq_left h, (ce2Z1_fst_eq_taI_u_iff ω).mp h]; rfl
            · rw [ite_eq_right h,
                Bool.eq_false_iff.mpr (mt (ce2Z1_fst_eq_taI_u_iff ω).mpr h)]; rfl
          rw [show ce2Model.A 1 = φ ∘ ce2Model.Z 1 from hA1_eq]
          exact condIndepFun_of_measurable_left
            ((measurable_of_countable φ).comp (comap_measurable (ce2Model.Z 1)))
            (measurable_of_countable ce2Y)
      | 2 => finUnif_condIndepFun_of_const (ce2Model.measurable_Z 2) ce2Z2_eq (ce2A 2) ce2Y
          (by decide)
      | _ + 3 => condIndepFun_const_left none _
    exact hY.comp measurable_id (measurable_of_countable fun y : Bool ↦ if y then (1 : ℝ) else 0)
  have hsupp : IsSupportedPath ce2Model z₀ taPath₁ := by
    refine isSupportedPath_of_detIdealStep ce2Model (fun _ ↦ rfl) taPath₁ z₀ rfl fun b hb _ ↦ ?_
    rw [show taPath₁.length = 3 from rfl] at hb; interval_cases b
    · change ce2Propensity 0 _ {some .u} ≠ 0; simp [ce2Propensity, twoPointMeasure_singleton]
    · have hw1 : walkIdeal (⊥ : LowerSet ThreeAct) (taPath₁.actions.take 1) = taI_u := by
        ext x; change (x ∈ (⊥ : LowerSet ThreeAct) ∨ x = .u) ↔ x = .u; simp
      change ce2Propensity 1 (walkIdeal ⊥ (taPath₁.actions.take 1), ()) {some .v} ≠ 0
      dsimp only [ce2Propensity]; rw [mkCountableKernel_apply, ite_eq_left hw1]; simp
    · change ce2Propensity 2 _ {some .w} ≠ 0; simp [ce2Propensity, twoPointMeasure_singleton]
  have hQ : ce2Model.QValue taPath₁ z₀ = 1 / 2 := by
    rw [ce2Model.QValue_eq_setAverage_of_pos taPath₁ (by rw [hz₀_mass]; exact one_ne_zero)]
    change ⨍ ω in ce2Z 0 ⁻¹' {z₀}, (if ce2Y ω then (1 : ℝ) else 0) ∂(finUnif 4) = 1 / 2
    rw [hz₀_pre, setAverage_finUnif,
      show (∑ ω ∈ Finset.univ.filter (· ∈ (Set.univ : Set (Fin 4))),
          (if ce2Y ω then (1 : ℝ) else 0)) = 2 by
        simp only [Set.mem_univ, Finset.filter_true]
        exact_mod_cast (by decide : (∑ ω : Fin 4, if ce2Y ω then (1 : ℕ) else 0) = 2),
      show (Finset.univ.filter (· ∈ (Set.univ : Set (Fin 4)))).card = 4 by simp]; norm_num
  have hgF : gFormulaValue ce2Model taPath₁ z₀ = 1 := by
    have hlaw3 : pathInducedStateLaw ce2Model.transKernel taPath₁ z₀ taPath₁.length =
        Measure.dirac (⊤, ()) := by
      rw [pathInducedStateLaw_detIdealStep
          ce2Model.transKernel (fun _ ↦ rfl) taPath₁ z₀ rfl le_rfl,
        taPath₁.length_def, List.take_length, taPath₁.end_eq]
    rw [gFormulaValue_def, hlaw3, integral_dirac]
    let y := (((⊤ : LowerSet ThreeAct), ()),
      (fun k : Fin taPath₁.length ↦ some (taPath₁.actions[k.1]'(taPath₁.length_def ▸ k.2))), z₀)
    have hpre : (obsEndKey ce2Model taPath₁.length ⁻¹' {y} : Set (Fin 4)) = {(3 : Fin 4)} := by
      ext (ω : Fin 4); change (ce2Z 3 ω, (fun k : Fin 3 ↦ ce2A k.1 ω), ce2Z 0 ω) = y ↔ ω = 3
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hact := congrArg (fun q ↦ q.2.1) h
        have h0 : ce2A 0 ω = some .u := congrFun hact ⟨0, by decide⟩
        have h2 : ce2A 2 ω = some .w := congrFun hact ⟨2, by decide⟩
        fin_cases ω <;> simp [ce2A, ce2T, ce2Y] at h0 h2 ⊢
      · subst h; refine Prod.ext (Prod.ext ?_ rfl)
          (Prod.ext (funext fun k ↦ by fin_cases k <;> rfl) rfl)
        have hw := (mem_admissibleAdditions_threeAct taI_uv .w).mpr (by rw [mem_taI_uv]; decide)
        change (detIdealStep (ce2Z 2 3) (ce2A 2 3)).1 = ⊤
        rw [ce2Z2_eq, show ce2A 2 3 = some .w from rfl, detIdealStep_some_of_mem (taI_uv, ()) hw]
        ext x; change x ∈ insertAdmissible taI_uv .w hw ↔ x ∈ (⊤ : LowerSet ThreeAct)
        rw [mem_insertAdmissible_iff, mem_taI_uv]; cases x <;> simp
    have hfilt :
        (Finset.univ.filter fun ω : Fin 4 ↦ ω ∈ ({(3 : Fin 4)} : Set (Fin 4))) = {3} := by
      ext ω; simp
    have hpos : ce2Model.P (obsEndKey ce2Model taPath₁.length ⁻¹' {y}) ≠ 0 := by
      change finUnif 4 (obsEndKey ce2Model taPath₁.length ⁻¹' {y}) ≠ 0
      rw [hpre, finUnif_apply, hfilt]; norm_num
    change obsOutcomeReg ce2Model taPath₁.length y = 1
    rw [obsOutcomeReg_eq_setAverage_of_pos ce2Model taPath₁.length hpos]
    change ⨍ ω in (obsEndKey ce2Model taPath₁.length ⁻¹' {y} : Set (Fin 4)),
      (if ce2Y ω then (1 : ℝ) else 0) ∂(finUnif 4) = 1
    rw [hpre, setAverage_finUnif, hfilt, Finset.sum_singleton, Finset.card_singleton]; simp [ce2Y]
  exact ⟨ce2Model, taPath₁, hz₀_mass, (isConsistent_iff ce2Model).mpr fun _ _ _ _ ↦ rfl,
    hC2, hsupp, condExp_R_obs_eq_of_det_step ce2Model (fun _ ↦ detIdealStep) (fun _ _ ↦ rfl),
    hQ, hgF, by rw [hQ, hgF]; norm_num⟩

private noncomputable def ce3Act0 (z : LowerSet ThreeAct × Unit) (c : Bool) : Option ThreeAct :=
  let _ : DecidableEq (LowerSet ThreeAct) := Classical.decEq _
  if z.1 = ⊥ then some .u else if z.1 = taI_u then (if c then some .w else some .v) else none
private noncomputable def ce3Act1 (z : LowerSet ThreeAct × Unit) (_ : Bool) : Option ThreeAct :=
  let _ : DecidableEq (LowerSet ThreeAct) := Classical.decEq _
  if z.1 = taI_u then some .v else if z.1 = taI_uv then some .w
  else if z.1 = taI_uw then some .v else none
private noncomputable def ce3DetAct : ℕ → LowerSet ThreeAct × Unit → Option ThreeAct
  | 0, z => let _ : DecidableEq (LowerSet ThreeAct) := Classical.decEq _
      if z.1 = taI_uv then some .w else none
  | _ + 1, _ => none
private noncomputable def ce3G : EdgeField ThreeAct := fun e ↦
  let _ : DecidableEq (LowerSet ThreeAct) := Classical.decEq _
  if e.base = taI_u ∧ e.act = .w then 1 else 0
private noncomputable def ce3GOf (z : LowerSet ThreeAct × Unit) : EdgeField ThreeAct :=
  let _ : DecidableEq (LowerSet ThreeAct) := Classical.decEq _
  if z.1 = ⊥ then ce3G else 0
private lemma taI_u_ne_bot : taI_u ≠ (⊥ : LowerSet ThreeAct) := fun h ↦
  LowerSet.notMem_bot (h ▸ (mem_taI_u .u).mpr rfl)
private lemma taI_uv_ne_taI_u : taI_uv ≠ taI_u := fun h ↦
  absurd (h ▸ (mem_taI_uv .v).mpr (Or.inr rfl) : ThreeAct.v ∈ taI_u)
    (by rw [mem_taI_u]; decide)
private lemma taI_uw_ne_taI_u : taI_uw ≠ taI_u := fun h ↦
  absurd (h ▸ (mem_taI_uw .w).mpr (Or.inr rfl) : ThreeAct.w ∈ taI_u)
    (by rw [mem_taI_u]; decide)
private lemma taI_uw_ne_taI_uv : taI_uw ≠ taI_uv := fun h ↦
  absurd (h ▸ (mem_taI_uw .w).mpr (Or.inr rfl) : ThreeAct.w ∈ taI_uv)
    (by rw [mem_taI_uv]; decide)
private lemma ce3_eval_above {I : LowerSet ThreeAct} (hv : ThreeAct.v ∈ I) :
    ∀ oas : List (Option ThreeAct), evalOptActions ce3G I oas = 0
  | [] => evalOptActions_nil ce3G I
  | none :: rest => (evalOptActions_cons_none ce3G I rest).trans (ce3_eval_above hv rest)
  | some a :: rest => by
      classical
      by_cases ha : a ∈ admissibleAdditions I
      · have hne : I ≠ taI_u := fun h ↦
          absurd (h ▸ hv : ThreeAct.v ∈ taI_u) (by rw [mem_taI_u]; decide)
        rw [evalOptActions_cons_some_of_mem ce3G I ha,
          show ce3G ⟨I, a, ha⟩ = 0 by dsimp only [ce3G]; rw [ite_eq_right (fun hc ↦ hne hc.1)],
          zero_add, ce3_eval_above (le_insertAdmissible I a ha hv) rest]
      · rw [evalOptActions_cons_some_of_notMem ce3G I ha, ce3_eval_above hv rest]

/-- Unprefixed diamond support (`IsTwoSidedSupportedDiamond M₁ (d.base, ()) d`) without reachable
prefix-paired diamond support (`IsReachableTwoSidedSupportedDiamond M₁ (⊥, ()) d`) does not
identify off-reference path values in `\label{thm:support-separation-main}` part (3): causal models
`M₁, M₂` satisfying **C1**, **C2**, `IsMarkovReducedState`, and **C4** can share identical
observational laws (`obsLaw M₁ = obsLaw M₂`), positive initial mass, reference-path support, and
two-sided diamond support at `(d.base, ())`, while disagreeing on `QValue γ (⊥, ())`
(`0` vs `1`). -/
theorem not_identified_without_reachable_diamond_support :
    ∃ (M₁ M₂ : LongitudinalCausalModel.{0, 0, 0} ThreeAct Unit)
      (γ : AdmissiblePath (⊥ : LowerSet ThreeAct) ⊤) (d : Diamond threeActLinearExt)
      (s : DiamondSwapSeq threeActLinearExt (referencePath threeActLinearExt ⊥ ⊤ bot_le) γ),
      IsConsistent M₁ ∧ HasReducedStateIgnorability M₁ ∧ IsMarkovReducedState M₁ ∧
      HasAdditiveStructuralMean M₁ ∧ IsConsistent M₂ ∧ HasReducedStateIgnorability M₂ ∧
      IsMarkovReducedState M₂ ∧ HasAdditiveStructuralMean M₂ ∧ obsLaw M₁ = obsLaw M₂ ∧
      (M₁.P.map (M₁.Z 0)) {(⊥, ())} ≠ 0 ∧ (M₁.P.map (M₁.Z 0)) {(d.base, ())} ≠ 0 ∧
      IsSupportedPath M₁ (⊥, ()) (referencePath threeActLinearExt ⊥ ⊤ bot_le) ∧
      s.swaps = [(d, 1)] ∧ IsTwoSidedSupportedDiamond M₁ (d.base, ()) d ∧
      ¬ IsReachableTwoSidedSupportedDiamond M₁ (⊥, ()) d ∧
      M₁.QValue γ (⊥, ()) = 0 ∧ M₂.QValue γ (⊥, ()) = 1 ∧
      M₁.QValue γ (⊥, ()) ≠ M₂.QValue γ (⊥, ()) := by
  classical
  let M₁ : LongitudinalCausalModel.{0, 0, 0} ThreeAct Unit :=
    mkTwoCoinCausalModel ce3Act0 ce3Act1 ce3DetAct (fun _ ↦ (0 : EdgeField ThreeAct))
  let M₂ : LongitudinalCausalModel.{0, 0, 0} ThreeAct Unit :=
    mkTwoCoinCausalModel ce3Act0 ce3Act1 ce3DetAct ce3GOf
  rcases mkTwoCoinCausalModel_props ce3Act0 ce3Act1 ce3DetAct (fun _ ↦ (0 : EdgeField ThreeAct))
    with ⟨hC1₁, hC2₁, hM₁, hC4₁, hpos₁, hQ₁⟩
  rcases mkTwoCoinCausalModel_props ce3Act0 ce3Act1 ce3DetAct ce3GOf
    with ⟨hC1₂, hC2₂, hM₂, hC4₂, _, hQ₂⟩
  have hu_bot := (mem_admissibleAdditions_threeAct ⊥ .u).mpr LowerSet.notMem_bot
  have hins_u : insertAdmissible ⊥ ThreeAct.u hu_bot = taI_u := by
    rw [insertAdmissible_eq_sup, bot_sup_eq]; rfl
  have hv_u : ThreeAct.v ∈ admissibleAdditions taI_u := taDiamond.fst_mem
  have hins_uv : insertAdmissible taI_u ThreeAct.v hv_u = taI_uv := insertAdmissible_eq_sup _ _ _
  have hw_u : ThreeAct.w ∈ admissibleAdditions taI_u := taDiamond.snd_mem
  have hins_uw : insertAdmissible taI_u ThreeAct.w hw_u = taI_uw := insertAdmissible_eq_sup _ _ _
  have htr₁ : ∀ b, M₁.transKernel b =
      mkCountableKernel fun p ↦ Measure.dirac (detIdealStep p.1 (some p.2)) :=
    fun b ↦ congrFun (mkTwoCoinCausalModel_transKernel ce3Act0 ce3Act1 ce3DetAct
      (fun _ ↦ (0 : EdgeField ThreeAct))) b
  have hprop₁ : ∀ b, M₁.propensity b = tcPropensity ce3Act0 ce3Act1 ce3DetAct b :=
    fun b ↦ congrFun (mkTwoCoinCausalModel_propensity ce3Act0 ce3Act1 ce3DetAct
      (fun _ ↦ (0 : EdgeField ThreeAct))) b
  have hobs : obsLaw M₁ = obsLaw M₂ := by
    refine obsLaw_mkTwoCoinCausalModel_congr ce3Act0 ce3Act1 ce3DetAct
      (fun _ ↦ (0 : EdgeField ThreeAct)) ce3GOf fun L ω ↦ ?_
    rw [evalOptActions_zero]; symm
    let Zω := fun b ↦ (tcZA ce3Act0 ce3Act1 ce3DetAct b ω).1
    let Aω := fun b ↦ (tcZA ce3Act0 ce3Act1 ce3DetAct b ω).2
    by_cases hz : (Zω 0).1 = ⊥
    · have hA0 : Aω 0 = some .u := by
        dsimp only [Aω]; rw [tcZA_zero_snd]; dsimp only [ce3Act0]; rw [ite_eq_left hz]
      have hz' : Zω 0 = (⊥, ()) := Prod.ext hz rfl
      have hZ1 : (Zω 1).1 = taI_u := by
        dsimp only [Zω]; rw [tcZA_one_fst]; change (detIdealStep (Zω 0) (Aω 0)).1 = taI_u
        rw [hz', hA0, detIdealStep_some_of_mem _ hu_bot, hins_u]
      have hA1 : Aω 1 = some .v := by
        dsimp only [Aω]; rw [tcZA_one_snd]; dsimp only [ce3Act1]; rw [ite_eq_left hZ1]
      have hg_u : ce3G ⟨⊥, .u, hu_bot⟩ = 0 := by
        dsimp only [ce3G]; rw [ite_eq_right (fun hc ↦ by cases hc.2)]
      rw [show ce3GOf (Zω 0) = ce3G by dsimp only [ce3GOf]; rw [ite_eq_left hz], hz]
      match L with
      | 0 => exact evalOptActions_nil _ _
      | 1 =>
          rw [show (List.finRange 1).map (fun k ↦ Aω k.1) = [Aω 0] from rfl, hA0,
            evalOptActions_cons_some_of_mem ce3G ⊥ hu_bot, hins_u, hg_u, zero_add,
            evalOptActions_nil]
      | _ + 2 =>
          rw [List.finRange_succ, List.map_cons, Fin.val_zero,
            show (tcZA ce3Act0 ce3Act1 ce3DetAct 0 ω).2 = some .u from hA0,
            List.finRange_succ, List.map_cons, List.map_cons, Fin.val_succ, Fin.val_zero,
            show (tcZA ce3Act0 ce3Act1 ce3DetAct 1 ω).2 = some .v from hA1,
            evalOptActions_cons_some_of_mem ce3G ⊥ hu_bot, hins_u, hg_u, zero_add,
            evalOptActions_cons_some_of_mem ce3G taI_u hv_u,
            show ce3G ⟨taI_u, .v, hv_u⟩ = 0 by
              dsimp only [ce3G]; rw [ite_eq_right (fun hc ↦ by cases hc.2)], zero_add]
          exact ce3_eval_above
            ((mem_insertAdmissible_iff taI_u ThreeAct.v hv_u ThreeAct.v).mpr (Or.inl rfl)) _
    · rw [show ce3GOf (Zω 0) = 0 by dsimp only [ce3GOf]; rw [ite_eq_right hz],
        evalOptActions_zero]
  have hw1_u : walkIdeal (⊥ : LowerSet ThreeAct) [.u] = taI_u := by
    rw [walkIdeal_cons, walkIdeal_nil, stepIdeal_eq_insertAdmissible ⊥ ThreeAct.u hu_bot, hins_u]
  have hw2_uv : walkIdeal (⊥ : LowerSet ThreeAct) [.u, .v] = taI_uv := by
    rw [walkIdeal_cons, stepIdeal_eq_insertAdmissible ⊥ ThreeAct.u hu_bot, hins_u, walkIdeal_cons,
      walkIdeal_nil, stepIdeal_eq_insertAdmissible taI_u ThreeAct.v hv_u, hins_uv]
  have hc_u1 : ∀ c, ce3Act1 (taI_u, ()) c = some .v := fun _ ↦ by
    dsimp only [ce3Act1]; rw [ite_eq_left rfl]
  have hsupp_ref : IsSupportedPath M₁ (⊥, ()) (referencePath threeActLinearExt ⊥ ⊤ bot_le) := by
    rw [threeAct_referencePath_bot_top]
    refine isSupportedPath_of_detIdealStep M₁ htr₁ taPath₁ (⊥, ()) rfl fun b hb _ ↦ ?_
    rw [show taPath₁.length = 3 from rfl] at hb; interval_cases b
    · rw [hprop₁ 0, tcPropensity_zero, mkCountableKernel_apply]
      exact twoPointMeasure_half_ne_zero (Or.inl (by
        change some .u = ce3Act0 (⊥, ()) false; dsimp only [ce3Act0]; rw [ite_eq_left rfl]))
    · rw [hprop₁ 1, tcPropensity_one, mkCountableKernel_apply]
      exact twoPointMeasure_half_ne_zero (Or.inl (by
        change some .v = ce3Act1 (walkIdeal ⊥ [.u], ()) false; rw [hw1_u, hc_u1]))
    · rw [hprop₁ 2, tcPropensity_add_two, mkCountableKernel_apply]
      change Measure.dirac (ce3DetAct 0 (walkIdeal ⊥ [.u, .v], ())) {some .w} ≠ 0
      rw [hw2_uv, show ce3DetAct 0 (taI_uv, ()) = some .w by
        dsimp only [ce3DetAct]; rw [ite_eq_left rfl]]
      simp
  have hf0 : ce3Act0 (taI_u, ()) false = some .v := by
    dsimp only [ce3Act0]; rw [ite_eq_right taI_u_ne_bot, ite_eq_left rfl]; rfl
  have ht0 : ce3Act0 (taI_u, ()) true = some .w := by
    dsimp only [ce3Act0]; rw [ite_eq_right taI_u_ne_bot, ite_eq_left rfl]; rfl
  have hsupp_d : IsTwoSidedSupportedDiamond M₁ (taDiamond.base, ()) taDiamond := by
    rw [isTwoSidedSupportedDiamond_iff]; refine ⟨rfl,
      isSupportedPath_of_detIdealStep M₁ htr₁ taDiamond.lowerPath (taI_u, ()) rfl
        fun b hb _ ↦ ?_,
      isSupportedPath_of_detIdealStep M₁ htr₁ taDiamond.upperPath (taI_u, ()) rfl
        fun b hb _ ↦ ?_⟩
    · rw [Diamond.lowerPath_length] at hb; interval_cases b
      · rw [hprop₁ 0, tcPropensity_zero, mkCountableKernel_apply]
        exact twoPointMeasure_half_ne_zero (Or.inl hf0.symm)
      · have hw : walkIdeal taI_u (taDiamond.lowerPath.actions.take 1) = taI_uv := by
          rw [Diamond.lowerPath_actions]; change walkIdeal taI_u [.v] = taI_uv
          rw [walkIdeal_cons, walkIdeal_nil, stepIdeal_eq_insertAdmissible taI_u .v hv_u, hins_uv]
        rw [hprop₁ 1, tcPropensity_one, mkCountableKernel_apply]
        exact twoPointMeasure_half_ne_zero (Or.inl (by
          change some .w = ce3Act1 (walkIdeal taI_u (taDiamond.lowerPath.actions.take 1), ()) false
          rw [hw]; dsimp only [ce3Act1]; rw [ite_eq_right taI_uv_ne_taI_u, ite_eq_left rfl]))
    · rw [Diamond.upperPath_length] at hb; interval_cases b
      · rw [hprop₁ 0, tcPropensity_zero, mkCountableKernel_apply]
        exact twoPointMeasure_half_ne_zero (Or.inr ht0.symm)
      · have hw : walkIdeal taI_u (taDiamond.upperPath.actions.take 1) = taI_uw := by
          rw [Diamond.upperPath_actions]; change walkIdeal taI_u [.w] = taI_uw
          rw [walkIdeal_cons, walkIdeal_nil, stepIdeal_eq_insertAdmissible taI_u .w hw_u, hins_uw]
        rw [hprop₁ 1, tcPropensity_one, mkCountableKernel_apply]
        exact twoPointMeasure_half_ne_zero (Or.inl (by
          change some .v = ce3Act1 (walkIdeal taI_u (taDiamond.upperPath.actions.take 1), ()) false
          rw [hw]; dsimp only [ce3Act1]
          rw [ite_eq_right taI_uw_ne_taI_u, ite_eq_right taI_uw_ne_taI_uv, ite_eq_left rfl]))
  have hnot_reach : ¬ IsReachableTwoSidedSupportedDiamond M₁ (⊥, ()) taDiamond := fun hreach ↦ by
    rcases (isReachableTwoSidedSupportedDiamond_iff M₁ (⊥, ()) taDiamond).mp hreach
      with ⟨η, _, hup⟩
    have hη_mem : ∀ x, x ∈ η.actions ↔ x = .u := fun x ↦ by
      rw [η.mem_actions_iff]; change (x = .u ∧ x ∉ (⊥ : LowerSet ThreeAct)) ↔ x = .u; simp
    have hη_act : η.actions = [.u] := by
      have hnd := η.actions_nodup; rcases h : η.actions with _ | ⟨a, _ | ⟨b, _⟩⟩
      · exact absurd ((hη_mem .u).mpr rfl) (by simp [h])
      · rw [congrArg (· :: []) ((hη_mem a).mp (by simp [h]))]
      · rw [h, List.nodup_cons, (hη_mem a).mp (by simp [h]), (hη_mem b).mp (by simp [h])] at hnd
        exact absurd List.mem_cons_self hnd.1
    have hup_act : (η.append taDiamond.upperPath).actions = [.u, .w, .v] := by
      rw [AdmissiblePath.append_actions, hη_act, Diamond.upperPath_actions]; rfl
    have hlt1 : 1 < (η.append taDiamond.upperPath).length := by
      rw [AdmissiblePath.length_def, hup_act]; decide
    have hae := ((isSupportedPath_iff M₁ (⊥, ()) _).mp hup).2 1 hlt1
    rw [pathInducedStateLaw_detIdealStep M₁.transKernel htr₁ _ (⊥, ()) rfl
      (Nat.le_of_lt hlt1), show (η.append taDiamond.upperPath).actions.take 1 = [.u] by
      rw [hup_act]; rfl, hw1_u, ae_iff, Measure.dirac_apply' (taI_u, ())
      (DiscreteMeasurableSpace.forall_measurableSet _)] at hae
    have hlt1' : 1 < (η.append taDiamond.upperPath).actions.length := by rw [hup_act]; decide
    have hpos_w : 0 < (M₁.propensity 1 (taI_u, ()) {some .w}).toReal := by
      by_contra hn; rw [Set.indicator_of_mem (by
        rw [Set.mem_ofPred_eq, (List.getElem_of_eq hup_act hlt1').trans rfl]; exact hn),
        Pi.one_apply] at hae; exact one_ne_zero hae
    have hzero : M₁.propensity 1 (taI_u, ()) {some .w} = 0 := by
      rw [hprop₁ 1, tcPropensity_one, mkCountableKernel_apply, hc_u1 false, hc_u1 true]
      simp [twoPointMeasure_singleton]
    rw [hzero, ENNReal.toReal_zero] at hpos_w; exact lt_irrefl 0 hpos_w
  let s := DiamondSwapSeq.single taDiamond 1
    ⟨Or.inl rfl, taPrefix, ⟨[], trivial, taDiamond_top_eq⟩,
     Or.inl ⟨rfl, threeAct_referencePath_bot_top, rfl⟩⟩
  have hval₁ : M₁.QValue taPath₂ (⊥, ()) = 0 := by
    rw [hQ₁ (⊥, ()) taPath₂, ← evalOptActions_map_some_aux 0 taPath₂.actions taPath₂ rfl,
      evalOptActions_zero]
  have hval₂ : M₂.QValue taPath₂ (⊥, ()) = 1 := by
    have hv_uw := (mem_admissibleAdditions_threeAct taI_uw .v).mpr (by rw [mem_taI_uw]; decide)
    rw [hQ₂ (⊥, ()) taPath₂,
      show ce3GOf (⊥, ()) = ce3G by dsimp only [ce3GOf]; rw [ite_eq_left rfl],
      ← evalOptActions_map_some_aux ce3G taPath₂.actions taPath₂ rfl, taPath₂_actions]
    simp only [List.map]
    rw [evalOptActions_cons_some_of_mem ce3G ⊥ hu_bot, hins_u,
      show ce3G ⟨⊥, .u, hu_bot⟩ = 0 by
        dsimp only [ce3G]; rw [ite_eq_right (fun hc ↦ by cases hc.2)],
      zero_add, evalOptActions_cons_some_of_mem ce3G taI_u hw_u, hins_uw,
      show ce3G ⟨taI_u, .w, hw_u⟩ = 1 by dsimp only [ce3G]; rw [ite_eq_left ⟨rfl, rfl⟩],
      evalOptActions_cons_some_of_mem ce3G taI_uw hv_uw,
      show ce3G ⟨taI_uw, .v, hv_uw⟩ = 0 by
        dsimp only [ce3G]; rw [ite_eq_right (fun hc ↦ by cases hc.2)],
      zero_add, evalOptActions_nil]
    ring
  exact ⟨M₁, M₂, taPath₂, taDiamond, s, hC1₁, hC2₁, hM₁, hC4₁, hC1₂, hC2₂, hM₂, hC4₂, hobs,
    hpos₁ (⊥, ()), hpos₁ (taDiamond.base, ()), hsupp_ref, rfl, hsupp_d, hnot_reach, hval₁, hval₂,
    by rw [hval₁, hval₂]; norm_num⟩
end ErratumCounterexamples
end Papers.arxiv_2604_26472
