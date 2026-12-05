module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Cramer
public import PaperLib.Probability.LargeDeviations.CramerInversion
public import PaperLib.Probability.LargeDeviations.CramerRate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_24897.DigitalGenus
public import Papers.arxiv_2608_24897.Model
public import Papers.arxiv_2608_24897.Multifractal
public import Papers.arxiv_2608_24897.TransferOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multifractal Large-Deviation Scaling and Logarithmic Tail Slopes

Formalizes Section V.A (, Eq. `\eqref{eq:tailslope}`) of `arXiv:2608.24897v1`
under standard Lean axioms, linking the single-cell rare-density tail `p_1(ν) = Pr(ρ > ν)` (and
void tail `Pr(ρ < ν)`) to the multifractal spectrum `τ(q), α(q), f(α)`:
1. **Single-step log-multiplier and i.i.d. bridge**: `logMultiplier`, `stepLogMeasure`,
   `iidStepMeasure`, and law equality across `cascadePermMeasure`, `logLaw`, and `iidStepMeasure`.
2. **Exact CGF and Cramér–Legendre identity**: `cgf(q) = ((d : ℝ) * (q - 1) - τ(q)) ln b`,
   `cgf'(q) = ((d : ℝ) - α(q)) ln b`, `α(q) = d - θ / (j ln b)`, and rate `(d - f(α(q))) ln b`.
3. **Chernoff bounds and Cramér tail limits**: finite-`j` positivity and Chernoff bounds, plus
   exact `j → ∞` limits on both `q > 0` (peak) and `q < 0` (void) lobes and on `oneCellProb`.
4. **Legendre logarithmic slope `-q`**: `HasDerivAt (ldpTailRate p) (-q)` at `(d - α(q)) ln b`
   for all `q ∈ ℝ`, yielding the finite-difference log-slope limit for `oneCellProb`.

## Source correspondence
- `paper1_letter.tex` (,
  Eq. `\eqref{eq:tailslope}`, lines 445–454).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2608_24897
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

section SingleStepAndLawBridge

/-- Single-step normalized log-multiplier `c_i = ln(n * p_i)` for branching alphabet `β`. -/
def logMultiplier {β : Type*} [Fintype β] (p : β → ℝ) (i : β) : ℝ :=
  Real.log ((Fintype.card β : ℝ) * p i)
theorem logMultiplier_def {β : Type*} [Fintype β] (p : β → ℝ) (i : β) :
    logMultiplier p i = Real.log ((Fintype.card β : ℝ) * p i) := by rw [logMultiplier]
@[simp] theorem logMultiplier_apply {β : Type*} [Fintype β] (p : β → ℝ) (i : β) :
    logMultiplier p i = Real.log ((Fintype.card β : ℝ) * p i) := by rw [logMultiplier]

/-- Single-step probability law of `logMultiplier p` on Borel `ℝ`. -/
def stepLogMeasure {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) : Measure ℝ :=
  ((uniformBranchPMF β).map (logMultiplier p)).toMeasure
theorem stepLogMeasure_def {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) :
    stepLogMeasure p = ((uniformBranchPMF β).map (logMultiplier p)).toMeasure := by
  rw [stepLogMeasure]
/-- `stepLogMeasure p` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStepLogMeasure {β : Type*} [Fintype β] [Nonempty β]
    (p : β → ℝ) : IsProbabilityMeasure (stepLogMeasure p) := by
  rw [stepLogMeasure_def]; infer_instance

/-- Canonical i.i.d. product measure `Measure.infinitePi` of single-step log-multipliers. -/
def iidStepMeasure {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepLogMeasure p)
theorem iidStepMeasure_def {β : Type*} [Fintype β] [Nonempty β] (p : β → ℝ) :
    iidStepMeasure p = Measure.infinitePi (fun _ : ℕ ↦ stepLogMeasure p) := by rw [iidStepMeasure]
/-- `iidStepMeasure p` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureIidStepMeasure {β : Type*} [Fintype β] [Nonempty β]
    (p : β → ℝ) : IsProbabilityMeasure (iidStepMeasure p) := by
  rw [iidStepMeasure_def]; infer_instance

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Each coordinate `ω ↦ ω k` preserves measure from `iidStepMeasure p` to `stepLogMeasure p`. -/
theorem measurePreserving_eval_iidStepMeasure (p : β → ℝ) (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) (iidStepMeasure p) (stepLogMeasure p) := by
  rw [iidStepMeasure_def]; exact measurePreserving_eval_infinitePi _ k
@[simp] theorem iidStepMeasure_map_eval (p : β → ℝ) (k : ℕ) :
    (iidStepMeasure p).map (fun ω : ℕ → ℝ ↦ ω k) = stepLogMeasure p :=
  (measurePreserving_eval_iidStepMeasure p k).map_eq

/-- Coordinate projections `ω ↦ ω k` are mutually independent under `iidStepMeasure p`. -/
theorem iIndepFun_iidStepMeasure (p : β → ℝ) :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) (iidStepMeasure p) := by
  rw [iidStepMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepLogMeasure p) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- All coordinates `ω ↦ ω k` are identically distributed under `iidStepMeasure p`. -/
theorem identDistrib_iidStepMeasure (p : β → ℝ) (k : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω k) (fun ω : ℕ → ℝ ↦ ω 0)
      (iidStepMeasure p) (iidStepMeasure p) :=
  ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
    by simp [iidStepMeasure_map_eval]⟩

/-- Each coordinate `ω ↦ ω k` under `iidStepMeasure p` has law `stepLogMeasure p`. -/
theorem identDistrib_iidStepMeasure_id (p : β → ℝ) (k : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω k) id (iidStepMeasure p) (stepLogMeasure p) :=
  ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
    by simp [iidStepMeasure_map_eval]⟩

/-- Every function `g : ℝ → ℝ` is integrable under `stepLogMeasure p`. -/
theorem integrable_stepLogMeasure (p : β → ℝ) (g : ℝ → ℝ) : Integrable g (stepLogMeasure p) := by
  rw [stepLogMeasure_def,
    ← ((uniformBranchPMF β).map (logMultiplier p)).restrict_toMeasure_support, PMF.support_map]
  exact IntegrableOn.of_finite ((Set.toFinite _).image (logMultiplier p))

/-- Exact expectation formula for `g` under `stepLogMeasure p`. -/
theorem integral_stepLogMeasure (p : β → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(stepLogMeasure p) =
      (Fintype.card β : ℝ)⁻¹ * ∑ i : β, g (logMultiplier p i) := by
  let _ : MeasurableSpace β := ⊤; have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (logMultiplier p) := measurable_of_finite _
  have hint : Integrable g ((uniformBranchPMF β).toMeasure.map (logMultiplier p)) := by
    rw [PMF.toMeasure_map _ _ hmeas]; exact integrable_stepLogMeasure p g
  have hintβ : Integrable (fun i : β ↦ g (logMultiplier p i))
      (uniformBranchPMF β).toMeasure := by
    rw [← (uniformBranchPMF β).restrict_toMeasure_support]
    exact IntegrableOn.of_finite (Set.toFinite _)
  rw [stepLogMeasure_def, ← PMF.toMeasure_map _ _ hmeas,
    integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hintβ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.real_def, (uniformBranchPMF β).toMeasure_apply_singleton i
      (measurableSet_singleton i), uniformBranchPMF_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]

/-- The domain `integrableExpSet` of `stepLogMeasure p` is `Set.univ`. -/
theorem integrableExpSet_id_stepLogMeasure (p : β → ℝ) :
    integrableExpSet id (stepLogMeasure p) = Set.univ :=
  Set.eq_univ_of_forall fun t ↦ integrable_stepLogMeasure p (fun x ↦ Real.exp (t * x))

/-- The domain `integrableExpSet` of `ω ↦ ω 0` under `iidStepMeasure p` is `Set.univ`. -/
theorem integrableExpSet_coord_iidStepMeasure (p : β → ℝ) :
    integrableExpSet (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p) = Set.univ := by
  ext t
  have hcomp := (identDistrib_iidStepMeasure_id (p := p) 0).comp (measurable_const_mul t).exp
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact hcomp.integrable_iff.mpr (integrable_stepLogMeasure p (fun x ↦ Real.exp (t * x)))

/-- Under `uniformPermMeasure β`, `logMultiplier p (σ a)` has law `stepLogMeasure p`. -/
theorem uniformPermMeasure_map_logMultiplier (p : β → ℝ) (a : β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    (uniformPermMeasure β).map (fun σ : Equiv.Perm β ↦ logMultiplier p (σ a)) =
      stepLogMeasure p := by
  ext S hS
  have hmeas : Measurable (fun σ : Equiv.Perm β ↦ logMultiplier p (σ a)) := measurable_of_finite _
  have hL : ((uniformPermMeasure β).map (fun σ ↦ logMultiplier p (σ a))).real S =
      (Fintype.card β : ℝ)⁻¹ * ∑ i : β, S.indicator (fun _ ↦ (1 : ℝ)) (logMultiplier p i) := by
    rw [Measure.real_def, Measure.map_apply hmeas hS, ← Measure.real_def,
      ← integral_indicator_one (hS.preimage hmeas), show (fun σ : Equiv.Perm β ↦
        ((fun σ' ↦ logMultiplier p (σ' a)) ⁻¹' S).indicator (1 : Equiv.Perm β → ℝ) σ) =
        fun σ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (logMultiplier p (σ a)) from funext fun _ ↦ rfl]
    exact integral_uniformPermMeasure_eval a
      (fun i ↦ S.indicator (fun _ ↦ (1 : ℝ)) (logMultiplier p i))
  have hR : (stepLogMeasure p).real S = (Fintype.card β : ℝ)⁻¹ *
      ∑ i : β, S.indicator (fun _ ↦ (1 : ℝ)) (logMultiplier p i) := by
    rw [← integral_indicator_one hS]; exact integral_stepLogMeasure p _
  have _ : IsProbabilityMeasure ((uniformPermMeasure β).map
      (fun σ : Equiv.Perm β ↦ logMultiplier p (σ a))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ S),
    ← ENNReal.ofReal_toReal (measure_ne_top (stepLogMeasure p) S)]
  exact congrArg ENNReal.ofReal (hL.trans hR.symm)

private lemma cascadePermMeasure_map_cascadeLogDensity_eq_pi
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)]
    (p : β → ℝ) (j : ℕ) (u : Fin j → β) :
    (cascadePermMeasure β).map (cascadeLogDensity p j u) =
      (Measure.pi (fun _ : Fin j ↦ stepLogMeasure p)).map
        (fun y : Fin j → ℝ ↦ ∑ r : Fin j, y r) := by
  let pref : Fin j → List β := fun r ↦ List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩)
  have hpref_inj : Function.Injective pref := fun _ _ h ↦
    Fin.ext (by simpa [pref] using congrArg List.length h)
  let Z : Fin j → (List β → Equiv.Perm β) → ℝ := fun r ω ↦ logMultiplier p ((ω (pref r)) (u r))
  have hZ_meas : ∀ r : Fin j, Measurable (Z r) := fun r ↦
    (measurable_of_finite (fun σ : Equiv.Perm β ↦ logMultiplier p (σ (u r)))).comp
      (measurable_pi_apply (pref r))
  have h_ind : iIndepFun Z (cascadePermMeasure β) := by
    rw [cascadePermMeasure_def]
    exact ((PaperLib.ProbabilityTheory.iIndepFun_eval_treeProductMeasure β
        (uniformPermMeasure β)).precomp hpref_inj).comp
      (fun r σ ↦ logMultiplier p (σ (u r))) (fun _ ↦ measurable_of_finite _)
  have hmap : ∀ r : Fin j, (cascadePermMeasure β).map (Z r) = stepLogMeasure p := fun r ↦ by
    have hg : Measurable (fun σ : Equiv.Perm β ↦ logMultiplier p (σ (u r))) :=
      measurable_of_finite _
    rw [show Z r = (fun σ : Equiv.Perm β ↦ logMultiplier p (σ (u r))) ∘ (fun ω ↦ ω (pref r))
        from rfl, ← Measure.map_map hg (measurable_pi_apply (pref r)), cascadePermMeasure_def,
      PaperLib.ProbabilityTheory.treeProductMeasure_map_eval,
      uniformPermMeasure_map_logMultiplier]
  have hpi : (cascadePermMeasure β).map (fun ω (r : Fin j) ↦ Z r ω) =
      Measure.pi (fun _ : Fin j ↦ stepLogMeasure p) := by
    rw [h_ind.map_fun_eq_pi_map fun r ↦ (hZ_meas r).aemeasurable]
    exact congrArg Measure.pi (funext hmap)
  rw [show cascadeLogDensity p j u =
      (fun y : Fin j → ℝ ↦ ∑ r : Fin j, y r) ∘ (fun ω (r : Fin j) ↦ Z r ω) by
      ext ω; simp [cascadeLogDensity_def, cascadePermWeight_apply, Z, pref],
    ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr hZ_meas), hpi]

/-- Exact law equality: under `cascadePermMeasure β`, `cascadeLogDensity p j u` is distributed
identically to `logLaw (logMultiplier p) j`. -/
theorem cascadePermMeasure_map_cascadeLogDensity (p : β → ℝ) (j : ℕ) (u : Fin j → β)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    (cascadePermMeasure β).map (cascadeLogDensity p j u) =
      (logLaw (logMultiplier p) j).toMeasure := by
  rw [cascadePermMeasure_map_cascadeLogDensity_eq_pi, logLaw_eq_map_sum]
  let _ : MeasurableSpace β := ⊤; have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hstep : Measurable (logMultiplier p) := measurable_of_finite _
  have hcoord : Measurable (fun (v : Fin j → β) (r : Fin j) ↦ logMultiplier p (v r)) :=
    measurable_pi_iff.mpr fun r ↦ hstep.comp (measurable_pi_apply r)
  have hpi_unif : (uniformBranchPMF (Fin j → β)).toMeasure =
      Measure.pi (fun _ : Fin j ↦ (uniformBranchPMF β).toMeasure) := by
    refine Measure.ext_of_singleton fun v ↦ ?_
    rw [(uniformBranchPMF (Fin j → β)).toMeasure_apply_singleton v (measurableSet_singleton v),
      uniformBranchPMF_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow,
      show ({v} : Set (Fin j → β)) = Set.univ.pi (fun r ↦ {v r}) by ext w; simp [funext_iff],
      Measure.pi_pi _ (fun r ↦ ({v r} : Set β)), Finset.prod_congr rfl fun r _ ↦ by
        rw [(uniformBranchPMF β).toMeasure_apply_singleton _ (measurableSet_singleton _),
          uniformBranchPMF_apply], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi_step : (uniformBranchPMF (Fin j → β)).toMeasure.map
      (fun (v : Fin j → β) (r : Fin j) ↦ logMultiplier p (v r)) =
      Measure.pi (fun _ : Fin j ↦ stepLogMeasure p) := by
    rw [hpi_unif, Measure.pi_map_pi fun _ ↦ hstep.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ by
      rw [stepLogMeasure_def, PMF.toMeasure_map _ _ hstep])
  have hsum : Measurable (fun y : Fin j → ℝ ↦ ∑ r : Fin j, y r) := by fun_prop
  rw [show (fun v : Fin j → β ↦ ∑ r : Fin j, logMultiplier p (v r)) =
      (fun y : Fin j → ℝ ↦ ∑ r : Fin j, y r) ∘
        (fun (v : Fin j → β) (r : Fin j) ↦ logMultiplier p (v r)) from rfl,
    ← PMF.toMeasure_map _ _ (hsum.comp hcoord), ← Measure.map_map hsum hcoord, hpi_step]

/-- Exact law equality: under `iidStepMeasure p`, `∑ k ∈ range j, ω k` has law
`logLaw (logMultiplier p) j`. -/
theorem iidStepMeasure_map_sum_range (p : β → ℝ) (j : ℕ) :
    (iidStepMeasure p).map (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range j, ω k) =
      (logLaw (logMultiplier p) j).toMeasure := by
  let _ : MeasurableSpace (Equiv.Perm β) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm β) := ⟨fun _ ↦ trivial⟩
  have hpi : (iidStepMeasure p).map (fun (ω : ℕ → ℝ) (r : Fin j) ↦ ω r.1) =
      Measure.pi (fun _ : Fin j ↦ stepLogMeasure p) := by
    rw [((iIndepFun_iidStepMeasure p).precomp Fin.val_injective).map_fun_eq_pi_map
      fun r ↦ (measurable_pi_apply r.1).aemeasurable]
    exact congrArg Measure.pi (funext fun r ↦ iidStepMeasure_map_eval p r.1)
  rw [← cascadePermMeasure_map_cascadeLogDensity p j (fun _ ↦ Classical.arbitrary β),
    cascadePermMeasure_map_cascadeLogDensity_eq_pi,
    show (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range j, ω k) =
      (fun y : Fin j → ℝ ↦ ∑ r : Fin j, y r) ∘ (fun (ω : ℕ → ℝ) (r : Fin j) ↦ ω r.1) from
      funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ ω k) j).symm,
    ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1), hpi]

/-- Exact upper-tail law bridge between `cascadePermMeasure` and `logLaw`. -/
theorem cascadePermMeasure_real_density_gt {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (j : ℕ) (u : Fin j → β) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    (cascadePermMeasure β).real {ω | Real.exp θ < cascadeDensity p j u ω} =
      pairAvg (logLaw (logMultiplier p) j) (thresholdTest (Real.exp θ)) := by
  rw [show {ω | Real.exp θ < cascadeDensity p j u ω} = cascadeLogDensity p j u ⁻¹' Set.Ioi θ from
      Set.ext fun ω ↦ by simp [cascadeDensity_eq_exp_cascadeLogDensity hp, Real.exp_lt_exp],
    Measure.real_def, ← Measure.map_apply (measurable_cascadeLogDensity p j u) measurableSet_Ioi,
    cascadePermMeasure_map_cascadeLogDensity, ← Real.log_exp θ,
    toMeasure_Ioi_eq_pairAvg (finite_support_logLaw (logMultiplier p) j), Real.log_exp]

/-- Exact upper-tail law bridge between `logLaw` and `iidStepMeasure`. -/
theorem pairAvg_thresholdTest_eq_iidStepMeasure (p : β → ℝ) (j : ℕ) (θ : ℝ) :
    pairAvg (logLaw (logMultiplier p) j) (thresholdTest (Real.exp θ)) =
      ((iidStepMeasure p) {ω | θ < ∑ k ∈ Finset.range j, ω k}).toReal := by
  rw [← toMeasure_Ioi_eq_pairAvg (finite_support_logLaw (logMultiplier p) j) (Real.exp θ),
    Real.log_exp, ← iidStepMeasure_map_sum_range p j,
    Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) measurableSet_Ioi]
  rfl

/-- Exact lower-tail law bridge between `cascadePermMeasure` and `iidStepMeasure` for
`{ρ < exp θ}`. -/
theorem cascadePermMeasure_real_density_lt {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (j : ℕ) (u : Fin j → β) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm β)] [MeasurableSingletonClass (Equiv.Perm β)] :
    (cascadePermMeasure β).real {ω | cascadeDensity p j u ω < Real.exp θ} =
      ((iidStepMeasure p) {ω | ∑ k ∈ Finset.range j, ω k < θ}).toReal := by
  rw [show {ω | cascadeDensity p j u ω < Real.exp θ} = cascadeLogDensity p j u ⁻¹' Set.Iio θ from
      Set.ext fun ω ↦ by simp [cascadeDensity_eq_exp_cascadeLogDensity hp, Real.exp_lt_exp],
    Measure.real_def, ← Measure.map_apply (measurable_cascadeLogDensity p j u) measurableSet_Iio,
    cascadePermMeasure_map_cascadeLogDensity, ← iidStepMeasure_map_sum_range p j,
    Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) measurableSet_Iio]
  rfl

end SingleStepAndLawBridge

section ExactCGFAndCramerRate

variable {β : Type*} [Fintype β] [Nonempty β]

private lemma cgf_stepLogMeasure_eq_log_card {b : ℝ} (hb : 1 < b) {p : β → ℝ}
    (hp : ∀ i, 0 < p i) (q : ℝ) :
    cgf id (stepLogMeasure p) q =
      Real.log (Fintype.card β : ℝ) * (q - 1) - massExponent b p q * Real.log b := by
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ i : β, Real.exp (q * logMultiplier p i) =
      (Fintype.card β : ℝ) ^ q * ∑ i : β, p i ^ q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [logMultiplier_apply, mul_comm q, Real.exp_mul, Real.exp_log (mul_pos hβ (hp i)),
      Real.mul_rpow hβ.le (hp i).le]
  have hmgf : mgf id (stepLogMeasure p) q = (Fintype.card β : ℝ) ^ (q - 1) * momentSum p q := by
    rw [mgf]; simp_rw [id_eq]
    rw [integral_stepLogMeasure p (fun x ↦ Real.exp (q * x)), momentSum_eq_sum hp, hexp,
      ← mul_assoc, ← Real.rpow_neg_one (Fintype.card β : ℝ), ← Real.rpow_add hβ]; ring_nf
  have hM := momentSum_pos ⟨Classical.arbitrary β, hp _⟩ q
  rw [cgf, hmgf, Real.log_mul (Real.rpow_pos_of_pos hβ (q - 1)).ne' hM.ne', Real.log_rpow hβ,
    massExponent_def, Real.logb, neg_mul, sub_neg_eq_add, div_mul_cancel₀ _ (Real.log_pos hb).ne']
  ring

/-- Exact closed form `cgf id (stepLogMeasure p) q = ((d : ℝ) * (q - 1) - τ(q)) * ln b`. -/
theorem cgf_stepLogMeasure_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    cgf id (stepLogMeasure p) q = ((d : ℝ) * (q - 1) - massExponent b p q) * Real.log b := by
  rw [cgf_stepLogMeasure_eq_log_card hb hp q, hcard, Real.log_pow]; ring
/-- Identical CGF formula for the coordinate `ω ↦ ω 0` under `iidStepMeasure p`. -/
theorem cgf_iidStepMeasure_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    cgf (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p) q =
      ((d : ℝ) * (q - 1) - massExponent b p q) * Real.log b := by
  rw [cgf, mgf_congr_of_identDistrib _ id (identDistrib_iidStepMeasure_id p 0) q]
  exact cgf_stepLogMeasure_eq hb hcard hp q
/-- At `q = 1`, unit mass conservation `∑ i, p i = 1` gives `cgf id (stepLogMeasure p) 1 = 0`. -/
theorem cgf_stepLogMeasure_one {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i : β, p i = 1) : cgf id (stepLogMeasure p) 1 = 0 := by
  rw [cgf_stepLogMeasure_eq hb hcard hp 1, massExponent_one b (fun i ↦ (hp i).le) hp1]; ring

private lemma hasDerivAt_cgf_stepLogMeasure_log_card {b : ℝ} (hb : 1 < b) {p : β → ℝ}
    (hp : ∀ i, 0 < p i) (q : ℝ) :
    HasDerivAt (cgf id (stepLogMeasure p))
      (Real.log (Fintype.card β : ℝ) - singularityExp b p q * Real.log b) q := by
  rw [show cgf id (stepLogMeasure p) = fun x ↦
      Real.log (Fintype.card β : ℝ) * (x - 1) - massExponent b p x * Real.log b from
      funext (cgf_stepLogMeasure_eq_log_card hb hp)]
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (Fintype.card β : ℝ) * (x - 1))
      (Real.log (Fintype.card β : ℝ)) q := by
    simpa using ((hasDerivAt_id q).sub_const (1 : ℝ)).const_mul (Real.log (Fintype.card β : ℝ))
  exact hd1.sub ((hasDerivAt_massExponent b ⟨Classical.arbitrary β, hp _⟩ q).mul_const _)
/-- Exact derivative of `cgf id (stepLogMeasure p)` at `q`: `((d : ℝ) - α(q)) * ln b`. -/
theorem hasDerivAt_cgf_stepLogMeasure {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    HasDerivAt (cgf id (stepLogMeasure p)) (((d : ℝ) - singularityExp b p q) * Real.log b) q := by
  convert hasDerivAt_cgf_stepLogMeasure_log_card hb hp q using 1; rw [hcard, Real.log_pow]; ring
/-- Pointwise `deriv` form of `hasDerivAt_cgf_stepLogMeasure`. -/
theorem deriv_cgf_stepLogMeasure {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    deriv (cgf id (stepLogMeasure p)) q = ((d : ℝ) - singularityExp b p q) * Real.log b :=
  (hasDerivAt_cgf_stepLogMeasure hb hcard hp q).deriv

/-- Threshold–singularity link (`\eqref{eq:tailslope}` right):
`θ / j = cgf'(q) ↔ α(q) = d - θ / (j ln b)`. -/
theorem threshold_div_eq_deriv_cgf_iff {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    {j : ℕ} (hj : 1 ≤ j) (θ q : ℝ) :
    θ / (j : ℝ) = deriv (cgf id (stepLogMeasure p)) q ↔
      singularityExp b p q = (d : ℝ) - θ / ((j : ℝ) * Real.log b) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [deriv_cgf_stepLogMeasure hb hcard hp q]
  constructor <;> intro h <;> field_simp [hj0, hlog0] at h ⊢ <;> linarith

/-- Cramér–Legendre spectrum identity: at `(d - α(q)) ln b`, rate is `(d - f(α(q))) * ln b`. -/
theorem cramerRate_deriv_cgf_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    cramerRate id (stepLogMeasure p) (((d : ℝ) - singularityExp b p q) * Real.log b) =
      ENNReal.ofReal (((d : ℝ) - singularitySpectrum b p q) * Real.log b) := by
  have hdom : Set.Iio (q + 1) ⊆ integrableExpSet id (stepLogMeasure p) := by
    rw [integrableExpSet_id_stepLogMeasure]; exact Set.subset_univ _
  have hcr := ProbabilityTheory.cramerRate_deriv_cgf hdom (lt_add_one q)
  rw [deriv_cgf_stepLogMeasure hb hcard hp q, cgf_stepLogMeasure_eq hb hcard hp q] at hcr
  convert hcr using 2; rw [singularitySpectrum_def]; ring

/-- Nonnegativity `0 ≤ (d : ℝ) - f(α(q))` via Gibbs' inequality on the escort Shannon entropy. -/
theorem singularitySpectrum_le_dim {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    0 ≤ (d : ℝ) - singularitySpectrum b p q := by
  have hp_ex : ∃ i, 0 < p i := ⟨Classical.arbitrary β, hp _⟩
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : ∀ i : β, 0 < escortWeight p q i := fun i ↦ by
    rw [escortWeight_of_pos (hp i) q]
    exact div_pos (Real.rpow_pos_of_pos (hp i) q) (momentSum_pos hp_ex q)
  have hμ_sum : ∑ i : β, escortWeight p q i = 1 := sum_escortWeight_eq_one hp_ex q
  have hkl : ∑ i : β, escortWeight p q i *
      Real.log (((Fintype.card β : ℝ) * escortWeight p q i)⁻¹) ≤ 0 := by
    calc _ ≤ ∑ i : β, ((Fintype.card β : ℝ)⁻¹ - escortWeight p q i) :=
          Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
            (inv_pos.mpr (mul_pos hβ (hμ_pos i)))) (hμ_pos i).le).trans_eq
            (by have h1 := (hμ_pos i).ne'; have h2 := hβ.ne'; field_simp)
      _ = 0 := by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ hβ.ne', hμ_sum, sub_self]
  have hsplit : ∑ i : β, escortWeight p q i *
      Real.log (((Fintype.card β : ℝ) * escortWeight p q i)⁻¹) =
      -((d : ℝ) * Real.log b) + singularitySpectrum b p q * Real.log b := by
    rw [singularitySpectrum_eq_shannon_escort b hp_ex q, neg_mul, Finset.sum_mul,
      ← show Real.log (Fintype.card β : ℝ) = (d : ℝ) * Real.log b by rw [hcard, Real.log_pow],
      ← one_mul (Real.log (Fintype.card β : ℝ)), ← hμ_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.log_inv, Real.log_mul hβ.ne' (hμ_pos i).ne', Real.logb, mul_assoc,
        div_mul_cancel₀ _ hlogb.ne']; ring
  exact nonneg_of_mul_nonneg_left (by rw [sub_mul]; linarith [hkl, hsplit]) hlogb

/-- Real-valued version of `cramerRate_deriv_cgf_eq`. -/
theorem toReal_cramerRate_deriv_cgf_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    (cramerRate id (stepLogMeasure p) (((d : ℝ) - singularityExp b p q) * Real.log b)).toReal =
      ((d : ℝ) - singularitySpectrum b p q) * Real.log b := by
  rw [cramerRate_deriv_cgf_eq hb hcard hp q, ENNReal.toReal_ofReal
    (mul_nonneg (singularitySpectrum_le_dim hb hcard hp q) (Real.log_pos hb).le)]
end ExactCGFAndCramerRate

section ChernoffAndCramerLimits

variable {β : Type*} [Fintype β] [Nonempty β]

private lemma stepLogMeasure_singleton_pos (p : β → ℝ) (i : β) :
    0 < (stepLogMeasure p) {logMultiplier p i} := by
  rw [stepLogMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply]
  refine (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).trans_le
    ((by simp [uniformBranchPMF_apply] : (Fintype.card β : ℝ≥0∞)⁻¹ ≤
      if logMultiplier p i = logMultiplier p i then uniformBranchPMF β i else 0).trans
      (le_tsum (fun k : β ↦
        if logMultiplier p i = logMultiplier p k then uniformBranchPMF β k else 0) i))

private lemma not_ae_const_stepLogMeasure {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) :
    ¬ ∃ c : ℝ, (id : ℝ → ℝ) =ᵐ[stepLogMeasure p] fun _ ↦ c := by
  rintro ⟨c, hc⟩; rcases hnc with ⟨i₁, i₂, hne⟩
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have heq : ∀ i : β, logMultiplier p i = c := fun i ↦ by
    by_contra hi
    exact (stepLogMeasure_singleton_pos p i).ne' (le_antisymm ((measure_mono fun x hx ↦ by
      simp only [Set.mem_singleton_iff] at hx; simpa [hx] using hi).trans
      (ae_iff.mp hc).le) bot_le)
  exact hne (mul_left_cancel₀ hβ.ne'
    (Real.log_injOn_pos (mul_pos hβ (hp i₁)) (mul_pos hβ (hp i₂)) ((heq i₁).trans (heq i₂).symm)))

private lemma deriv_cgf_lt_of_lt {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q₁ q₂ : ℝ} (hq : q₁ < q₂) :
    deriv (cgf id (stepLogMeasure p)) q₁ < deriv (cgf id (stepLogMeasure p)) q₂ := by
  have hdom : Set.Iio (q₂ + 1) ⊆ integrableExpSet id (stepLogMeasure p) := by
    rw [integrableExpSet_id_stepLogMeasure]; exact Set.subset_univ _
  exact (ProbabilityTheory.strictMonoOn_deriv_cgf_Iio
    (not_ae_const_stepLogMeasure hp hnc) hdom) (hq.trans (lt_add_one q₂)) (lt_add_one q₂) hq

/-- For non-constant positive weights, `q ↦ ((d : ℝ) - α(q)) * ln b` is strictly increasing. -/
theorem strictMono_deriv_cgf_stepLogMeasure {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) :
    StrictMono (fun q : ℝ ↦ ((d : ℝ) - singularityExp b p q) * Real.log b) := fun _ _ hq ↦ by
  simpa only [deriv_cgf_stepLogMeasure hb hcard hp] using deriv_cgf_lt_of_lt hp hnc hq

/-- For non-constant positive weights, `q ↦ α(q)` is strictly antitone. -/
theorem strictAnti_singularityExp {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) : StrictAnti (singularityExp b p) := fun q₁ q₂ hq ↦ by
  have hlt := deriv_cgf_lt_of_lt hp hnc hq
  rw [(hasDerivAt_cgf_stepLogMeasure_log_card hb hp q₁).deriv,
    (hasDerivAt_cgf_stepLogMeasure_log_card hb hp q₂).deriv] at hlt
  exact (mul_lt_mul_iff_left₀ (Real.log_pos hb)).mp (by linarith)

private lemma threshold_eq_escort_avg {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    ((d : ℝ) - singularityExp b p q) * Real.log b =
      ∑ i : β, escortWeight p q i * logMultiplier p i := by
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  rw [sub_mul, show (d : ℝ) * Real.log b = Real.log (Fintype.card β : ℝ) by
      rw [hcard, Real.log_pow], singularityExp_eq_neg_sum_escort, neg_mul, sub_neg_eq_add,
    Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos hb).ne'], ← one_mul (Real.log (Fintype.card β : ℝ)),
    ← sum_escortWeight_eq_one ⟨Classical.arbitrary β, hp _⟩ q, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [logMultiplier_apply, Real.log_mul hβ.ne' (hp i).ne', mul_add]

/-- For non-constant positive weights, `((d : ℝ) - α(q)) * ln b` lies strictly inside
`(c_min, c_max)` for every `q ∈ ℝ`. -/
theorem mem_Ioo_logMultiplier_of_nonconst {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) (q : ℝ) :
    ((d : ℝ) - singularityExp b p q) * Real.log b ∈
      Set.Ioo (Real.log ((Fintype.card β : ℝ) * minPosWeight p))
        (Real.log ((Fintype.card β : ℝ) * maxPosWeight p)) := by
  have hp_ex : ∃ i, 0 < p i := ⟨Classical.arbitrary β, hp _⟩
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : ∀ i : β, 0 < escortWeight p q i := fun i ↦ by
    rw [escortWeight_of_pos (hp i) q]
    exact div_pos (Real.rpow_pos_of_pos (hp i) q) (momentSum_pos hp_ex q)
  have hμ_sum : ∑ i : β, escortWeight p q i = 1 := sum_escortWeight_eq_one hp_ex q
  rcases hnc with ⟨i₁, i₂, hne⟩
  rcases exists_eq_minPosWeight hp_ex with ⟨imin, _, himin_eq⟩
  rcases exists_eq_maxPosWeight hp_ex with ⟨imax, _, himax_eq⟩
  have hlt_w : minPosWeight p < maxPosWeight p := lt_of_le_of_ne
    (minPosWeight_le_maxPosWeight p) fun heq ↦ hne
      ((le_antisymm ((le_maxPosWeight (hp i₁)).trans_eq heq.symm) (minPosWeight_le (hp i₁))).trans
       (le_antisymm ((le_maxPosWeight (hp i₂)).trans_eq heq.symm) (minPosWeight_le (hp i₂))).symm)
  have hmin_pos : 0 < minPosWeight p := minPosWeight_pos hp_ex
  have hc_le : ∀ i : β, Real.log ((Fintype.card β : ℝ) * minPosWeight p) ≤ logMultiplier p i ∧
      logMultiplier p i ≤ Real.log ((Fintype.card β : ℝ) * maxPosWeight p) := fun i ↦
    ⟨Real.log_le_log (mul_pos hβ hmin_pos)
        (mul_le_mul_of_nonneg_left (minPosWeight_le (hp i)) hβ.le),
      Real.log_le_log (mul_pos hβ (hp i))
        (mul_le_mul_of_nonneg_left (le_maxPosWeight (hp i)) hβ.le)⟩
  have hcmin_lt : Real.log ((Fintype.card β : ℝ) * minPosWeight p) < logMultiplier p imax := by
    rw [logMultiplier_apply, himax_eq]
    exact Real.log_lt_log (mul_pos hβ hmin_pos) (mul_lt_mul_of_pos_left hlt_w hβ)
  have hcmax_gt : logMultiplier p imin < Real.log ((Fintype.card β : ℝ) * maxPosWeight p) := by
    rw [logMultiplier_apply, himin_eq]
    exact Real.log_lt_log (mul_pos hβ hmin_pos) (mul_lt_mul_of_pos_left hlt_w hβ)
  rw [threshold_eq_escort_avg hb hcard hp q]; refine ⟨?_, ?_⟩
  · simpa [← Finset.sum_mul, hμ_sum] using Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hc_le i).1 (hμ_pos i).le)
      ⟨imax, Finset.mem_univ imax, mul_lt_mul_of_pos_left hcmin_lt (hμ_pos imax)⟩
  · simpa [← Finset.sum_mul, hμ_sum] using Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hc_le i).2 (hμ_pos i).le)
      ⟨imin, Finset.mem_univ imin, mul_lt_mul_of_pos_left hcmax_gt (hμ_pos imin)⟩

private lemma iidStepMeasure_cylinder_pos (p : β → ℝ) (i : β) (j : ℕ) {E : Set (ℕ → ℝ)}
    (himp : ∀ ω : ℕ → ℝ, ∑ k ∈ Finset.range j, ω k = (j : ℝ) * logMultiplier p i → ω ∈ E) :
    0 < ((iidStepMeasure p) E).toReal := by
  have hsub : (Finset.range j : Set ℕ).pi (fun _ ↦ ({logMultiplier p i} : Set ℝ)) ⊆ E :=
    fun ω hω ↦ himp ω (by
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff] at hω
      rw [Finset.sum_congr rfl fun k hk ↦ hω k (Finset.mem_range.mp hk), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul])
  have hcyl : 0 < (iidStepMeasure p)
      ((Finset.range j : Set ℕ).pi (fun _ ↦ ({logMultiplier p i} : Set ℝ))) := by
    rw [iidStepMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
      Finset.prod_const, Finset.card_range]
    exact pos_iff_ne_zero.mpr (pow_ne_zero j (stepLogMeasure_singleton_pos p i).ne')
  exact ENNReal.toReal_pos (hcyl.trans_le (measure_mono hsub)).ne' (measure_ne_top _ _)

/-- Strict positivity of the finite-`j` upper-tail probability `p_1(exp(j x))` whenever
`x < c_max` and `1 ≤ j` (guarding `Real.log` against `log 0 = 0`). -/
theorem iidStepMeasure_sum_gt_pos {p : β → ℝ} (hp : ∀ i, 0 < p i) {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} (hx : x < Real.log ((Fintype.card β : ℝ) * maxPosWeight p)) :
    0 < ((iidStepMeasure p) {ω | (j : ℝ) * x < ∑ k ∈ Finset.range j, ω k}).toReal := by
  rcases exists_eq_maxPosWeight ⟨Classical.arbitrary β, hp _⟩ with ⟨imax, _, himax_eq⟩
  exact iidStepMeasure_cylinder_pos p imax j fun ω hsum ↦ by
    simpa [Set.mem_ofPred_eq, hsum] using mul_lt_mul_of_pos_left
      (by simpa [logMultiplier_apply, himax_eq] using hx)
      (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < j)

/-- Strict positivity of `pairAvg (logLaw (logMultiplier p) j) (thresholdTest (Real.exp (j x)))`
for `x < c_max` and `1 ≤ j`. -/
theorem pairAvg_thresholdTest_pos {p : β → ℝ} (hp : ∀ i, 0 < p i) {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} (hx : x < Real.log ((Fintype.card β : ℝ) * maxPosWeight p)) :
    0 < pairAvg (logLaw (logMultiplier p) j) (thresholdTest (Real.exp ((j : ℝ) * x))) := by
  rw [pairAvg_thresholdTest_eq_iidStepMeasure]; exact iidStepMeasure_sum_gt_pos hp hj hx

/-- Strict positivity of the finite-`j` lower-tail probability `Pr(∑ < j x)` whenever
`c_min < x` and `1 ≤ j` (guarding `Real.log` against `log 0 = 0`). -/
theorem iidStepMeasure_sum_lt_pos {p : β → ℝ} (hp : ∀ i, 0 < p i) {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} (hx : Real.log ((Fintype.card β : ℝ) * minPosWeight p) < x) :
    0 < ((iidStepMeasure p) {ω | ∑ k ∈ Finset.range j, ω k < (j : ℝ) * x}).toReal := by
  rcases exists_eq_minPosWeight ⟨Classical.arbitrary β, hp _⟩ with ⟨imin, _, himin_eq⟩
  exact iidStepMeasure_cylinder_pos p imin j fun ω hsum ↦ by
    simpa [Set.mem_ofPred_eq, hsum] using mul_lt_mul_of_pos_left
      (by simpa [logMultiplier_apply, himin_eq] using hx)
      (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < j)

private lemma integral_coord_iidStepMeasure_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) :
    (∫ ω : ℕ → ℝ, ω 0 ∂(iidStepMeasure p)) = ((d : ℝ) - singularityExp b p 0) * Real.log b := by
  have hdom : Set.Iio (1 : ℝ) ⊆ integrableExpSet id (stepLogMeasure p) := by
    rw [integrableExpSet_id_stepLogMeasure]; exact Set.subset_univ _
  rw [(identDistrib_iidStepMeasure_id (p := p) 0).integral_eq,
    ← deriv_cgf_zero_eq_integral (X := id) zero_lt_one hdom,
    deriv_cgf_stepLogMeasure hb hcard hp 0]

private lemma integrable_coord_iidStepMeasure (p : β → ℝ) :
    Integrable (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p) :=
  (identDistrib_iidStepMeasure_id (p := p) 0).symm.integrable_iff.mp
    (integrable_stepLogMeasure _ _)

private lemma cramerRate_coord_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    cramerRate (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p)
        (((d : ℝ) - singularityExp b p q) * Real.log b) =
      ENNReal.ofReal (((d : ℝ) - singularitySpectrum b p q) * Real.log b) := by
  rw [(identDistrib_iidStepMeasure_id p 0).cramerRate_eq]
  exact cramerRate_deriv_cgf_eq hb hcard hp q

private lemma exp_cramer_of_subset {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ)
    (m : ℕ) {E F : Set (ℕ → ℝ)} (hsub : E ⊆ F)
    (hchern : (iidStepMeasure p) F ≤ EReal.exp (-((((m : ℝ) + 1 : ℝ) : EReal) *
      (cramerRate (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p)
        (((d : ℝ) - singularityExp b p q) * Real.log b) : EReal)))) :
    ((iidStepMeasure p) E).toReal ≤
      Real.exp (-(((m + 1 : ℕ) : ℝ) * (((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  have hr := mul_nonneg (singularitySpectrum_le_dim hb hcard hp q) (Real.log_pos hb).le
  have hle := (measure_mono hsub).trans hchern
  rw [cramerRate_coord_eq hb hcard hp q, EReal.coe_ennreal_ofReal, max_eq_left hr,
    ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe] at hle
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  simpa only [Nat.cast_add, Nat.cast_one] using hto

/-- **Non-asymptotic Chernoff upper bound** (`0 < q`, peak lobe) for `p_1(exp(j x))`. -/
theorem pairAvg_thresholdTest_le_exp_cramer {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q) {j : ℕ} (hj : 1 ≤ j) :
    pairAvg (logLaw (logMultiplier p) j) (thresholdTest
        (Real.exp ((j : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b)))) ≤
      Real.exp (-((j : ℝ) * (((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  have hx_ge : (∫ ω : ℕ → ℝ, ω 0 ∂(iidStepMeasure p)) ≤
      ((d : ℝ) - singularityExp b p q) * Real.log b := by
    rw [integral_coord_iidStepMeasure_eq hb hcard hp]
    exact (strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc hq).le
  rw [pairAvg_thresholdTest_eq_iidStepMeasure]
  refine exp_cramer_of_subset hb hcard hp q m (fun ω hω ↦ ?_)
    (ProbabilityTheory.prob_empiricalMean_ge_le_exp_cramerRate (iIndepFun_iidStepMeasure p)
      (identDistrib_iidStepMeasure p) (integrable_coord_iidStepMeasure p) m hx_ge)
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hω ⊢
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1), mul_comm]; exact hω.le

private lemma inv_mul_log_le_of_exp {p : ℝ} (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hle : p ≤ Real.exp (-((j : ℝ) * r))) : (j : ℝ)⁻¹ * Real.log p ≤ -r := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  simpa [inv_mul_cancel_left₀ hj_pos.ne'] using mul_le_mul_of_nonneg_left
    ((Real.log_le_log hp hle).trans_eq (Real.log_exp _)) (inv_pos.mpr hj_pos).le
/-- Logarithmic form of the finite-`j` Chernoff upper bound (`0 < q`). -/
theorem inv_mul_log_pairAvg_thresholdTest_le {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ)⁻¹ * Real.log (pairAvg (logLaw (logMultiplier p) j) (thresholdTest
        (Real.exp ((j : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b))))) ≤
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b) :=
  inv_mul_log_le_of_exp
    (pairAvg_thresholdTest_pos hp hj (mem_Ioo_logMultiplier_of_nonconst hb hcard hp hnc q).2) hj
    (pairAvg_thresholdTest_le_exp_cramer hb hcard hp hnc hq hj)
/-- **Non-asymptotic Chernoff upper bound** (`q < 0`, void lobe) for `Pr(∑_{k < j} ω_k < j x)`. -/
theorem iidStepMeasure_sum_lt_le_exp_cramer {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : q < 0) {j : ℕ} (hj : 1 ≤ j) :
    ((iidStepMeasure p) {ω | ∑ k ∈ Finset.range j, ω k <
        (j : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b)}).toReal ≤
      Real.exp (-((j : ℝ) * (((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  have hx_le : ((d : ℝ) - singularityExp b p q) * Real.log b ≤
      ∫ ω : ℕ → ℝ, ω 0 ∂(iidStepMeasure p) := by
    rw [integral_coord_iidStepMeasure_eq hb hcard hp]
    exact (strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc hq).le
  refine exp_cramer_of_subset hb hcard hp q m (fun ω hω ↦ ?_)
    (ProbabilityTheory.prob_empiricalMean_le_le_exp_cramerRate (iIndepFun_iidStepMeasure p)
      (identDistrib_iidStepMeasure p) (integrable_coord_iidStepMeasure p) m hx_le)
  simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at hω ⊢
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1), mul_comm]; exact hω.le
/-- Logarithmic form of the finite-`j` Chernoff lower-tail bound (`q < 0`). -/
theorem inv_mul_log_iidStepMeasure_sum_lt_le {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : q < 0) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ)⁻¹ * Real.log (((iidStepMeasure p) {ω | ∑ k ∈ Finset.range j, ω k <
        (j : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b)}).toReal) ≤
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b) :=
  inv_mul_log_le_of_exp
    (iidStepMeasure_sum_lt_pos hp hj (mem_Ioo_logMultiplier_of_nonconst hb hcard hp hnc q).1) hj
    (iidStepMeasure_sum_lt_le_exp_cramer hb hcard hp hnc hq hj)

private lemma continuous_rate_curve (b : ℝ) (d : ℕ) {p : β → ℝ} (hp : ∀ i, 0 < p i) :
    Continuous (fun q : ℝ ↦ ((d : ℝ) - singularitySpectrum b p q) * Real.log b) := by
  have hp_ex : ∃ i, 0 < p i := ⟨Classical.arbitrary β, hp _⟩
  have hfun : singularitySpectrum b p = fun q ↦ q * singularityExp b p q - massExponent b p q :=
    funext (singularitySpectrum_def b p)
  refine (continuous_const.sub ?_).mul continuous_const; rw [hfun]
  exact (continuous_id.mul (continuous_iff_continuousAt.mpr fun q ↦
    (hasDerivAt_singularityExp b hp_ex q).continuousAt)).sub
    (continuous_iff_continuousAt.mpr fun q ↦ (hasDerivAt_massExponent b hp_ex q).continuousAt)

private lemma tendsto_inv_mul_log_cramer_open {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    {q : ℝ} {G : Set ℝ} (hG : IsOpen G) (E : ℕ → Set (ℕ → ℝ))
    (hE_eq : ∀ n : ℕ, ((iidStepMeasure p).map
        (fun ω : ℕ → ℝ ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) G =
        (iidStepMeasure p) (E n))
    (hE_pos : ∀ n : ℕ, 0 < ((iidStepMeasure p) (E n)).toReal)
    (hE_ub : ∀ n : ℕ, ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p) (E n)).toReal) ≤
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b))
    (hnear : ∀ δ > 0, ∃ q' : ℝ, dist q' q < δ ∧
      ((d : ℝ) - singularityExp b p q') * Real.log b ∈ G) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p) (E n)).toReal))
      atTop (𝓝 (-(((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  let r := ((d : ℝ) - singularitySpectrum b p q) * Real.log b
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp
    (continuous_rate_curve b d hp).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨q', hq'_dist, hq'_mem⟩ := hnear δ hδ
  have hr'_lt : ((d : ℝ) - singularitySpectrum b p q') * Real.log b < r + ε / 2 := by
    have hd := hδ_spec hq'_dist; rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  have hsInf_le := sInf_le (s := cramerRate (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p) '' G)
    ⟨_, hq'_mem, cramerRate_coord_eq hb hcard hp q'⟩
  have hr'_nn := mul_nonneg (singularitySpectrum_le_dim hb hcard hp q') (Real.log_pos hb).le
  have hlim_gt : ((-r - ε : ℝ) : EReal) <
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (((iidStepMeasure p).map
          (fun ω : ℕ → ℝ ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k)) G)) atTop :=
    calc ((-r - ε : ℝ) : EReal) < ((-(r + ε / 2) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
      _ ≤ -((ENNReal.ofReal (((d : ℝ) - singularitySpectrum b p q') * Real.log b) :
            ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hr'_nn, ← EReal.coe_neg]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      _ ≤ -((sInf (cramerRate (fun ω : ℕ → ℝ ↦ ω 0) (iidStepMeasure p) '' G) : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsInf_le)
      _ ≤ _ := ProbabilityTheory.le_liminf_empiricalMean_isOpen
          (iIndepFun_iidStepMeasure p) (identDistrib_iidStepMeasure p) hG
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlim_gt)
  refine ⟨N, fun n hn ↦ ?_⟩; have hlow := hN n hn
  rw [hE_eq n, ENNReal.log_pos_real (ENNReal.toReal_pos_iff.mp (hE_pos n)).1.ne'
    (measure_ne_top _ _), ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlow
  have hlow_real : -r - ε < ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p) (E n)).toReal) := by
    simpa [Measure.real] using hlow
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hE_ub n]⟩

private lemma empAvg_meas (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k) :=
  (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).const_mul _

/-- **Exact Cramér upper-tail (peak lobe) limit** for `0 < q`. -/
theorem tendsto_inv_mul_log_pairAvg_thresholdTest {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (pairAvg (logLaw (logMultiplier p) (n + 1))
        (thresholdTest (Real.exp ((n + 1 : ℝ) *
          (((d : ℝ) - singularityExp b p q) * Real.log b))))))
      atTop (𝓝 (-(((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  let x := ((d : ℝ) - singularityExp b p q) * Real.log b
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | (n + 1 : ℝ) * x < ∑ k ∈ Finset.range (n + 1), ω k}
  have hpos : ∀ n : ℕ, 0 < ((iidStepMeasure p) (E n)).toReal := fun n ↦ by
    simpa only [E, x, Nat.cast_add, Nat.cast_one] using iidStepMeasure_sum_gt_pos hp
      (by omega : 1 ≤ n + 1) (mem_Ioo_logMultiplier_of_nonconst hb hcard hp hnc q).2
  have hub : ∀ n : ℕ, ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p) (E n)).toReal) ≤
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b) := fun n ↦ by
    dsimp only [E, x]; rw [← pairAvg_thresholdTest_eq_iidStepMeasure]
    simpa only [Nat.cast_add, Nat.cast_one] using
      inv_mul_log_pairAvg_thresholdTest_le hb hcard hp hnc hq (by omega : 1 ≤ n + 1)
  have hlim := tendsto_inv_mul_log_cramer_open hb hcard hp (q := q) (G := Set.Ioi x) isOpen_Ioi E
    (fun n ↦ by
      rw [Measure.map_apply (empAvg_meas n) measurableSet_Ioi]; congr 1; ext ω
      simp only [E, Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm])
    hpos hub
    (fun δ hδ ↦ ⟨q + δ / 2, by rw [Real.dist_eq, show q + δ / 2 - q = δ / 2 by ring,
      abs_of_pos (half_pos hδ)]; exact half_lt_self hδ,
      strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc (by linarith)⟩)
  exact hlim.congr fun n ↦ by dsimp only [E, x]; rw [pairAvg_thresholdTest_eq_iidStepMeasure]

/-- **Exact Cramér upper-tail (peak lobe) limit** directly on `cascadePermMeasure` for any
sequence of tree paths `u n : Fin (n + 1) → β`. -/
theorem tendsto_inv_mul_log_cascadePermMeasure_gt {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) (u : (n : ℕ) → Fin (n + 1) → β)
    {q : ℝ} (hq : 0 < q) [MeasurableSpace (Equiv.Perm β)]
    [MeasurableSingletonClass (Equiv.Perm β)] :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log ((cascadePermMeasure β).real
        {ω | Real.exp ((n + 1 : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b)) <
          cascadeDensity p (n + 1) (u n) ω}))
      atTop (𝓝 (-(((d : ℝ) - singularitySpectrum b p q) * Real.log b))) :=
  (tendsto_inv_mul_log_pairAvg_thresholdTest hb hcard hp hnc hq).congr fun n ↦ by
    rw [cascadePermMeasure_real_density_gt hp (n + 1) (u n)]

/-- **Exact Cramér lower-tail (void lobe) limit** for `q < 0`. -/
theorem tendsto_inv_mul_log_iidStepMeasure_lt {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : q < 0) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p)
        {ω | ∑ k ∈ Finset.range (n + 1), ω k <
          (n + 1 : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b)}).toReal))
      atTop (𝓝 (-(((d : ℝ) - singularitySpectrum b p q) * Real.log b))) := by
  let x := ((d : ℝ) - singularityExp b p q) * Real.log b
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | ∑ k ∈ Finset.range (n + 1), ω k < (n + 1 : ℝ) * x}
  have hpos : ∀ n : ℕ, 0 < ((iidStepMeasure p) (E n)).toReal := fun n ↦ by
    simpa only [E, x, Nat.cast_add, Nat.cast_one] using iidStepMeasure_sum_lt_pos hp
      (by omega : 1 ≤ n + 1) (mem_Ioo_logMultiplier_of_nonconst hb hcard hp hnc q).1
  have hub : ∀ n : ℕ, ((n + 1 : ℝ))⁻¹ * Real.log (((iidStepMeasure p) (E n)).toReal) ≤
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b) := fun n ↦ by
    simpa only [E, x, Nat.cast_add, Nat.cast_one] using
      inv_mul_log_iidStepMeasure_sum_lt_le hb hcard hp hnc hq (by omega : 1 ≤ n + 1)
  exact tendsto_inv_mul_log_cramer_open hb hcard hp (q := q) (G := Set.Iio x) isOpen_Iio E
    (fun n ↦ by
      rw [Measure.map_apply (empAvg_meas n) measurableSet_Iio]; congr 1; ext ω
      simp only [E, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm])
    hpos hub
    (fun δ hδ ↦ ⟨q - δ / 2, by rw [Real.dist_eq, show q - δ / 2 - q = -(δ / 2) by ring,
      abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ,
      strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc (by linarith)⟩)

/-- **Exact Cramér lower-tail (void lobe) limit** directly on `cascadePermMeasure` for any
sequence of tree paths `u n : Fin (n + 1) → β`. -/
theorem tendsto_inv_mul_log_cascadePermMeasure_lt {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) (u : (n : ℕ) → Fin (n + 1) → β)
    {q : ℝ} (hq : q < 0) [MeasurableSpace (Equiv.Perm β)]
    [MeasurableSingletonClass (Equiv.Perm β)] :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log ((cascadePermMeasure β).real
        {ω | cascadeDensity p (n + 1) (u n) ω <
          Real.exp ((n + 1 : ℝ) * (((d : ℝ) - singularityExp b p q) * Real.log b))}))
      atTop (𝓝 (-(((d : ℝ) - singularitySpectrum b p q) * Real.log b))) :=
  (tendsto_inv_mul_log_iidStepMeasure_lt hb hcard hp hnc hq).congr fun n ↦ by
    rw [cascadePermMeasure_real_density_lt hp (n + 1) (u n)]

end ChernoffAndCramerLimits

section LegendreLogSlope
variable {β : Type*} [Fintype β] [Nonempty β]

/-- Negated Cramér rate `ldpTailRate p x = -(cramerRate id (stepLogMeasure p) x).toReal`. -/
def ldpTailRate (p : β → ℝ) (x : ℝ) : ℝ := -(cramerRate id (stepLogMeasure p) x).toReal
theorem ldpTailRate_def (p : β → ℝ) (x : ℝ) :
    ldpTailRate p x = -(cramerRate id (stepLogMeasure p) x).toReal := by rw [ldpTailRate]
@[simp] theorem ldpTailRate_apply (p : β → ℝ) (x : ℝ) :
    ldpTailRate p x = -(cramerRate id (stepLogMeasure p) x).toReal := by rw [ldpTailRate]

/-- Explicit value of `ldpTailRate p` at `((d : ℝ) - α(q)) * ln b`. -/
theorem ldpTailRate_eq {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    ldpTailRate p (((d : ℝ) - singularityExp b p q) * Real.log b) =
      -(((d : ℝ) - singularitySpectrum b p q) * Real.log b) := by
  rw [ldpTailRate_def, toReal_cramerRate_deriv_cgf_eq hb hcard hp q]

private lemma continuous_deriv_cgf (b : ℝ) (d : ℕ) {p : β → ℝ} (hp : ∀ i, 0 < p i) :
    Continuous (fun r : ℝ ↦ ((d : ℝ) - singularityExp b p r) * Real.log b) :=
  (continuous_const.sub (continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_singularityExp b ⟨Classical.arbitrary β, hp _⟩ r).continuousAt)).mul
    continuous_const

private lemma cgf_deriv_at_eq_toReal {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    (cramerRate id (stepLogMeasure p) (((d : ℝ) - singularityExp b p q) * Real.log b)).toReal =
      q * (((d : ℝ) - singularityExp b p q) * Real.log b) - cgf id (stepLogMeasure p) q := by
  rw [toReal_cramerRate_deriv_cgf_eq hb hcard hp q, cgf_stepLogMeasure_eq hb hcard hp q,
    singularitySpectrum_def]; ring

private lemma subgradient_cramerRate_le {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i) (t q : ℝ) :
    t * (((d : ℝ) - singularityExp b p q) * Real.log b) - cgf id (stepLogMeasure p) t ≤
      (cramerRate id (stepLogMeasure p)
        (((d : ℝ) - singularityExp b p q) * Real.log b)).toReal := by
  have ht : t ∈ integrableExpSet id (stepLogMeasure p) := by
    rw [integrableExpSet_id_stepLogMeasure]; trivial
  have hle := le_cramerRate_of_mem ht (((d : ℝ) - singularityExp b p q) * Real.log b)
  rw [cramerRate_deriv_cgf_eq hb hcard hp q] at hle
  have hr_nn := mul_nonneg (singularitySpectrum_le_dim hb hcard hp q) (Real.log_pos hb).le
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hr_nn)
  rw [toReal_cramerRate_deriv_cgf_eq hb hcard hp q]
  rcases le_total (t * (((d : ℝ) - singularityExp b p q) * Real.log b) -
      cgf id (stepLogMeasure p) t) 0 with hneg | hpos
  · exact hneg.trans hr_nn
  · rwa [ENNReal.toReal_ofReal hpos] at hto

/-- **Exact Legendre logarithmic slope `-q`** (`\eqref{eq:tailslope}` left): `ldpTailRate p`
has derivative `-q` at `x₀ = ((d : ℝ) - α(q)) * ln b` for every `q ∈ ℝ`. -/
theorem hasDerivAt_ldpTailRate {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) (q : ℝ) :
    HasDerivAt (ldpTailRate p) (-q) (((d : ℝ) - singularityExp b p q) * Real.log b) := by
  let φ : ℝ → ℝ := fun q' ↦ ((d : ℝ) - singularityExp b p q') * Real.log b
  have hφ_mono := strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  refine Filter.mem_of_superset
    (Ioo_mem_nhds (hφ_mono (sub_lt_self q hc)) (hφ_mono (lt_add_of_pos_right q hc)))
    fun x hx ↦ ?_
  obtain ⟨qx, hqx_mem, hqx_eq⟩ := intermediate_value_Ioo (by linarith : q - c ≤ q + c)
    (continuous_deriv_cgf b d hp).continuousOn hx
  have hsub1 : q * x - cgf id (stepLogMeasure p) q ≤
      (cramerRate id (stepLogMeasure p) x).toReal := by
    simpa [φ, hqx_eq] using subgradient_cramerRate_le hb hcard hp q qx
  have hsub2 := subgradient_cramerRate_le hb hcard hp qx q
  have hI0 := cgf_deriv_at_eq_toReal hb hcard hp q
  have hIx : (cramerRate id (stepLogMeasure p) x).toReal =
      qx * x - cgf id (stepLogMeasure p) qx := by
    simpa [φ, hqx_eq] using cgf_deriv_at_eq_toReal hb hcard hp qx
  have h_err : |ldpTailRate p x - ldpTailRate p (φ q) - (x - φ q) * (-q)| ≤
      |(qx - q) * (x - φ q)| := by
    rw [ldpTailRate_def, ldpTailRate_def, show
        -((cramerRate id (stepLogMeasure p) x).toReal) -
        (-((cramerRate id (stepLogMeasure p) (φ q)).toReal)) - (x - φ q) * (-q) =
        -((cramerRate id (stepLogMeasure p) x).toReal -
          (cramerRate id (stepLogMeasure p) (φ q)).toReal - q * (x - φ q)) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    exact (by linarith : _ ≤ (qx - q) * (x - φ q)).trans (le_abs_self _)
  have hqx_abs : |qx - q| ≤ c := abs_le.mpr ⟨by linarith [hqx_mem.1], by linarith [hqx_mem.2]⟩
  simpa [Real.norm_eq_abs, smul_eq_mul, abs_mul, mul_comm c] using
    h_err.trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hqx_abs (abs_nonneg _)))

/-- Macroscopic finite-difference logarithmic slope of the tail rate over `[x₀, x₀ + δ]`. -/
def asympLogSlope (p : β → ℝ) (x₀ δ : ℝ) : ℝ :=
  (ldpTailRate p (x₀ + δ) - ldpTailRate p x₀) / δ
theorem asympLogSlope_def (p : β → ℝ) (x₀ δ : ℝ) :
    asympLogSlope p x₀ δ = (ldpTailRate p (x₀ + δ) - ldpTailRate p x₀) / δ := by
  rw [asympLogSlope]
@[simp] theorem asympLogSlope_apply (p : β → ℝ) (x₀ δ : ℝ) :
    asympLogSlope p x₀ δ = (ldpTailRate p (x₀ + δ) - ldpTailRate p x₀) / δ := by
  rw [asympLogSlope]

private lemma exists_q_of_mem_Ioo {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q x : ℝ}
    (hx_gt : ((d : ℝ) - singularityExp b p q) * Real.log b < x)
    (hx_max : x < Real.log ((Fintype.card β : ℝ) * maxPosWeight p)) :
    ∃ q' : ℝ, q < q' ∧ ((d : ℝ) - singularityExp b p q') * Real.log b = x := by
  have hp_ex : ∃ i, 0 < p i := ⟨Classical.arbitrary β, hp _⟩
  have hβ : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hlim_eq : ((d : ℝ) - (-Real.logb b (maxPosWeight p))) * Real.log b =
      Real.log ((Fintype.card β : ℝ) * maxPosWeight p) := by
    rw [sub_neg_eq_add, add_mul, show (d : ℝ) * Real.log b = Real.log (Fintype.card β : ℝ) by
        rw [hcard, Real.log_pow], Real.logb, div_mul_cancel₀ _ (Real.log_pos hb).ne',
      Real.log_mul hβ.ne' (maxPosWeight_pos hp_ex).ne']
  have hlim_top : Tendsto (fun r : ℝ ↦ ((d : ℝ) - singularityExp b p r) * Real.log b) atTop
      (𝓝 (Real.log ((Fintype.card β : ℝ) * maxPosWeight p))) :=
    hlim_eq ▸ (tendsto_const_nhds.sub (tendsto_singularityExp_atTop b hp_ex)).mul_const _
  obtain ⟨q₂, hq₂_val, hq₂_gt⟩ :=
    ((hlim_top.eventually (Ioi_mem_nhds hx_max)).and (eventually_gt_atTop q)).exists
  obtain ⟨q', _, hq'_eq⟩ := intermediate_value_Ioo hq₂_gt.le
    (continuous_deriv_cgf b d hp).continuousOn ⟨hx_gt, hq₂_val⟩
  exact ⟨q', (strictMono_deriv_cgf_stepLogMeasure hb hcard hp hnc).lt_iff_lt.mp
    (lt_of_lt_of_eq hx_gt hq'_eq.symm), hq'_eq⟩

/-- For small `δ > 0` (`x₀ + δ < c_max`), the finite-`j` finite-difference log-slope converges
as `j → ∞` to `asympLogSlope p x₀ δ`. -/
theorem tendsto_finite_diff_log_tailProb {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_max : ((d : ℝ) - singularityExp b p q) * Real.log b + δ <
      Real.log ((Fintype.card β : ℝ) * maxPosWeight p)) :
    let x₀ := ((d : ℝ) - singularityExp b p q) * Real.log b
    Tendsto (fun n : ℕ ↦ (Real.log (pairAvg (logLaw (logMultiplier p) (n + 1))
        (thresholdTest (Real.exp ((n + 1 : ℝ) * (x₀ + δ))))) -
      Real.log (pairAvg (logLaw (logMultiplier p) (n + 1))
        (thresholdTest (Real.exp ((n + 1 : ℝ) * x₀))))) / ((n + 1 : ℝ) * δ))
      atTop (𝓝 (asympLogSlope p x₀ δ)) := by
  intro x₀
  obtain ⟨q', hqq', hq'_eq⟩ := exists_q_of_mem_Ioo hb hcard hp hnc
    (lt_add_of_pos_right x₀ hδ0) hδ_max
  have h1 := tendsto_inv_mul_log_pairAvg_thresholdTest hb hcard hp hnc (hq.trans hqq')
  have h0 := tendsto_inv_mul_log_pairAvg_thresholdTest hb hcard hp hnc hq
  rw [← ldpTailRate_eq hb hcard hp q', hq'_eq] at h1; rw [← ldpTailRate_eq hb hcard hp q] at h0
  rw [asympLogSlope_def]; refine ((h1.sub h0).div_const δ).congr fun n ↦ ?_
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  dsimp only [x₀]; field_simp [hn0, hδ0.ne']

/-- Macroscopic logarithmic slope limit: as `δ → 0⁺`, `asympLogSlope p x₀ δ → -q`. -/
theorem tendsto_asympLogSlope_nhdsWithin {b : ℝ} (hb : 1 < b) {d : ℕ}
    (hcard : (Fintype.card β : ℝ) = b ^ d) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : β, p i₁ ≠ p i₂) (q : ℝ) :
    Tendsto (asympLogSlope p (((d : ℝ) - singularityExp b p q) * Real.log b))
      (𝓝[>] 0) (𝓝 (-q)) := by
  let x₀ := ((d : ℝ) - singularityExp b p q) * Real.log b
  have hshift : Tendsto (fun δ : ℝ ↦ x₀ + δ) (𝓝[>] 0) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hδ ↦ (lt_add_of_pos_right x₀ hδ).ne')
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (tendsto_const_nhds (x := x₀)).add hid
  exact ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_ldpTailRate hb hcard hp hnc q)).comp
    hshift).congr fun δ ↦ by dsimp only [x₀]; simp [slope_def_field]

/-- **Exact Cramér upper-tail limit on 2D `oneCellProb`**: for base `b ≥ 2`, positive
non-constant weights `p : Fin b × Fin b → ℝ`, and `q > 0`,
`(n + 1)⁻¹ ln p_1(exp((n + 1)(2 - α(q)) ln b)) → -(2 - f(α(q))) ln b`. -/
theorem tendsto_inv_mul_log_oneCellProb (b : ℕ) [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : Fin b × Fin b, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (oneCellProb b p (n + 1)
        (Real.exp ((n + 1 : ℝ) * (((2 : ℕ) - singularityExp b p q) * Real.log b)))))
      atTop (𝓝 (-(((2 : ℕ) - singularitySpectrum b p q) * Real.log b))) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hcard : (Fintype.card (Fin b × Fin b) : ℝ) = (b : ℝ) ^ (2 : ℕ) := by
    simp [Fintype.card_prod]; ring
  have hlog : logMultiplier p = fun i : Fin b × Fin b ↦ Real.log ((b : ℝ) ^ 2 * p i) := by
    ext i; rw [logMultiplier_apply, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine (tendsto_inv_mul_log_pairAvg_thresholdTest hb1 hcard hp hnc hq).congr fun n ↦ ?_
  rw [oneCellProb_eq_logLaw b hp (n + 1) (Real.exp_pos _), hlog]

/-- Finite-difference logarithmic slope limit directly on 2D `oneCellProb`
(`\eqref{eq:tailslope}`): paired with `tendsto_asympLogSlope_nhdsWithin`, yields `-q`. -/
theorem tendsto_finite_diff_log_oneCellProb (b : ℕ) [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i)
    (hnc : ∃ i₁ i₂ : Fin b × Fin b, p i₁ ≠ p i₂) {q : ℝ} (hq : 0 < q)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_max : ((2 : ℕ) - singularityExp b p q) * Real.log b + δ <
      Real.log ((b : ℝ) ^ 2 * maxPosWeight p)) :
    let x₀ := ((2 : ℕ) - singularityExp b p q) * Real.log b
    Tendsto (fun n : ℕ ↦ (Real.log (oneCellProb b p (n + 1)
        (Real.exp ((n + 1 : ℝ) * (x₀ + δ)))) -
      Real.log (oneCellProb b p (n + 1) (Real.exp ((n + 1 : ℝ) * x₀)))) /
        ((n + 1 : ℝ) * δ))
      atTop (𝓝 (asympLogSlope p x₀ δ)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hcard : (Fintype.card (Fin b × Fin b) : ℝ) = (b : ℝ) ^ (2 : ℕ) := by
    simp [Fintype.card_prod]; ring
  have hlog : logMultiplier p = fun i : Fin b × Fin b ↦ Real.log ((b : ℝ) ^ 2 * p i) := by
    ext i; rw [logMultiplier_apply, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hδ_max' : ((2 : ℕ) - singularityExp b p q) * Real.log b + δ <
      Real.log ((Fintype.card (Fin b × Fin b) : ℝ) * maxPosWeight p) := by
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hδ_max
  refine (tendsto_finite_diff_log_tailProb hb1 hcard hp hnc hq hδ0 hδ_max').congr fun n ↦ ?_
  rw [oneCellProb_eq_logLaw b hp (n + 1) (Real.exp_pos _),
    oneCellProb_eq_logLaw b hp (n + 1) (Real.exp_pos _), hlog]
end LegendreLogSlope

section NonVacuityWitness
/-- Concrete 4-branch binary (`b = 2, d = 2`) positive non-constant cascade weight vector
`[1/2, 1/4, 1/8, 1/8]` jointly satisfying every large-deviation scaling hypothesis. -/
def dyadicScaleWeights : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
theorem dyadicScaleWeights_pos (i : Fin 4) : 0 < dyadicScaleWeights i := by
  fin_cases i <;> norm_num [dyadicScaleWeights]
theorem sum_dyadicScaleWeights_eq_one : ∑ i : Fin 4, dyadicScaleWeights i = 1 := by
  simp [Fin.sum_univ_four, dyadicScaleWeights]; norm_num
theorem nonconst_dyadicScaleWeights :
    ∃ i₁ i₂ : Fin 4, dyadicScaleWeights i₁ ≠ dyadicScaleWeights i₂ :=
  ⟨0, 1, by norm_num [dyadicScaleWeights]⟩
theorem hasDerivAt_ldpTailRate_dyadicScaleWeights (q : ℝ) :
    HasDerivAt (ldpTailRate dyadicScaleWeights) (-q)
      (((2 : ℕ) - singularityExp 2 dyadicScaleWeights q) * Real.log 2) :=
  hasDerivAt_ldpTailRate (b := 2) (d := 2) one_lt_two (by norm_num)
    dyadicScaleWeights_pos nonconst_dyadicScaleWeights q
end NonVacuityWitness
end
end Papers.arxiv_2608_24897
end
