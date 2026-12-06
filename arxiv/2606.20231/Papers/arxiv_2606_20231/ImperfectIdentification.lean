module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2606_20231.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Imperfect Rare-Set Identification and Recursive Stability

This module formalizes the protocol-level thermodynamic bookkeeping of imperfect rare-valid set
identification, its coupling to recursive self-modeling convergence, and finite-partition
sufficient conditions for rare-set stability in `arXiv:2606.20231v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.20231».HasConstAmplificationOn` and
  `Papers.«arxiv-2606.20231».constAmplifiedMeasure`: constant-factor Radon–Nikodym amplification
  on a target event and its explicit two-region probability-measure realization.
* `Papers.«arxiv-2606.20231».idealLocalBookkeeping`: ideal local log-likelihood bookkeeping
  `-kB * log α = -kB * log (I_δ + 1)` under conservative constant-factor amplification.
* `Papers.«arxiv-2606.20231».IsErrorResolutionProtocol` and
  `Papers.«arxiv-2606.20231».landauerCost`: nonnegative false-positive error-resolution protocol
  cost on baseline probability masses `[0, 1]` and its baseline-surprisal Landauer instance
  `c(p) = log(1 / p)`.
* `Papers.«arxiv-2606.20231».expectedErrorOverhead`,
  `Papers.«arxiv-2606.20231».expectedImperfectBookkeeping`, and
  `Papers.«arxiv-2606.20231».localImperfectBookkeeping`: genuine measure- and integral-based
  definitions of per-trial false-positive overhead, expected protocol-adjusted bookkeeping, and
  local bookkeeping normalized per unit induced rare-valid mass, together with their closed-form
  evaluations (`expectedErrorOverhead_eq`, `expectedImperfectBookkeeping_eq`,
  `localImperfectBookkeeping_eq`, and Landauer / `rareValidLift` specializations).
* `Papers.«arxiv-2606.20231».rareValidLift_of_twoRegionAmplification` and
  `Papers.«arxiv-2606.20231».controlledErasureOverhead_eq`: general false-negative rare-valid lift
  decomposition and controlled-distribution erasure log-splitting identity.
* `Papers.«arxiv-2606.20231».RareSetStability`,
  `Papers.«arxiv-2606.20231».expectedExcessPenalty`, and
  `Papers.«arxiv-2606.20231».localExcessPenalty`: modulus-of-continuity rare-set stability,
  strict monotonicity of `p * log(1 / p)` on `[0, e⁻¹]`, excess penalty bounds, and convergence
  of local imperfect bookkeeping to `-kB * log (I_δ + 1)` from above.
* `Papers.«arxiv-2606.20231».partitionScoreSet`,
  `Papers.«arxiv-2606.20231».strictBoundaryBand`, and
  `Papers.«arxiv-2606.20231».boundaryBand`: cell-level score-thresholded rare-valid sets,
  finite-partition stability bounds under both strict and non-strict boundary margin moduli,
  polynomial margin corollaries, positive-margin zero-error theorems, and the exact-threshold
  counterexample to the non-strict zero-margin claim.

## Source correspondence

* Section III.B (`sec:theorem2`), perfect and conservative constant-factor amplification,
  Eqs. `eq:conservative_identification` and `eq:imperfect_normalization_condition`, Assumption 3
  (`ass:error_resolution_protocol`), and Theorem 4 (`thm:conditional_imperfect_penalty`,
  Eqs. `eq:DeltaSerr_general`, `eq:imperfect_expected_general`, `eq:imperfect_local_general`,
  `eq:DeltaSerr_baseline_landauer`, and `eq:imperfect_alpha`, `main.tex:560-705`; proof in
  Appendix A.6, `main.tex:1606-1611`).
* Section III.C, Hypothesis 1 (`hyp:rare_set_stability`) and Corollary 1
  (`cor:conditional_entropy_efficiency`, Eqs. `eq:DeltaSerr_k_def`, `eq:DeltaSerr_k_bound`, and
  `eq:Delta_s_err_k_bound`, `main.tex:708-797`; proof in Appendix A.7, `main.tex:1613-1632`).
* Appendix A.8, general false-negative rare-valid lift and controlled-distribution erasure
  protocol (`main.tex:1634-1664`).
* Appendix A.9 (`app:rare_set_stability`), Eqs. `eq:score_uniform_control`,
  `eq:rare_boundary_margin`, and `eq:finite_partition_stability_bound`, positive-margin zero
  false-positive mass, and polynomial margin modulus (`main.tex:1668-1733`).

## Formalization notes

* In Appendix A.9 (`main.tex:1693`, Eq. `eq:rare_boundary_margin`), the boundary band is written
  with a non-strict lower inequality `{C ⊆ R_{δ,η} : 0 ≤ τ - s(C) ≤ t}`, and `main.tex:1722`
  asserts that if no cell in `R_{δ,η}` satisfies `0 < |τ - s(C)| ≤ γ` (`γ > 0`), then
  `m_δ(t) = 0` for `t < γ`. If a valid cell `C ⊆ R_{δ,η}` has exact threshold score `s(C) = τ`
  and positive baseline mass `P₀(C) > 0`, it vacuously satisfies `¬(0 < |τ - s(C)| ≤ γ)` yet
  belongs to the non-strict band `0 ≤ τ - s(C) ≤ t` for every `t ≥ 0`, forcing that band to have
  positive mass (`exists_nonstrict_boundary_band_counterexample`). Because every false-positive
  cell satisfies `s(C) < τ ≤ s_k(C)` (`main.tex:1708`), false-positive cells lie in the strict
  boundary band `0 < τ - s(C) ≤ c * ε_k` (`strictBoundaryBand`), for which both the stability
  bound (`partitionScoreSet_diff_measureReal_le_of_strict_margin`) and the positive-margin
  vanishing statement (`strictBoundaryBand_measureReal_eq_zero_of_margin` and
  `partitionScoreSet_diff_measureReal_eq_zero_of_margin`) hold unconditionally.
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory Set Filter

/-! ### Constant-factor amplification and ideal local bookkeeping -/

section ConstAmplification

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Constant-factor likelihood amplification of a set `S` by a trajectory law `P` relative to a
baseline law `P₀`: `P` is absolutely continuous with respect to `P₀` and its real Radon–Nikodym
derivative `(P.rnDeriv P₀ ω).toReal` equals `α` almost everywhere on `S` under `P₀`. -/
@[nolint defsWithUnderscore]
def HasConstAmplificationOn (P P₀ : Measure Ω) (S : Set Ω) (α : ℝ) : Prop :=
  P ≪ P₀ ∧ ∀ᵐ ω ∂P₀, ω ∈ S → (P.rnDeriv P₀ ω).toReal = α

/-- Unfolding equivalence for `HasConstAmplificationOn`. -/
@[simp]
theorem hasConstAmplificationOn_iff (P P₀ : Measure Ω) (S : Set Ω) (α : ℝ) :
    HasConstAmplificationOn P P₀ S α ↔
      P ≪ P₀ ∧ ∀ᵐ ω ∂P₀, ω ∈ S → (P.rnDeriv P₀ ω).toReal = α := by
  rfl

/-- Constant-factor amplification restricts monotonically to any subset. -/
theorem HasConstAmplificationOn.mono {P P₀ : Measure Ω} {S S' : Set Ω} {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ S' α) (hsub : S ⊆ S') :
    HasConstAmplificationOn P P₀ S α :=
  ⟨hamp.1, hamp.2.mono fun _ hω hm ↦ hω (hsub hm)⟩

/-- For any measurable subset `E ⊆ S` of a region `S` amplified by constant factor `α`, the
induced real measure satisfies `P.real E = α * P₀.real E`. -/
theorem measureReal_eq_mul_of_hasConstAmplificationOn {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {S E : Set Ω} (hE : MeasurableSet E) (hES : E ⊆ S) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ S α) :
    P.real E = α * P₀.real E := by
  have hPE : ∫ ω in E, (P.rnDeriv P₀ ω).toReal ∂P₀ = P.real E := by
    have h1 := Measure.setLIntegral_rnDeriv hamp.1 E
    rw [measureReal_def, ← h1]
    exact integral_toReal (Measure.measurable_rnDeriv P P₀).aemeasurable.restrict
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top P P₀))
  have hcongr : ∫ ω in E, (P.rnDeriv P₀ ω).toReal ∂P₀ = ∫ _ in E, α ∂P₀ :=
    setIntegral_congr_ae hE (hamp.2.mono fun _ hω hm ↦ hω (hES hm))
  rw [← hPE, hcongr, setIntegral_const, smul_eq_mul, mul_comm]

/-- On a measurable set `S` amplified by constant factor `α`, `P.real S = α * P₀.real S`. -/
theorem HasConstAmplificationOn.measureReal_eq {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {S : Set Ω} (hS : MeasurableSet S) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ S α) :
    P.real S = α * P₀.real S :=
  measureReal_eq_mul_of_hasConstAmplificationOn hS Subset.rfl hamp

/-- Normalization bound under conservative identification `V ⊆ V'`: if a probability measure `P`
amplifies `V'` by factor `α`, then `α * (P₀.real V + P₀.real (V' \ V)) ≤ 1`. -/
theorem mul_add_error_le_one_of_hasConstAmplificationOn {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    α * (P₀.real V + P₀.real (V' \ V)) ≤ 1 := by
  have hunion : P₀.real V + P₀.real (V' \ V) = P₀.real V' := by
    rw [← measureReal_union disjoint_sdiff_self_right (hV'.diff hV), union_sdiff_cancel hsub]
  rw [hunion, ← hamp.measureReal_eq hV']
  exact measureReal_le_one

/-- Explicit renormalized measure assigning Radon–Nikodym density `α` on `V'` and complementary
density `(1 - α * P₀.real V') / (1 - P₀.real V')` on `V'ᶜ` relative to `P₀`. -/
@[nolint defsWithUnderscore]
noncomputable def constAmplifiedMeasure (P₀ : Measure Ω) (V' : Set Ω) (α : ℝ) : Measure Ω :=
  P₀.withDensity
    (V'.indicator (fun _ ↦ ENNReal.ofReal α) +
      V'ᶜ.indicator (fun _ ↦ ENNReal.ofReal ((1 - α * P₀.real V') / (1 - P₀.real V'))))

/-- Definitional expansion of `constAmplifiedMeasure`. -/
theorem constAmplifiedMeasure_def (P₀ : Measure Ω) (V' : Set Ω) (α : ℝ) :
    constAmplifiedMeasure P₀ V' α =
      P₀.withDensity
        (V'.indicator (fun _ ↦ ENNReal.ofReal α) +
          V'ᶜ.indicator (fun _ ↦ ENNReal.ofReal ((1 - α * P₀.real V') / (1 - P₀.real V')))) := by
  rfl

/-- When `P₀` is a probability measure, `V'` is measurable with `P₀.real V' < 1`, `0 ≤ α`, and
`α * P₀.real V' ≤ 1`, `constAmplifiedMeasure P₀ V' α` is a probability measure. -/
theorem isProbabilityMeasure_constAmplifiedMeasure {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {V' : Set Ω} (hV' : MeasurableSet V') {α : ℝ} (hα : 0 ≤ α) (hlt : P₀.real V' < 1)
    (hle : α * P₀.real V' ≤ 1) :
    IsProbabilityMeasure (constAmplifiedMeasure P₀ V' α) := by
  refine ⟨?_⟩
  rw [constAmplifiedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set β : ℝ := (1 - α * P₀.real V') / (1 - P₀.real V')
  have h1pos : 0 < 1 - P₀.real V' := sub_pos.2 hlt
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.2 hle) h1pos.le
  simp only [Pi.add_apply]
  rw [lintegral_add_left (measurable_const.indicator hV'), lintegral_indicator_const hV',
    lintegral_indicator_const hV'.compl]
  have hPV' : P₀ V' = ENNReal.ofReal (P₀.real V') := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₀ V')]
  have hPV'c : P₀ V'ᶜ = ENNReal.ofReal (1 - P₀.real V') := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ V'ᶜ), ← measureReal_def,
      measureReal_compl hV', probReal_univ]
  rw [hPV', hPV'c, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
    div_mul_cancel₀ _ h1pos.ne',
    ← ENNReal.ofReal_add (mul_nonneg hα measureReal_nonneg) (sub_nonneg.2 hle),
    add_sub_cancel, ENNReal.ofReal_one]

/-- `constAmplifiedMeasure P₀ V' α` has constant Radon–Nikodym amplification `α` on `V'`. -/
theorem hasConstAmplificationOn_constAmplifiedMeasure {P₀ : Measure Ω} [SigmaFinite P₀]
    {V' : Set Ω} (hV' : MeasurableSet V') {α : ℝ} (hα : 0 ≤ α) :
    HasConstAmplificationOn (constAmplifiedMeasure P₀ V' α) P₀ V' α := by
  rw [hasConstAmplificationOn_iff, constAmplifiedMeasure_def]
  set f : Ω → ENNReal :=
    V'.indicator (fun _ ↦ ENNReal.ofReal α) +
      V'ᶜ.indicator (fun _ ↦ ENNReal.ofReal ((1 - α * P₀.real V') / (1 - P₀.real V')))
  have hf : Measurable f :=
    (measurable_const.indicator hV').add (measurable_const.indicator hV'.compl)
  refine ⟨withDensity_absolutelyContinuous P₀ f, ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity P₀ hf] with ω hω hm
  have hmc : ω ∉ V'ᶜ := fun hc ↦ hc hm
  simp [hω, f, hm, hmc, ENNReal.toReal_ofReal hα]

/-- `constAmplifiedMeasure P₀ V' α` has constant Radon–Nikodym factor
`(1 - α * P₀.real V') / (1 - P₀.real V')` outside `V'`. -/
theorem hasConstAmplificationOn_compl_constAmplifiedMeasure {P₀ : Measure Ω} [SigmaFinite P₀]
    {V' : Set Ω} (hV' : MeasurableSet V') {α : ℝ} (hlt : P₀.real V' < 1)
    (hle : α * P₀.real V' ≤ 1) :
    HasConstAmplificationOn (constAmplifiedMeasure P₀ V' α) P₀ V'ᶜ
      ((1 - α * P₀.real V') / (1 - P₀.real V')) := by
  rw [hasConstAmplificationOn_iff, constAmplifiedMeasure_def]
  set β : ℝ := (1 - α * P₀.real V') / (1 - P₀.real V')
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.2 hle) (sub_pos.2 hlt).le
  set f : Ω → ENNReal :=
    V'.indicator (fun _ ↦ ENNReal.ofReal α) + V'ᶜ.indicator (fun _ ↦ ENNReal.ofReal β)
  have hf : Measurable f :=
    (measurable_const.indicator hV').add (measurable_const.indicator hV'.compl)
  refine ⟨withDensity_absolutelyContinuous P₀ f, ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity P₀ hf] with ω hω hmc
  have hm : ω ∉ V' := hmc
  simp [hω, f, hm, hmc, ENNReal.toReal_ofReal hβ]

/-- Constructive existence of a probability measure realizing constant amplification `α` on `V'`
whenever `0 ≤ α`, `P₀.real V' < 1`, and `α * P₀.real V' ≤ 1`. -/
theorem exists_constAmplifiedMeasure {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {V' : Set Ω}
    (hV' : MeasurableSet V') {α : ℝ} (hα : 0 ≤ α) (hlt : P₀.real V' < 1)
    (hle : α * P₀.real V' ≤ 1) :
    ∃ P : Measure Ω, IsProbabilityMeasure P ∧ HasConstAmplificationOn P P₀ V' α :=
  ⟨constAmplifiedMeasure P₀ V' α,
    isProbabilityMeasure_constAmplifiedMeasure hV' hα hlt hle,
    hasConstAmplificationOn_constAmplifiedMeasure hV' hα⟩

/-- Under conservative constant-factor amplification (`V ⊆ V'` with factor `α` on `V'` and
`0 < P₀.real V`), the rare-valid lift equals `α - 1`. -/
theorem rareValidLift_eq_sub_one_of_hasConstAmplificationOn {P P₀ : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    rareValidLift P P₀ V = α - 1 := by
  rw [rareValidLift_eq_div_sub_one P P₀ hδ.ne',
    measureReal_eq_mul_of_hasConstAmplificationOn hV hsub hamp,
    mul_div_cancel_right₀ α hδ.ne']

/-- Under conservative constant-factor amplification (`V ⊆ V'` with factor `α` on `V'` and
`0 < P₀.real V`), `rareValidLift P P₀ V + 1 = α`. -/
theorem rareValidLift_add_one_eq_of_hasConstAmplificationOn {P P₀ : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    rareValidLift P P₀ V + 1 = α := by
  rw [rareValidLift_eq_sub_one_of_hasConstAmplificationOn hV hsub hδ hamp, sub_add_cancel]

/-- Perfect rare-set identification (`V' = V`): constant amplification `α` on `V` yields
`rareValidLift P P₀ V = α - 1`. -/
theorem rareValidLift_eq_sub_one_of_perfect {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V : Set Ω} (hV : MeasurableSet V) (hδ : 0 < P₀.real V) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V α) :
    rareValidLift P P₀ V = α - 1 :=
  rareValidLift_eq_sub_one_of_hasConstAmplificationOn hV Subset.rfl hδ hamp

/-- Asymptotic limit relation `α_lim = I + 1` when a resolution-indexed family of constant
amplification factors and rare-valid lifts both converge as `δ → 0⁺`. -/
theorem limit_amplification_eq_lift_add_one {P_fam : ℝ → Measure Ω} {P₀ : Measure Ω}
    [∀ δ, IsFiniteMeasure (P_fam δ)] [IsFiniteMeasure P₀] {V_fam : ℝ → Set Ω} {α_fam : ℝ → ℝ}
    {I α_lim : ℝ}
    (hV : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), MeasurableSet (V_fam δ))
    (hδ : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), 0 < P₀.real (V_fam δ))
    (hamp : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      HasConstAmplificationOn (P_fam δ) P₀ (V_fam δ) (α_fam δ))
    (hI : Tendsto (fun δ ↦ rareValidLift (P_fam δ) P₀ (V_fam δ)) (nhdsWithin 0 (Ioi 0)) (nhds I))
    (hα : Tendsto α_fam (nhdsWithin 0 (Ioi 0)) (nhds α_lim)) :
    α_lim = I + 1 := by
  have heq : α_fam =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun δ ↦ rareValidLift (P_fam δ) P₀ (V_fam δ) + 1 := by
    filter_upwards [hV, hδ, hamp] with δ hVδ hδpos hampδ
    exact (rareValidLift_add_one_eq_of_hasConstAmplificationOn hVδ Subset.rfl hδpos hampδ).symm
  exact tendsto_nhds_unique hα ((hI.add tendsto_const_nhds).congr' heq.symm)

/-- Ideal local log-likelihood entropy bookkeeping `-kB * log α` associated with constant
amplification factor `α`. -/
@[nolint defsWithUnderscore]
noncomputable def idealLocalBookkeeping (kB α : ℝ) : ℝ :=
  -kB * Real.log α

/-- Definitional expansion of `idealLocalBookkeeping`. -/
theorem idealLocalBookkeeping_def (kB α : ℝ) :
    idealLocalBookkeeping kB α = -kB * Real.log α := by
  rfl

/-- Under conservative constant-factor amplification, the pointwise local log-likelihood
bookkeeping `-kB * log((dP/dP₀)(ω))` equals `idealLocalBookkeeping kB α` almost everywhere on `V`
under `P₀`. -/
theorem ae_localBookkeeping_eq_ideal {P P₀ : Measure Ω} {V V' : Set Ω} (hsub : V ⊆ V')
    (kB : ℝ) {α : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α) :
    ∀ᵐ ω ∂P₀, ω ∈ V → -kB * Real.log (P.rnDeriv P₀ ω).toReal = idealLocalBookkeeping kB α := by
  filter_upwards [hamp.2] with ω hω hm
  rw [hω (hsub hm), idealLocalBookkeeping_def]

/-- Substitution of `α = rareValidLift P P₀ V + 1` into `idealLocalBookkeeping`. -/
theorem idealLocalBookkeeping_eq_neg_mul_log_lift_add_one {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hsub : V ⊆ V')
    (hδ : 0 < P₀.real V) (kB : ℝ) {α : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α) :
    idealLocalBookkeeping kB α = -kB * Real.log (rareValidLift P P₀ V + 1) := by
  rw [idealLocalBookkeeping_def,
    rareValidLift_add_one_eq_of_hasConstAmplificationOn hV hsub hδ hamp]

end ConstAmplification

/-! ### Conditional imperfect rare-set identification accounting -/

section ImperfectBookkeeping

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nonnegativity condition `c(p) ≥ 0` on baseline false-positive probability masses `p ∈ [0, 1]`
for an error-resolution protocol. -/
@[nolint defsWithUnderscore]
def IsErrorResolutionProtocol (c : ℝ → ℝ) : Prop :=
  ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ c p

/-- Unfolding equivalence for `IsErrorResolutionProtocol`. -/
@[simp]
theorem isErrorResolutionProtocol_iff (c : ℝ → ℝ) :
    IsErrorResolutionProtocol c ↔ ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ c p := by
  rfl

/-- Baseline-surprisal Landauer error-resolution cost `c(p) = log(1 / p)`. -/
@[nolint defsWithUnderscore]
noncomputable def landauerCost (p : ℝ) : ℝ :=
  Real.log (1 / p)

/-- Definitional expansion of `landauerCost`. -/
theorem landauerCost_def (p : ℝ) :
    landauerCost p = Real.log (1 / p) := by
  rfl

/-- Algebraic identity `p * log(1 / p) = Real.negMulLog p` holding for all `p : ℝ` (including
`p = 0`). -/
theorem mul_log_inv_eq_negMulLog (p : ℝ) :
    p * Real.log (1 / p) = Real.negMulLog p := by
  have hdef : Real.negMulLog p = -p * Real.log p := congrFun Real.negMulLog_def p
  rw [hdef, one_div, Real.log_inv, mul_neg, neg_mul]

/-- Product identity `p * landauerCost p = Real.negMulLog p` for all `p : ℝ`. -/
theorem mul_landauerCost_eq_negMulLog (p : ℝ) :
    p * landauerCost p = Real.negMulLog p := by
  rw [landauerCost_def, mul_log_inv_eq_negMulLog]

/-- The baseline-surprisal Landauer cost `c(p) = log(1 / p)` is nonnegative on `[0, 1]`, hence
satisfies `IsErrorResolutionProtocol`. -/
theorem isErrorResolutionProtocol_landauerCost :
    IsErrorResolutionProtocol landauerCost := by
  intro p hp₀ hp₁
  rw [landauerCost_def]
  rcases eq_or_lt_of_le hp₀ with rfl | hpos
  · simp
  · exact Real.log_nonneg (one_le_div hpos |>.2 hp₁)

/-- Expected false-positive protocol overhead per trial `P(V' \ V) * (kB * c(P₀(V' \ V)))` for an
estimated rare-valid set `V'` relative to the true rare-valid set `V`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedErrorOverhead (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω)
    (V V' : Set Ω) : ℝ :=
  P.real (V' \ V) * (kB * c (P₀.real (V' \ V)))

/-- Definitional expansion of `expectedErrorOverhead`. -/
theorem expectedErrorOverhead_def (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) :
    expectedErrorOverhead kB c P P₀ V V' =
      P.real (V' \ V) * (kB * c (P₀.real (V' \ V))) := by
  rfl

/-- Expected protocol-adjusted entropy bookkeeping per trial, integrating the local
log-likelihood bookkeeping `-kB * log((dP/dP₀)(ω))` over `V` under `P` and adding the expected
false-positive error overhead on `V' \ V`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedImperfectBookkeeping (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω)
    (V V' : Set Ω) : ℝ :=
  (∫ ω in V, (-kB * Real.log (P.rnDeriv P₀ ω).toReal) ∂P) +
    expectedErrorOverhead kB c P P₀ V V'

/-- Definitional expansion of `expectedImperfectBookkeeping`. -/
theorem expectedImperfectBookkeeping_def (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω)
    (V V' : Set Ω) :
    expectedImperfectBookkeeping kB c P P₀ V V' =
      (∫ ω in V, (-kB * Real.log (P.rnDeriv P₀ ω).toReal) ∂P) +
        expectedErrorOverhead kB c P P₀ V V' := by
  rfl

/-- Protocol-adjusted local entropy bookkeeping normalized per unit induced rare-valid mass
`P(V)`. -/
@[nolint defsWithUnderscore]
noncomputable def localImperfectBookkeeping (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω)
    (V V' : Set Ω) : ℝ :=
  expectedImperfectBookkeeping kB c P P₀ V V' / P.real V

/-- Definitional expansion of `localImperfectBookkeeping`. -/
theorem localImperfectBookkeeping_def (kB : ℝ) (c : ℝ → ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) :
    localImperfectBookkeeping kB c P P₀ V V' =
      expectedImperfectBookkeeping kB c P P₀ V V' / P.real V := by
  rfl

/-- Under an error-resolution protocol `c` and `0 ≤ kB`, the expected false-positive overhead per
trial is nonnegative. -/
theorem expectedErrorOverhead_nonneg {kB : ℝ} (hkB : 0 ≤ kB) {c : ℝ → ℝ}
    (hc : IsErrorResolutionProtocol c) (P P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (V V' : Set Ω) :
    0 ≤ expectedErrorOverhead kB c P P₀ V V' := by
  rw [expectedErrorOverhead_def]
  exact mul_nonneg measureReal_nonneg
    (mul_nonneg hkB (hc _ measureReal_nonneg measureReal_le_one))

/-- Under constant amplification `α` on `V'`, the expected false-positive overhead per trial
equals `α * kB * P₀.real (V' \ V) * c (P₀.real (V' \ V))`. -/
theorem expectedErrorOverhead_eq (kB : ℝ) (c : ℝ → ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') {α : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α) :
    expectedErrorOverhead kB c P P₀ V V' =
      α * kB * P₀.real (V' \ V) * c (P₀.real (V' \ V)) := by
  rw [expectedErrorOverhead_def,
    measureReal_eq_mul_of_hasConstAmplificationOn (hV'.diff hV) sdiff_subset hamp]
  ring

/-- Under conservative constant-factor amplification (`V ⊆ V'`), the integral of local
log-likelihood bookkeeping over `V` under `P` evaluates to `-α * P₀.real V * kB * log α`. -/
theorem setIntegral_localBookkeeping_eq (kB : ℝ) {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hsub : V ⊆ V') {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    (∫ ω in V, (-kB * Real.log (P.rnDeriv P₀ ω).toReal) ∂P) =
      -α * P₀.real V * kB * Real.log α := by
  have hP₀_ae : ∀ᵐ ω ∂P₀, ω ∈ V → (P.rnDeriv P₀ ω).toReal = α :=
    hamp.2.mono fun _ hω hm ↦ hω (hsub hm)
  have hP_ae : ∀ᵐ ω ∂P, ω ∈ V → (P.rnDeriv P₀ ω).toReal = α :=
    ae_iff.2 (hamp.1 (ae_iff.1 hP₀_ae))
  have hcongr :
      (∫ ω in V, (-kB * Real.log (P.rnDeriv P₀ ω).toReal) ∂P) =
        ∫ _ in V, (-kB * Real.log α) ∂P :=
    setIntegral_congr_ae hV (hP_ae.mono fun _ hω hm ↦ by rw [hω hm])
  rw [hcongr, setIntegral_const, smul_eq_mul,
    measureReal_eq_mul_of_hasConstAmplificationOn hV hsub hamp]
  ring

/-- Expected protocol-adjusted bookkeeping per trial under conservative constant-factor
amplification (`V ⊆ V'`). -/
theorem expectedImperfectBookkeeping_eq (kB : ℝ) (c : ℝ → ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hsub : V ⊆ V') {α : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α) :
    expectedImperfectBookkeeping kB c P P₀ V V' =
      -α * P₀.real V * kB * Real.log α + expectedErrorOverhead kB c P P₀ V V' := by
  rw [expectedImperfectBookkeeping_def, setIntegral_localBookkeeping_eq kB hV hsub hamp]

/-- Expanded expected protocol-adjusted bookkeeping per trial in terms of `P₀.real V` and
`P₀.real (V' \ V)`. -/
theorem expectedImperfectBookkeeping_eq_expanded (kB : ℝ) (c : ℝ → ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    expectedImperfectBookkeeping kB c P P₀ V V' =
      -α * P₀.real V * kB * Real.log α +
        α * kB * P₀.real (V' \ V) * c (P₀.real (V' \ V)) := by
  rw [expectedImperfectBookkeeping_eq kB c hV hsub hamp,
    expectedErrorOverhead_eq kB c hV hV' hamp]

/-- Local protocol-adjusted bookkeeping per unit amplified true rare-valid mass under conservative
constant-factor amplification (`V ⊆ V'`, `0 < P₀.real V`, `0 < α`). -/
theorem localImperfectBookkeeping_eq (kB : ℝ) (c : ℝ → ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ} (hα : 0 < α)
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    localImperfectBookkeeping kB c P P₀ V V' =
      -kB * Real.log α + (P₀.real (V' \ V) / P₀.real V) * kB * c (P₀.real (V' \ V)) := by
  rw [localImperfectBookkeeping_def,
    expectedImperfectBookkeeping_eq_expanded kB c hV hV' hsub hamp,
    measureReal_eq_mul_of_hasConstAmplificationOn hV hsub hamp]
  have hδ' : P₀.real V ≠ 0 := hδ.ne'
  have hα' : α ≠ 0 := hα.ne'
  field_simp

/-- Under an error-resolution protocol `c` and `0 ≤ kB`, local imperfect bookkeeping is bounded
below by `idealLocalBookkeeping kB α`. -/
theorem idealLocalBookkeeping_le_localImperfectBookkeeping {kB : ℝ} (hkB : 0 ≤ kB) {c : ℝ → ℝ}
    (hc : IsErrorResolutionProtocol c) {P P₀ : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ} (hα : 0 < α)
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    idealLocalBookkeeping kB α ≤ localImperfectBookkeeping kB c P P₀ V V' := by
  rw [idealLocalBookkeeping_def, localImperfectBookkeeping_eq kB c hV hV' hsub hδ hα hamp]
  have hpen : 0 ≤ (P₀.real (V' \ V) / P₀.real V) * kB * c (P₀.real (V' \ V)) :=
    mul_nonneg (mul_nonneg (div_nonneg measureReal_nonneg hδ.le) hkB)
      (hc _ measureReal_nonneg measureReal_le_one)
  linarith

/-- Baseline-surprisal Landauer specialization of expected false-positive overhead per trial. -/
theorem expectedErrorOverhead_landauer_eq (kB : ℝ) {P P₀ : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    {α : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α) :
    expectedErrorOverhead kB landauerCost P P₀ V V' =
      α * kB * P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) := by
  rw [expectedErrorOverhead_eq kB landauerCost hV hV' hamp, landauerCost_def]

/-- Baseline-surprisal Landauer specialization of local imperfect bookkeeping in terms of `α`. -/
theorem localImperfectBookkeeping_landauer_eq (kB : ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ} (hα : 0 < α)
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    localImperfectBookkeeping kB landauerCost P P₀ V V' =
      -kB * Real.log α +
        (P₀.real (V' \ V) / P₀.real V) * kB * Real.log (1 / P₀.real (V' \ V)) := by
  rw [localImperfectBookkeeping_eq kB landauerCost hV hV' hsub hδ hα hamp, landauerCost_def]

/-- Baseline-surprisal Landauer local bookkeeping expressed in terms of `rareValidLift P P₀ V`. -/
theorem localImperfectBookkeeping_landauer_eq_lift (kB : ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ} (hα : 0 < α)
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    localImperfectBookkeeping kB landauerCost P P₀ V V' =
      -kB * Real.log (rareValidLift P P₀ V + 1) +
        (P₀.real (V' \ V) / P₀.real V) * kB * Real.log (1 / P₀.real (V' \ V)) := by
  rw [localImperfectBookkeeping_landauer_eq kB hV hV' hsub hδ hα hamp,
    rareValidLift_add_one_eq_of_hasConstAmplificationOn hV hsub hδ hamp]

/-- Baseline-surprisal Landauer expected bookkeeping expressed in terms of
`rareValidLift P P₀ V`. -/
theorem expectedImperfectBookkeeping_landauer_eq_lift (kB : ℝ) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α : ℝ}
    (hamp : HasConstAmplificationOn P P₀ V' α) :
    expectedImperfectBookkeeping kB landauerCost P P₀ V V' =
      -(rareValidLift P P₀ V + 1) * P₀.real V * kB * Real.log (rareValidLift P P₀ V + 1) +
        (rareValidLift P P₀ V + 1) * kB * P₀.real (V' \ V) *
          Real.log (1 / P₀.real (V' \ V)) := by
  rw [expectedImperfectBookkeeping_eq_expanded kB landauerCost hV hV' hsub hamp, landauerCost_def,
    rareValidLift_add_one_eq_of_hasConstAmplificationOn hV hsub hδ hamp]

end ImperfectBookkeeping

/-! ### General false-negative lift and controlled-distribution erasure -/

section ProtocolQualifications

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalization identity for two-region likelihood control: if a probability measure `P` has
density `α` on `V'` and density `β` on `V'ᶜ` relative to `P₀` with
`P₀.real (V ∩ V') + P₀.real (V' \ V) < 1`, then
`β = (1 - α * (P₀.real (V ∩ V') + P₀.real (V' \ V))) /
  (1 - P₀.real (V ∩ V') - P₀.real (V' \ V))`. -/
theorem compl_factor_eq_of_twoRegionAmplification {P P₀ : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    {α β : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α)
    (hcompl : HasConstAmplificationOn P P₀ V'ᶜ β)
    (hlt : P₀.real (V ∩ V') + P₀.real (V' \ V) < 1) :
    β = (1 - α * (P₀.real (V ∩ V') + P₀.real (V' \ V))) /
      (1 - P₀.real (V ∩ V') - P₀.real (V' \ V)) := by
  have hV'_decomp : P₀.real V' = P₀.real (V ∩ V') + P₀.real (V' \ V) := by
    have hset : (V ∩ V') ∪ (V' \ V) = V' := by
      ext ω
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint (V ∩ V') (V' \ V) :=
      disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
    rw [← hset, measureReal_union hdisj (hV'.diff hV)]
    simp [hset]
  have hV'c : P₀.real V'ᶜ = 1 - P₀.real (V ∩ V') - P₀.real (V' \ V) := by
    rw [measureReal_compl hV', probReal_univ, hV'_decomp]
    ring
  have hP_sum : P.real V' + P.real V'ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hV'.compl, union_compl_self, probReal_univ]
  rw [hamp.measureReal_eq hV', hcompl.measureReal_eq hV'.compl, hV'_decomp, hV'c] at hP_sum
  have hden : 1 - P₀.real (V ∩ V') - P₀.real (V' \ V) ≠ 0 := by linarith
  rw [eq_div_iff hden]
  linarith

/-- Induced rare-valid probability mass `P(V) = α * t + β * (P₀(V) - t)` when false negatives are
allowed (`t = P₀(V ∩ V')`), under density `α` on `V'` and `β` on `V'ᶜ`. -/
theorem measureReal_eq_of_twoRegionAmplification {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    {α β : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α)
    (hcompl : HasConstAmplificationOn P P₀ V'ᶜ β) :
    P.real V = α * P₀.real (V ∩ V') + β * (P₀.real V - P₀.real (V ∩ V')) := by
  have hV_set : (V ∩ V') ∪ (V \ V') = V := inter_union_sdiff V V'
  have hdisj : Disjoint (V ∩ V') (V \ V') := disjoint_inf_sdiff
  have hPV : P.real V = P.real (V ∩ V') + P.real (V \ V') := by
    rw [← hV_set, measureReal_union hdisj (hV.diff hV')]
    simp [hV_set]
  have hP₀V : P₀.real V = P₀.real (V ∩ V') + P₀.real (V \ V') := by
    rw [← hV_set, measureReal_union hdisj (hV.diff hV')]
    simp [hV_set]
  have hdiff : P₀.real (V \ V') = P₀.real V - P₀.real (V ∩ V') := by linarith
  have h1 : P.real (V ∩ V') = α * P₀.real (V ∩ V') :=
    measureReal_eq_mul_of_hasConstAmplificationOn (hV.inter hV') inter_subset_right hamp
  have h2 : P.real (V \ V') = β * P₀.real (V \ V') :=
    measureReal_eq_mul_of_hasConstAmplificationOn (hV.diff hV') (fun _ h ↦ h.2) hcompl
  rw [hPV, h1, h2, hdiff]

/-- General rare-valid lift `I_δ = (α * t + β * (δ - t) - δ) / δ` in the presence of false
negatives (`t = P₀(V ∩ V')`, `δ = P₀(V)`). -/
theorem rareValidLift_of_twoRegionAmplification {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    {α β : ℝ} (hamp : HasConstAmplificationOn P P₀ V' α)
    (hcompl : HasConstAmplificationOn P P₀ V'ᶜ β) :
    rareValidLift P P₀ V =
      (α * P₀.real (V ∩ V') + β * (P₀.real V - P₀.real (V ∩ V')) - P₀.real V) / P₀.real V := by
  rw [rareValidLift_def, measureReal_eq_of_twoRegionAmplification hV hV' hamp hcompl]

/-- General false-negative rare-valid lift for `constAmplifiedMeasure P₀ V' α` with explicit
renormalization factor `β = (1 - α * (t + f)) / (1 - t - f)`. -/
theorem rareValidLift_constAmplifiedMeasure_eq {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {V V' : Set Ω} (hV : MeasurableSet V) (hV' : MeasurableSet V')
    {α : ℝ} (hα : 0 ≤ α) (hlt : P₀.real (V ∩ V') + P₀.real (V' \ V) < 1)
    (hle : α * (P₀.real (V ∩ V') + P₀.real (V' \ V)) ≤ 1) :
    rareValidLift (constAmplifiedMeasure P₀ V' α) P₀ V =
      (α * P₀.real (V ∩ V') +
          ((1 - α * (P₀.real (V ∩ V') + P₀.real (V' \ V))) /
            (1 - P₀.real (V ∩ V') - P₀.real (V' \ V))) *
            (P₀.real V - P₀.real (V ∩ V')) - P₀.real V) / P₀.real V := by
  have hV'_eq : P₀.real V' = P₀.real (V ∩ V') + P₀.real (V' \ V) := by
    have hset : (V ∩ V') ∪ (V' \ V) = V' := by
      ext ω
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint (V ∩ V') (V' \ V) :=
      disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
    rw [← hset, measureReal_union hdisj (hV'.diff hV)]
    simp [hset]
  have hlt' : P₀.real V' < 1 := by linarith
  have hle' : α * P₀.real V' ≤ 1 := by rwa [hV'_eq]
  have _ : IsProbabilityMeasure (constAmplifiedMeasure P₀ V' α) :=
    isProbabilityMeasure_constAmplifiedMeasure hV' hα hlt' hle'
  have hamp := hasConstAmplificationOn_constAmplifiedMeasure (P₀ := P₀) hV' hα
  have hcompl := hasConstAmplificationOn_compl_constAmplifiedMeasure (P₀ := P₀) hV' hlt' hle'
  rw [rareValidLift_of_twoRegionAmplification hV hV' hamp hcompl,
    compl_factor_eq_of_twoRegionAmplification hV hV' hamp hcompl hlt]

/-- Controlled-distribution Landauer erasure decomposition: charging false positives according to
their amplified mass `α * p_err` splits into baseline Landauer cost minus `log α`. -/
theorem controlledErasureOverhead_eq (kB : ℝ) {α p_err : ℝ} (hα : 0 < α) (hp : 0 < p_err) :
    α * kB * p_err * Real.log (1 / (α * p_err)) =
      α * kB * p_err * (Real.log (1 / p_err) - Real.log α) := by
  have hdiv : 1 / (α * p_err) = (1 / p_err) / α := by
    rw [div_div, mul_comm]
  rw [hdiv, Real.log_div (one_div_pos.2 hp).ne' hα.ne']

/-- When `0 < α`, `0 < p_err`, `α * p_err < 1`, and `0 < kB`, the controlled-distribution erasure
overhead is strictly positive. -/
theorem controlledErasureOverhead_pos {kB α p_err : ℝ} (hkB : 0 < kB) (hα : 0 < α)
    (hp : 0 < p_err) (hlt : α * p_err < 1) :
    0 < α * kB * p_err * Real.log (1 / (α * p_err)) := by
  have hmul : 0 < α * p_err := mul_pos hα hp
  have hlog : 0 < Real.log (1 / (α * p_err)) :=
    Real.log_pos ((one_lt_div hmul).2 hlt)
  positivity

end ProtocolQualifications

/-! ### Recursive self-modeling resolution and entropy efficiency -/

section RecursiveEfficiency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rare-set stability under recursive model convergence: a modulus `ρ_δ` tending to `0` at `0⁺`
uniformly bounds the false-positive baseline mass `P₀.real (V_k k \ V) ≤ ρ_δ (ε k)`. -/
@[nolint defsWithUnderscore]
def RareSetStability (P₀ : Measure Ω) (V : Set Ω) (V_k : ℕ → Set Ω) (ρ_δ : ℝ → ℝ)
    (ε : ℕ → ℝ) : Prop :=
  Tendsto ρ_δ (nhdsWithin 0 (Ici 0)) (nhds 0) ∧ ∀ k, P₀.real (V_k k \ V) ≤ ρ_δ (ε k)

/-- Unfolding equivalence for `RareSetStability`. -/
@[simp]
theorem rareSetStability_iff (P₀ : Measure Ω) (V : Set Ω) (V_k : ℕ → Set Ω) (ρ_δ : ℝ → ℝ)
    (ε : ℕ → ℝ) :
    RareSetStability P₀ V V_k ρ_δ ε ↔
      Tendsto ρ_δ (nhdsWithin 0 (Ici 0)) (nhds 0) ∧ ∀ k, P₀.real (V_k k \ V) ≤ ρ_δ (ε k) := by
  rfl

/-- Strict monotonicity of `Real.negMulLog` (`p ↦ p * log(1 / p)`) on `[0, e⁻¹]`. -/
theorem strictMonoOn_negMulLog_Icc :
    StrictMonoOn Real.negMulLog (Icc 0 (Real.exp (-1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [Real.deriv_negMulLog hx.1.ne']
  have hlog : Real.log x < -1 := (Real.log_lt_iff_lt_exp hx.1).2 hx.2
  linarith

private theorem mul_log_inv_le_of_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ Real.exp (-1)) :
    p * Real.log (1 / p) ≤ q * Real.log (1 / q) := by
  rw [mul_log_inv_eq_negMulLog, mul_log_inv_eq_negMulLog]
  exact strictMonoOn_negMulLog_Icc.monotoneOn ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq

/-- Expected excess bookkeeping penalty over the ideal rare-valid log-likelihood term,
`expectedImperfectBookkeeping kB landauerCost P P₀ V V' +
  (rareValidLift P P₀ V + 1) * P₀.real V * kB * log(rareValidLift P P₀ V + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def expectedExcessPenalty (kB : ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) : ℝ :=
  expectedImperfectBookkeeping kB landauerCost P P₀ V V' +
    (rareValidLift P P₀ V + 1) * P₀.real V * kB * Real.log (rareValidLift P P₀ V + 1)

/-- Definitional expansion of `expectedExcessPenalty`. -/
theorem expectedExcessPenalty_def (kB : ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) :
    expectedExcessPenalty kB P P₀ V V' =
      expectedImperfectBookkeeping kB landauerCost P P₀ V V' +
        (rareValidLift P P₀ V + 1) * P₀.real V * kB * Real.log (rareValidLift P P₀ V + 1) := by
  rfl

/-- Local excess bookkeeping penalty per unit amplified rare-valid mass over the ideal local term,
`localImperfectBookkeeping kB landauerCost P P₀ V V' +
  kB * log(rareValidLift P P₀ V + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def localExcessPenalty (kB : ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) : ℝ :=
  localImperfectBookkeeping kB landauerCost P P₀ V V' +
    kB * Real.log (rareValidLift P P₀ V + 1)

/-- Definitional expansion of `localExcessPenalty`. -/
theorem localExcessPenalty_def (kB : ℝ) (P P₀ : Measure Ω) (V V' : Set Ω) :
    localExcessPenalty kB P P₀ V V' =
      localImperfectBookkeeping kB landauerCost P P₀ V V' +
        kB * Real.log (rareValidLift P P₀ V + 1) := by
  rfl

/-- Closed-form identity and modulus upper/lower bounds for the expected excess bookkeeping
penalty under baseline-surprisal Landauer accounting when `P₀.real (V' \ V) ≤ ρ ≤ e⁻¹`. -/
theorem expectedExcessPenalty_bounds {kB : ℝ} (hkB : 0 ≤ kB) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α ρ : ℝ} (hα : 0 ≤ α)
    (hamp : HasConstAmplificationOn P P₀ V' α) (herr : P₀.real (V' \ V) ≤ ρ)
    (hρ : ρ ≤ Real.exp (-1)) :
    0 ≤ expectedExcessPenalty kB P P₀ V V' ∧
      expectedExcessPenalty kB P P₀ V V' =
        (rareValidLift P P₀ V + 1) * kB * P₀.real (V' \ V) *
          Real.log (1 / P₀.real (V' \ V)) ∧
      expectedExcessPenalty kB P P₀ V V' ≤
        (rareValidLift P P₀ V + 1) * kB * ρ * Real.log (1 / ρ) := by
  have hlift : rareValidLift P P₀ V + 1 = α :=
    rareValidLift_add_one_eq_of_hasConstAmplificationOn hV hsub hδ hamp
  have hexp_eq :
      expectedExcessPenalty kB P P₀ V V' =
        (rareValidLift P P₀ V + 1) * kB * P₀.real (V' \ V) *
          Real.log (1 / P₀.real (V' \ V)) := by
    rw [expectedExcessPenalty_def,
      expectedImperfectBookkeeping_landauer_eq_lift kB hV hV' hsub hδ hamp]
    ring
  have hp_le_one : P₀.real (V' \ V) ≤ 1 := measureReal_le_one
  have hp_nonneg : 0 ≤ P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) := by
    rw [mul_log_inv_eq_negMulLog]
    exact Real.negMulLog_nonneg measureReal_nonneg hp_le_one
  have hcoeff : 0 ≤ (rareValidLift P P₀ V + 1) * kB := by
    rw [hlift]
    exact mul_nonneg hα hkB
  have hmono : P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) ≤ ρ * Real.log (1 / ρ) :=
    mul_log_inv_le_of_le measureReal_nonneg herr hρ
  refine ⟨?_, hexp_eq, ?_⟩
  · rw [hexp_eq, mul_assoc]
    exact mul_nonneg hcoeff hp_nonneg
  · rw [hexp_eq, mul_assoc, mul_assoc ((rareValidLift P P₀ V + 1) * kB)]
    exact mul_le_mul_of_nonneg_left hmono hcoeff

/-- Closed-form identity and modulus upper/lower bounds for the local excess bookkeeping penalty
per unit amplified rare-valid mass when `P₀.real (V' \ V) ≤ ρ ≤ e⁻¹`. -/
theorem localExcessPenalty_bounds {kB : ℝ} (hkB : 0 ≤ kB) {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V V' : Set Ω} (hV : MeasurableSet V)
    (hV' : MeasurableSet V') (hsub : V ⊆ V') (hδ : 0 < P₀.real V) {α ρ : ℝ} (hα : 0 < α)
    (hamp : HasConstAmplificationOn P P₀ V' α) (herr : P₀.real (V' \ V) ≤ ρ)
    (hρ : ρ ≤ Real.exp (-1)) :
    0 ≤ localExcessPenalty kB P P₀ V V' ∧
      localExcessPenalty kB P P₀ V V' =
        (kB / P₀.real V) * P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) ∧
      localExcessPenalty kB P P₀ V V' ≤ (kB / P₀.real V) * ρ * Real.log (1 / ρ) := by
  have hloc_eq :
      localExcessPenalty kB P P₀ V V' =
        (kB / P₀.real V) * P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) := by
    rw [localExcessPenalty_def,
      localImperfectBookkeeping_landauer_eq_lift kB hV hV' hsub hδ hα hamp]
    ring
  have hp_nonneg : 0 ≤ P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) := by
    rw [mul_log_inv_eq_negMulLog]
    exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hcoeff : 0 ≤ kB / P₀.real V := div_nonneg hkB hδ.le
  have hmono : P₀.real (V' \ V) * Real.log (1 / P₀.real (V' \ V)) ≤ ρ * Real.log (1 / ρ) :=
    mul_log_inv_le_of_le measureReal_nonneg herr hρ
  refine ⟨?_, hloc_eq, ?_⟩
  · rw [hloc_eq, mul_assoc]
    exact mul_nonneg hcoeff hp_nonneg
  · rw [hloc_eq, mul_assoc, mul_assoc (kB / P₀.real V)]
    exact mul_le_mul_of_nonneg_left hmono hcoeff

/-- Under `RareSetStability` and `ε k → 0` with `0 ≤ ε k`, the false-positive baseline mass
`P₀.real (V_k k \ V)` converges to `0` as `k → ∞`. -/
theorem tendsto_falsePositiveMass_zero {P₀ : Measure Ω} {V : Set Ω} {V_k : ℕ → Set Ω}
    {ρ_δ : ℝ → ℝ} {ε : ℕ → ℝ} (hstab : RareSetStability P₀ V V_k ρ_δ ε)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_lim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ P₀.real (V_k k \ V)) atTop (nhds 0) := by
  have hε_within : Tendsto ε atTop (nhdsWithin 0 (Ici 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hε_lim, Eventually.of_forall hε_nn⟩
  have hρ_lim : Tendsto (fun k ↦ ρ_δ (ε k)) atTop (nhds 0) := hstab.1.comp hε_within
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hstab.2 hρ_lim

/-- Under `RareSetStability` and `ε k → 0` (`0 ≤ ε k`), both the expected false-positive overhead
and the expected excess bookkeeping penalty converge to `0` as `k → ∞`. -/
theorem tendsto_expectedExcessPenalty_zero (kB : ℝ) {P_k : ℕ → Measure Ω} {P₀ : Measure Ω}
    [∀ k, IsProbabilityMeasure (P_k k)] [IsProbabilityMeasure P₀] {V : Set Ω}
    {V_k : ℕ → Set Ω} (hV : MeasurableSet V) (hVk : ∀ k, MeasurableSet (V_k k))
    (hsub : ∀ k, V ⊆ V_k k) (hδ : 0 < P₀.real V) {α : ℝ}
    (hamp : ∀ k, HasConstAmplificationOn (P_k k) P₀ (V_k k) α) {ρ_δ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hstab : RareSetStability P₀ V V_k ρ_δ ε) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ expectedErrorOverhead kB landauerCost (P_k k) P₀ V (V_k k))
        atTop (nhds 0) ∧
      Tendsto (fun k ↦ expectedExcessPenalty kB (P_k k) P₀ V (V_k k)) atTop (nhds 0) := by
  have hp_lim := tendsto_falsePositiveMass_zero hstab hε_nn hε_lim
  have hnml_lim :
      Tendsto (fun k ↦ Real.negMulLog (P₀.real (V_k k \ V))) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      (Real.continuous_negMulLog.tendsto 0).comp hp_lim
  have hoverhead_lim :
      Tendsto (fun k ↦ (α * kB) * Real.negMulLog (P₀.real (V_k k \ V))) atTop (nhds 0) := by
    simpa using hnml_lim.const_mul (α * kB)
  have hoverhead_eq :
      (fun k ↦ expectedErrorOverhead kB landauerCost (P_k k) P₀ V (V_k k)) =
        fun k ↦ (α * kB) * Real.negMulLog (P₀.real (V_k k \ V)) := by
    ext k
    rw [expectedErrorOverhead_landauer_eq kB hV (hVk k) (hamp k), mul_assoc,
      mul_log_inv_eq_negMulLog]
  have hexcess_eq :
      (fun k ↦ expectedExcessPenalty kB (P_k k) P₀ V (V_k k)) =
        fun k ↦ (α * kB) * Real.negMulLog (P₀.real (V_k k \ V)) := by
    ext k
    rw [expectedExcessPenalty_def,
      expectedImperfectBookkeeping_landauer_eq_lift kB hV (hVk k) (hsub k) hδ (hamp k),
      rareValidLift_add_one_eq_of_hasConstAmplificationOn hV (hsub k) hδ (hamp k),
      ← mul_log_inv_eq_negMulLog]
    ring
  rw [hoverhead_eq, hexcess_eq]
  exact ⟨hoverhead_lim, hoverhead_lim⟩

/-- Under `RareSetStability` and `ε k → 0` (`0 ≤ ε k`), the local excess penalty converges to `0`
and `localImperfectBookkeeping` converges to the ideal local value `-kB * log α` (equivalently
`-kB * log(I_δ + 1)`) from above. -/
theorem tendsto_localImperfectBookkeeping_from_above {kB : ℝ} (hkB : 0 ≤ kB)
    {P_k : ℕ → Measure Ω} {P₀ : Measure Ω} [∀ k, IsProbabilityMeasure (P_k k)]
    [IsProbabilityMeasure P₀] {V : Set Ω} {V_k : ℕ → Set Ω} (hV : MeasurableSet V)
    (hVk : ∀ k, MeasurableSet (V_k k)) (hsub : ∀ k, V ⊆ V_k k) (hδ : 0 < P₀.real V) {α : ℝ}
    (hα : 0 < α) (hamp : ∀ k, HasConstAmplificationOn (P_k k) P₀ (V_k k) α) {ρ_δ : ℝ → ℝ}
    {ε : ℕ → ℝ} (hstab : RareSetStability P₀ V V_k ρ_δ ε) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_lim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ localExcessPenalty kB (P_k k) P₀ V (V_k k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ localImperfectBookkeeping kB landauerCost (P_k k) P₀ V (V_k k))
        atTop (nhdsWithin (-kB * Real.log α) (Ici (-kB * Real.log α))) := by
  have hp_lim := tendsto_falsePositiveMass_zero hstab hε_nn hε_lim
  have hnml_lim :
      Tendsto (fun k ↦ Real.negMulLog (P₀.real (V_k k \ V))) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.negMulLog_zero] using
      (Real.continuous_negMulLog.tendsto 0).comp hp_lim
  have hpen_lim :
      Tendsto (fun k ↦ (kB / P₀.real V) * Real.negMulLog (P₀.real (V_k k \ V)))
        atTop (nhds 0) := by
    simpa using hnml_lim.const_mul (kB / P₀.real V)
  have hloc_pen_eq :
      (fun k ↦ localExcessPenalty kB (P_k k) P₀ V (V_k k)) =
        fun k ↦ (kB / P₀.real V) * Real.negMulLog (P₀.real (V_k k \ V)) := by
    ext k
    rw [localExcessPenalty_def,
      localImperfectBookkeeping_landauer_eq_lift kB hV (hVk k) (hsub k) hδ hα (hamp k),
      rareValidLift_add_one_eq_of_hasConstAmplificationOn hV (hsub k) hδ (hamp k),
      ← mul_log_inv_eq_negMulLog]
    ring
  refine ⟨hloc_pen_eq ▸ hpen_lim, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ?_⟩⟩
  · have hloc_eq :
        (fun k ↦ localImperfectBookkeeping kB landauerCost (P_k k) P₀ V (V_k k)) =
          fun k ↦ -kB * Real.log α +
            (kB / P₀.real V) * Real.negMulLog (P₀.real (V_k k \ V)) := by
      ext k
      rw [localImperfectBookkeeping_landauer_eq kB hV (hVk k) (hsub k) hδ hα (hamp k),
        ← mul_log_inv_eq_negMulLog]
      ring
    rw [hloc_eq]
    simpa using tendsto_const_nhds.add hpen_lim
  · intro k
    simp only [mem_Ici]
    have hle := idealLocalBookkeeping_le_localImperfectBookkeeping hkB
      isErrorResolutionProtocol_landauerCost hV (hVk k) (hsub k) hδ hα (hamp k)
    rwa [idealLocalBookkeeping_def] at hle

end RecursiveEfficiency

/-! ### Finite-partition sufficient conditions for rare-set stability and boundary erratum -/

section PartitionStability

variable {Ω : Type*}

/-- Finite-resolution rare-valid set `⋃_{C ∈ P_η : C ⊆ R, τ ≤ s(C)} C` selected by a cell-level
validity score `s` above threshold `τ` within a rare-tail region `R`. -/
@[nolint defsWithUnderscore]
def partitionScoreSet (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) (s : Set Ω → ℝ)
    (τ : ℝ) : Set Ω :=
  ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ τ ≤ s C), C

/-- Definitional expansion of `partitionScoreSet`. -/
theorem partitionScoreSet_def (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    (s : Set Ω → ℝ) (τ : ℝ) :
    partitionScoreSet P_η R s τ = ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ τ ≤ s C), C := by
  rfl

/-- Strict finite-partition boundary band `{C ∈ P_η : C ⊆ R, 0 < τ - s(C) ≤ t}` containing all
sub-threshold cells within score distance `t` below `τ`. -/
@[nolint defsWithUnderscore]
def strictBoundaryBand (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) (s : Set Ω → ℝ)
    (τ t : ℝ) : Set Ω :=
  ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ 0 < τ - s C ∧ τ - s C ≤ t), C

/-- Definitional expansion of `strictBoundaryBand`. -/
theorem strictBoundaryBand_def (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    (s : Set Ω → ℝ) (τ t : ℝ) :
    strictBoundaryBand P_η R s τ t =
      ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ 0 < τ - s C ∧ τ - s C ≤ t), C := by
  rfl

/-- Non-strict finite-partition boundary band `{C ∈ P_η : C ⊆ R, 0 ≤ τ - s(C) ≤ t}`, which also
includes exact-threshold valid cells (`s(C) = τ`). -/
@[nolint defsWithUnderscore]
def boundaryBand (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) (s : Set Ω → ℝ)
    (τ t : ℝ) : Set Ω :=
  ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ 0 ≤ τ - s C ∧ τ - s C ≤ t), C

/-- Definitional expansion of `boundaryBand`. -/
theorem boundaryBand_def (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) (s : Set Ω → ℝ)
    (τ t : ℝ) :
    boundaryBand P_η R s τ t =
      ⋃ C ∈ P_η.parts, ⋃ (_ : C ⊆ R ∧ 0 ≤ τ - s C ∧ τ - s C ≤ t), C := by
  rfl

/-- The strict boundary band is always contained in the non-strict boundary band. -/
theorem strictBoundaryBand_subset_boundaryBand (P_η : Finpartition (Set.univ : Set Ω))
    (R : Set Ω) (s : Set Ω → ℝ) (τ t : ℝ) :
    strictBoundaryBand P_η R s τ t ⊆ boundaryBand P_η R s τ t := by
  intro ω hω
  rw [strictBoundaryBand_def] at hω
  rw [boundaryBand_def]
  simp only [mem_iUnion, exists_prop] at hω ⊢
  rcases hω with ⟨C, hC, ⟨hCR, hpos, hle⟩, hm⟩
  exact ⟨C, hC, ⟨hCR, hpos.le, hle⟩, hm⟩

/-- If all cells of `P_η` are measurable, then `partitionScoreSet P_η R s τ` is measurable. -/
theorem measurableSet_partitionScoreSet [MeasurableSpace Ω]
    {P_η : Finpartition (Set.univ : Set Ω)} (hmeas : ∀ C ∈ P_η.parts, MeasurableSet C)
    (R : Set Ω) (s : Set Ω → ℝ) (τ : ℝ) :
    MeasurableSet (partitionScoreSet P_η R s τ) := by
  classical
  rw [partitionScoreSet_def]
  refine P_η.parts.measurableSet_biUnion fun C hC ↦ ?_
  by_cases h : C ⊆ R ∧ τ ≤ s C
  · simp [h, hmeas C hC]
  · simp [h]

/-- Under uniform cell-score control `|s_k C - s C| ≤ B` on `C ⊆ R`, every false-positive point
of `partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ` belongs to
`strictBoundaryBand P_η R s τ B`. -/
theorem partitionScoreSet_diff_subset_strictBoundaryBand
    (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) {s s_k : Set Ω → ℝ} {τ B : ℝ}
    (hscore : ∀ C ∈ P_η.parts, C ⊆ R → |s_k C - s C| ≤ B) :
    partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ ⊆
      strictBoundaryBand P_η R s τ B := by
  intro ω ⟨hω_k, hω_not⟩
  rw [partitionScoreSet_def] at hω_k hω_not
  rw [strictBoundaryBand_def]
  simp only [mem_iUnion, exists_prop] at hω_k hω_not ⊢
  rcases hω_k with ⟨C, hC, ⟨hCR, hτk⟩, hm⟩
  have hlt : s C < τ := by
    by_contra hge
    exact hω_not ⟨C, hC, ⟨hCR, le_of_not_gt hge⟩, hm⟩
  have hbound : τ - s C ≤ B := by
    have habs := (abs_le.1 (hscore C hC hCR)).2
    linarith
  exact ⟨C, hC, ⟨hCR, sub_pos.2 hlt, hbound⟩, hm⟩

/-- Repaired finite-partition false-positive stability bound using the strict boundary-margin
condition `P₀.real (strictBoundaryBand P_η R s τ (c * ε_k)) ≤ m_δ (c * ε_k)`. -/
theorem partitionScoreSet_diff_measureReal_le_of_strict_margin [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s s_k : Set Ω → ℝ} {τ c ε_k : ℝ} {m_δ : ℝ → ℝ}
    (hscore : ∀ C ∈ P_η.parts, C ⊆ R → |s_k C - s C| ≤ c * ε_k)
    (hmargin : P₀.real (strictBoundaryBand P_η R s τ (c * ε_k)) ≤ m_δ (c * ε_k)) :
    P₀.real (partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ) ≤ m_δ (c * ε_k) :=
  (measureReal_mono (partitionScoreSet_diff_subset_strictBoundaryBand P_η R hscore)).trans
    hmargin

/-- Finite-partition false-positive stability bound under the wider non-strict boundary-margin
condition `P₀.real (boundaryBand P_η R s τ (c * ε_k)) ≤ m_δ (c * ε_k)`. -/
theorem partitionScoreSet_diff_measureReal_le [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s s_k : Set Ω → ℝ} {τ c ε_k : ℝ} {m_δ : ℝ → ℝ}
    (hscore : ∀ C ∈ P_η.parts, C ⊆ R → |s_k C - s C| ≤ c * ε_k)
    (hmargin : P₀.real (boundaryBand P_η R s τ (c * ε_k)) ≤ m_δ (c * ε_k)) :
    P₀.real (partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ) ≤ m_δ (c * ε_k) :=
  partitionScoreSet_diff_measureReal_le_of_strict_margin P₀ P_η R hscore
    ((measureReal_mono (strictBoundaryBand_subset_boundaryBand P_η R s τ (c * ε_k))).trans
      hmargin)

/-- Uniform cell-score convergence together with a strict boundary-margin modulus `m_δ`
(`m_δ(t) → 0` as `t → 0⁺`) yields `RareSetStability` with modulus `ρ_δ(x) = m_δ(c * x)`. -/
theorem rareSetStability_partitionScoreSet [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s : Set Ω → ℝ} {s_k : ℕ → Set Ω → ℝ} {τ c : ℝ} (hc : 0 ≤ c) {ε : ℕ → ℝ} {m_δ : ℝ → ℝ}
    (hm_lim : Tendsto m_δ (nhdsWithin 0 (Ici 0)) (nhds 0))
    (hscore : ∀ k, ∀ C ∈ P_η.parts, C ⊆ R → |s_k k C - s C| ≤ c * ε k)
    (hmargin : ∀ k, P₀.real (strictBoundaryBand P_η R s τ (c * ε k)) ≤ m_δ (c * ε k)) :
    RareSetStability P₀ (partitionScoreSet P_η R s τ)
      (fun k ↦ partitionScoreSet P_η R (s_k k) τ) (fun x ↦ m_δ (c * x)) ε := by
  refine ⟨?_, fun k ↦
    partitionScoreSet_diff_measureReal_le_of_strict_margin P₀ P_η R (hscore k) (hmargin k)⟩
  have hmul : Tendsto (fun x : ℝ ↦ c * x) (nhdsWithin 0 (Ici 0)) (nhdsWithin 0 (Ici 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_iff.2 (Eventually.of_forall ?_)⟩
    · have h0 : Tendsto (fun x : ℝ ↦ c * x) (nhds 0) (nhds 0) := by
        simpa using (tendsto_id (x := nhds (0 : ℝ))).const_mul c
      exact h0.mono_left nhdsWithin_le_nhds
    · intro x hx
      exact mul_nonneg hc hx
  exact hm_lim.comp hmul

/-- Polynomial boundary-margin corollary: if `m_δ(c * ε_k) ≤ C_δ * (c * ε_k) ^ a` (`0 ≤ c`,
`0 ≤ ε_k`), then the false-positive baseline mass is bounded by `C_δ * c ^ a * ε_k ^ a`. -/
theorem partitionScoreSet_diff_measureReal_le_rpow [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s s_k : Set Ω → ℝ} {τ c ε_k C_δ a : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε_k)
    (hscore : ∀ C ∈ P_η.parts, C ⊆ R → |s_k C - s C| ≤ c * ε_k)
    (hmargin : P₀.real (strictBoundaryBand P_η R s τ (c * ε_k)) ≤ C_δ * (c * ε_k) ^ a) :
    P₀.real (partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ) ≤
      C_δ * c ^ a * ε_k ^ a := by
  have hbound := partitionScoreSet_diff_measureReal_le_of_strict_margin P₀ P_η R hscore
    (m_δ := fun t ↦ C_δ * t ^ a) hmargin
  rwa [Real.mul_rpow hc hε, ← mul_assoc] at hbound

/-- Explicit polynomial modulus `ρ_δ(x) = C_δ * c ^ a * x ^ a` (`0 < a`) for `RareSetStability`
under a polynomial strict boundary-margin bound. -/
theorem rareSetStability_partitionScoreSet_rpow [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s : Set Ω → ℝ} {s_k : ℕ → Set Ω → ℝ} {τ c C_δ a : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hscore : ∀ k, ∀ C ∈ P_η.parts, C ⊆ R → |s_k k C - s C| ≤ c * ε k)
    (hmargin : ∀ k, P₀.real (strictBoundaryBand P_η R s τ (c * ε k)) ≤
      C_δ * (c * ε k) ^ a) :
    RareSetStability P₀ (partitionScoreSet P_η R s τ)
      (fun k ↦ partitionScoreSet P_η R (s_k k) τ) (fun x ↦ C_δ * c ^ a * x ^ a) ε := by
  refine ⟨?_, fun k ↦
    partitionScoreSet_diff_measureReal_le_rpow P₀ P_η R hc (hε k) (hscore k) (hmargin k)⟩
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ a) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  have hlim : Tendsto (fun x : ℝ ↦ C_δ * c ^ a * x ^ a) (nhds 0) (nhds 0) := by
    simpa using hrpow.const_mul (C_δ * c ^ a)
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Under positive finite-resolution boundary margin (no cell `C ⊆ R` satisfies
`0 < |τ - s C| ≤ γ`), the strict boundary band `strictBoundaryBand P_η R s τ t` is empty for
every `t ≤ γ` (in particular for `t < γ`), so its baseline real measure vanishes. -/
theorem strictBoundaryBand_eq_empty_of_margin (P_η : Finpartition (Set.univ : Set Ω))
    (R : Set Ω) {s : Set Ω → ℝ} {τ γ t : ℝ} (ht : t ≤ γ)
    (hgap : ∀ C ∈ P_η.parts, C ⊆ R → ¬(0 < |τ - s C| ∧ |τ - s C| ≤ γ)) :
    strictBoundaryBand P_η R s τ t = ∅ := by
  rw [strictBoundaryBand_def, eq_empty_iff_forall_notMem]
  intro ω hω
  simp only [mem_iUnion, exists_prop] at hω
  rcases hω with ⟨C, hC, ⟨hCR, hpos, hle⟩, _⟩
  apply hgap C hC hCR
  rw [abs_of_pos hpos]
  exact ⟨hpos, hle.trans ht⟩

/-- Under positive finite-resolution boundary margin, the baseline real measure of
`strictBoundaryBand P_η R s τ t` equals `0` whenever `t < γ`. -/
theorem strictBoundaryBand_measureReal_eq_zero_of_margin [MeasurableSpace Ω] (P₀ : Measure Ω)
    (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω) {s : Set Ω → ℝ} {τ γ t : ℝ}
    (ht : t < γ) (hgap : ∀ C ∈ P_η.parts, C ⊆ R → ¬(0 < |τ - s C| ∧ |τ - s C| ≤ γ)) :
    P₀.real (strictBoundaryBand P_η R s τ t) = 0 := by
  rw [strictBoundaryBand_eq_empty_of_margin P_η R ht.le hgap, measureReal_empty]

/-- Under positive finite-resolution boundary margin and uniform score control
`|s_k C - s C| ≤ c * ε_k`, whenever `c * ε_k < γ`, the false-positive baseline mass vanishes. -/
theorem partitionScoreSet_diff_measureReal_eq_zero_of_margin [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀] (P_η : Finpartition (Set.univ : Set Ω)) (R : Set Ω)
    {s s_k : Set Ω → ℝ} {τ γ c ε_k : ℝ} (hε : c * ε_k < γ)
    (hscore : ∀ C ∈ P_η.parts, C ⊆ R → |s_k C - s C| ≤ c * ε_k)
    (hgap : ∀ C ∈ P_η.parts, C ⊆ R → ¬(0 < |τ - s C| ∧ |τ - s C| ≤ γ)) :
    P₀.real (partitionScoreSet P_η R s_k τ \ partitionScoreSet P_η R s τ) = 0 := by
  have hle := partitionScoreSet_diff_measureReal_le_of_strict_margin P₀ P_η R hscore
    (m_δ := fun _ ↦ 0) (by rw [strictBoundaryBand_measureReal_eq_zero_of_margin P₀ P_η R hε hgap])
  exact le_antisymm hle measureReal_nonneg

/-- Counterexample showing that the literal non-strict boundary band `0 ≤ τ - s(C) ≤ t` does not
have zero baseline mass for `0 < t < γ` under the positive-margin hypothesis
`∀ C ∈ P_η.parts, C ⊆ R → ¬(0 < |τ - s C| ∧ |τ - s C| ≤ γ)` when an exact-threshold rare-valid
cell (`s(C) = τ`) carries positive probability mass. -/
theorem exists_nonstrict_boundary_band_counterexample :
    ∃ (P_η : Finpartition (Set.univ : Set Bool)) (P₀ : Measure Bool) (R : Set Bool)
      (s : Set Bool → ℝ) (τ γ t : ℝ),
      IsProbabilityMeasure P₀ ∧
      (∀ C ∈ P_η.parts, MeasurableSet C) ∧
      0 < γ ∧ 0 < t ∧ t < γ ∧
      P₀.real (partitionScoreSet P_η R s τ) = 1 / 2 ∧
      (∀ C ∈ P_η.parts, C ⊆ R → ¬(0 < |τ - s C| ∧ |τ - s C| ≤ γ)) ∧
      P₀.real (boundaryBand P_η R s τ t) = 1 / 2 := by
  classical
  let parts : Finset (Set Bool) := {{true}, {false}}
  have hdisj : (parts : Set (Set Bool)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [parts, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact Set.disjoint_singleton.2 (by decide)
    · exact Set.disjoint_singleton.2 (by decide)
    · exact absurd rfl hAB
  have hsup : parts.sup id = (Set.univ : Set Bool) := by
    ext b
    simp only [parts, Finset.sup_insert, Finset.sup_singleton, id_eq, mem_union,
      mem_singleton_iff, mem_univ, iff_true]
    cases b <;> simp
  have hbot : (⊥ : Set Bool) ∉ parts := by
    simp [parts, Set.ext_iff]
  let P_η : Finpartition (Set.univ : Set Bool) :=
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 hdisj
      sup_parts := hsup
      bot_notMem := hbot }
  let p_half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let P₀ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p_half
  let s : Set Bool → ℝ := fun C ↦ if C = {true} then 1 else 0
  refine ⟨P_η, P₀, Set.univ, s, 1, 1 / 2, 1 / 4, inferInstance,
    fun _ _ ↦ MeasurableSet.of_discrete, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hset : partitionScoreSet P_η Set.univ s 1 = ({true} : Set Bool) := by
      ext b
      simp only [partitionScoreSet_def, P_η, parts, s, mem_iUnion, Finset.mem_insert,
        Finset.mem_singleton, subset_univ, true_and, exists_prop]
      constructor
      · rintro ⟨C, rfl | rfl, hle, hb⟩
        · exact hb
        · exfalso
          have hne : ({false} : Set Bool) ≠ {true} := by simp [Set.ext_iff]
          simp only [hne, ↓reduceIte] at hle
          linarith
      · intro hb
        exact ⟨{true}, Or.inl rfl, by simp, hb⟩
    rw [hset]
    simp [P₀, p_half]
  · intro C hC _
    simp only [P_η, parts, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · simp [s]
    · have hne : ({false} : Set Bool) ≠ {true} := by simp [Set.ext_iff]
      simp only [s, hne, ↓reduceIte, sub_zero, abs_one]
      norm_num
  · have hband : boundaryBand P_η Set.univ s 1 (1 / 4) = ({true} : Set Bool) := by
      ext b
      simp only [boundaryBand_def, P_η, parts, s, mem_iUnion, Finset.mem_insert,
        Finset.mem_singleton, subset_univ, true_and, exists_prop]
      constructor
      · rintro ⟨C, rfl | rfl, ⟨_, hhi⟩, hb⟩
        · exact hb
        · exfalso
          have hne : ({false} : Set Bool) ≠ {true} := by simp [Set.ext_iff]
          simp only [hne, ↓reduceIte] at hhi
          linarith
      · intro hb
        exact ⟨{true}, Or.inl rfl, ⟨by simp, by norm_num⟩, hb⟩
    rw [hband]
    simp [P₀, p_half]

end PartitionStability

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness on `(0, 1] ⊂ ℝ` under restricted Lebesgue measure:
`P₀` is a continuous probability measure, `V = (0, 1/10]` has baseline mass `1/10`, the sequence
`V_k k = (0, 1/10 + 1/(k + 10)]` strictly contains `V` with positive false-positive mass
`1/(k + 10) < e⁻¹` converging to `0`, `P_k k` is a probability measure amplifying `V_k k` by
constant factor `α = 2 > 1` (`rareValidLift = 1 > 0`), `RareSetStability` holds, and the local
Landauer bookkeeping is strictly above `-kB * log 2` at every level `k` while converging to
`-kB * log 2` from above as `k → ∞`. -/
theorem exists_imperfect_identification_nonvacuity_witness :
    ∃ (P₀ : Measure ℝ) (P_k : ℕ → Measure ℝ) (V : Set ℝ) (V_k : ℕ → Set ℝ)
      (ρ_δ : ℝ → ℝ) (ε : ℕ → ℝ) (kB α : ℝ),
      IsProbabilityMeasure P₀ ∧
      (∀ k, IsProbabilityMeasure (P_k k)) ∧
      MeasurableSet V ∧
      (∀ k, MeasurableSet (V_k k)) ∧
      0 < kB ∧ 1 < α ∧ 0 < P₀.real V ∧
      (∀ k, V ⊆ V_k k) ∧
      (∀ k, 0 < P₀.real (V_k k \ V) ∧ P₀.real (V_k k \ V) < Real.exp (-1)) ∧
      (∀ k, HasConstAmplificationOn (P_k k) P₀ (V_k k) α) ∧
      (∀ k, rareValidLift (P_k k) P₀ V = α - 1) ∧
      RareSetStability P₀ V V_k ρ_δ ε ∧
      (∀ k, -kB * Real.log α < localImperfectBookkeeping kB landauerCost (P_k k) P₀ V (V_k k)) ∧
      Tendsto (fun k ↦ localImperfectBookkeeping kB landauerCost (P_k k) P₀ V (V_k k))
        atTop (nhdsWithin (-kB * Real.log α) (Ici (-kB * Real.log α))) := by
  let P₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp [P₀, Real.volume_Ioc]
  let V : Set ℝ := Ioc 0 (1 / 10)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 10)
  let V_k : ℕ → Set ℝ := fun k ↦ Ioc 0 (1 / 10 + ε k)
  let P_k : ℕ → Measure ℝ := fun k ↦ constAmplifiedMeasure P₀ (V_k k) 2
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_le : ∀ k, ε k ≤ 1 / 10 := fun k ↦ by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hPV : P₀.real V = 1 / 10 := by
    have hsub : V ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (by norm_num)
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
    dsimp [V]
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hPVk : ∀ k, P₀.real (V_k k) = 1 / 10 + ε k := fun k ↦ by
    have hhi : 1 / 10 + ε k ≤ 1 := by linarith [hε_le k]
    have hsub : V_k k ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hhi
    have hpos : 0 ≤ 1 / 10 + ε k := by linarith [hε_pos k]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
    dsimp [V_k]
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hpos]
  have hPdiff : ∀ k, P₀.real (V_k k \ V) = ε k := fun k ↦ by
    have hdiff_set : V_k k \ V = Ioc (1 / 10) (1 / 10 + ε k) := by
      ext x
      simp only [V_k, V, Set.mem_sdiff, mem_Ioc]
      constructor
      · rintro ⟨⟨hx0, hxk⟩, hnot⟩
        exact ⟨lt_of_not_ge fun hle ↦ hnot ⟨hx0, hle⟩, hxk⟩
      · rintro ⟨hx10, hxk⟩
        exact ⟨⟨by linarith, hxk⟩, fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hx10⟩
    have hhi : 1 / 10 + ε k ≤ 1 := by linarith [hε_le k]
    have hsub : Ioc (1 / 10) (1 / 10 + ε k) ⊆ Ioc (0 : ℝ) 1 :=
      Ioc_subset_Ioc (by norm_num) hhi
    rw [hdiff_set, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub, Real.volume_Ioc, add_sub_cancel_left,
      ENNReal.toReal_ofReal (hε_pos k).le]
  have hPk_prob : ∀ k, IsProbabilityMeasure (P_k k) := fun k ↦
    isProbabilityMeasure_constAmplifiedMeasure measurableSet_Ioc (by norm_num)
      (by rw [hPVk k]; linarith [hε_le k])
      (by rw [hPVk k]; linarith [hε_le k])
  have hPk_amp : ∀ k, HasConstAmplificationOn (P_k k) P₀ (V_k k) 2 := fun k ↦
    hasConstAmplificationOn_constAmplifiedMeasure measurableSet_Ioc (by norm_num)
  have hsub : ∀ k, V ⊆ V_k k := fun k ↦
    Ioc_subset_Ioc_right (by linarith [hε_pos k])
  have hexp_bound : (1 / 10 : ℝ) < Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      have h := Real.add_one_le_exp (-1 / 2)
      linarith
    have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have heq : (-1 : ℝ) = -1 / 2 + -1 / 2 := by norm_num
      rw [heq, Real.exp_add]
      nlinarith
    linarith
  have hstab : RareSetStability P₀ V V_k id ε :=
    ⟨tendsto_id.mono_left nhdsWithin_le_nhds, fun k ↦ (hPdiff k).le⟩
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 9)).congr
      fun k ↦ ?_
    dsimp [ε, Function.comp_apply]
    push_cast
    congr 1
    ring
  refine ⟨P₀, P_k, V, V_k, id, ε, 1, 2, hP₀_prob, hPk_prob, measurableSet_Ioc,
    fun _ ↦ measurableSet_Ioc, by norm_num, by norm_num, by rw [hPV]; norm_num, hsub, ?_,
    hPk_amp, ?_, hstab, ?_, ?_⟩
  · intro k
    rw [hPdiff k]
    exact ⟨hε_pos k, (hε_le k).trans_lt hexp_bound⟩
  · intro k
    exact rareValidLift_eq_sub_one_of_hasConstAmplificationOn measurableSet_Ioc (hsub k)
      (by rw [hPV]; norm_num) (hPk_amp k)
  · intro k
    rw [localImperfectBookkeeping_landauer_eq 1 measurableSet_Ioc measurableSet_Ioc (hsub k)
      (by rw [hPV]; norm_num) (by norm_num) (hPk_amp k), hPV, hPdiff k]
    have hlog : 0 < Real.log (1 / ε k) :=
      Real.log_pos ((one_lt_div (hε_pos k)).2 (by linarith [hε_le k]))
    have hpos : 0 < (ε k / (1 / 10)) * 1 * Real.log (1 / ε k) := by
      have hdiv : 0 < ε k / (1 / 10) := div_pos (hε_pos k) (by norm_num)
      positivity
    linarith
  · exact (tendsto_localImperfectBookkeeping_from_above (by norm_num) measurableSet_Ioc
      (fun _ ↦ measurableSet_Ioc) hsub (by rw [hPV]; norm_num) (by norm_num) hPk_amp hstab
      (fun k ↦ (hε_pos k).le) hε_lim).2

end NonVacuity

end Papers.arxiv_2606_20231
